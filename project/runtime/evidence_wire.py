"""Bounded signed evidence input. Existing evidence v1 admits integers only."""
import json
from base64 import b64decode

from records import encode, require


def invalid(value):
    raise ValueError("unsupported evidence number")


def pairs(items):
    obj = dict(items)
    require(len(items) == len(obj), "duplicate evidence key")
    return obj


def integer(value):
    require(len(value) <= 19 and 0 <= int(value) < 2**63, "invalid evidence integer")
    return int(value)


def parse(data):
    require(type(data) is bytes and 0 < len(data) <= 65536, "invalid evidence size")
    text = data.decode("utf-8")
    quoted = escaped = False
    depth = 0
    for char in text:
        if escaped:
            escaped = False
        elif quoted and char == "\\":
            escaped = True
        elif char == '"':
            quoted = not quoted
        elif not quoted and char in "[{":
            depth += 1
            require(depth <= 12, "evidence nesting limit")
        elif not quoted and char in "]}":
            depth -= 1
    doc = json.loads(text, object_pairs_hook=pairs, parse_int=integer,
                     parse_float=invalid, parse_constant=invalid)
    require(type(doc) is dict and encode(doc) == data, "noncanonical evidence object")
    return doc


def packet(data):
    envelope = parse(data)
    require(type(envelope.get("payload")) is str, "missing evidence payload")
    parse(b64decode(envelope["payload"], validate=True))
    return envelope
