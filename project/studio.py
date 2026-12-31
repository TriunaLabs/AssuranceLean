"""Read-only local projection. Input must come from the authorized AL-04 reader."""
from hashlib import sha256
from html import escape
import json
import re

SOURCES = {"research":"conditional-statement-review@1","prior-use":"counsel-packet-review@1"}
KINDS = {"accepted","native-append","reserved","withdrawn","superseded","dispatched","control","ack"}


def fold(row):
    name, events = row["profile"],row["events"]
    raw = json.dumps([name,row["watermark"],events],sort_keys=True,separators=(",",":")).encode()
    if (name not in SOURCES or row["source"]!=SOURCES[name] or not events
            or len(events)!=row["watermark"] or sha256(raw).hexdigest()!=row["stream"]
            or set(row["affected"])!={SOURCES[name],"packet@1","return@1"}
            or not re.fullmatch("[a-f0-9]{64}",row["proof"])):
        return None
    paused, pending, sent, last, history = "unobserved",0,0,0,[]
    for i,e in enumerate(events,1):
        kind = e["kind"]
        if (kind not in KINDS or e["sequence"]!=i or type(e["tick"]) is not int or e["tick"]<last
                or e.get("reason") not in (None,"STALE_SNAPSHOT")):
            return None
        if kind=="control":
            paused="requested"
        if kind=="ack":
            if paused!="requested":
                return None
            paused="acknowledged"
        pending += int(kind=="reserved")-int(kind in ("dispatched","superseded"))
        if pending<0:
            return None
        sent += int(kind=="dispatched")
        last = e["tick"]
        history.append((i,last,kind,e.get("reason") or "",pending,sent,paused))
    return history


def view(row):
    try:
        history = fold(row)
    except (KeyError,ValueError,TypeError):
        history = None
    if not history:
        return "<p>Unknown coverage · replay blocked</p>"
    name = row["profile"]
    def state(b):
        return "Ready for review" if b is True else "Held" if b is False else "Unknown"
    steps = "".join(f'<li id="{name}-{i}"><strong>{i} · {kind}</strong> {reason} '
                    f'<small>Tick {t} · pending {p} · staged {s} · pause {pause}</small></li>'
                    for i,t,kind,reason,p,s,pause in history)
    return f"""<article id="{name}"><h2>{name.replace('-',' ').title()}</h2>
    <h3>Architecture</h3><code>{escape(row['source'])}</code>
    <p>Reopened with packet@1 and return@1 following the objection.</p>
    <h3>Compare</h3><p>Before objection · {state(row['asKnown'])}<br>
    Current at replay end · <b>{state(row['current'])}</b></p>
    <details><summary>Proof receipt and counterexample</summary>
    <code>{row['proof']}</code><p>The receipt records the original proof.
    The local guard refused a reserved request after its policy changed.
    Inspect the superseded rows below. The later objection changed applicability.</p></details>
    <h3>Replay</h3><a href="#{name}-1">First event</a> ·
    <a href="#{name}-{len(history)}">Last event</a><ol>{steps}</ol>
    <h3>Intervene</h3><p>Preview only. A pause blocks new work. Acknowledgment is a separate event.
    Revalidation does not resend the staged packet. External delivery is unknown.</p></article>"""


def render(rows, out):
    if [r["profile"] for r in rows]!=list(SOURCES):
        raise ValueError("wrong source")
    for row in rows:
        events = row["events"]
        restored = json.loads(json.dumps(row))
        if (not fold(row) or view(row)!=view(restored) or fold(row)[-1][-3:]!=(0,1,"acknowledged")
                or row["current"] is not False or row["asKnown"] is not True):
            raise ValueError("unreconciled replay")
        for change in [dict(events=events[1:]),dict(events=events[::-1]),dict(source="other"),
                       dict(events=events+[events[-1]]),dict(stream=None),dict(watermark=0)]:
            if "Unknown coverage" not in view(dict(row,**change)):
                raise ValueError("missed gap")
    head = """<!doctype html><html lang="en"><meta charset="utf-8">
    <meta name="viewport" content="width=device-width,initial-scale=1">
    <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'">
    <title>Review ledger · AssuranceLean</title>
    <style>body{max-width:70rem;margin:auto;padding:4%;font:1rem/1.5 system-ui;color:#162c42}
    main{display:grid;gap:2rem;grid-template-columns:repeat(auto-fit,minmax(min(24rem,100%),1fr))}
    article{min-width:0;border-top:4px solid #007669}small{display:block}ol{list-style:none;padding:0}
    li,details{background:#eef5f6;margin:.4rem 0;padding:.7rem}summary{cursor:pointer}
    :target,:focus-visible{outline:3px solid #96550a}code{overflow-wrap:anywhere}
    h3,a{color:#005b55}b{color:#912e10}</style>
    <h1>Review ledger</h1><p>Offline replay · local inbox only · read only</p>
    <nav><a href="#research">Research</a> · <a href="#prior-use">Prior use</a></nav><main>"""
    (out/"review.html").write_bytes((head+"".join(map(view,rows))+"</main></html>").encode())
