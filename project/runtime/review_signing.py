from securesystemslib.dsse import Envelope
from securesystemslib.signer import CryptoSigner

from records import encode
from resolution import MEDIA
from revalidation import ROLES


def credentials():
    keys = {role: CryptoSigner.generate_ed25519() for role in [*ROLES.values(), "reviewer"]}
    public = {role: dict(id=k.public_key.keyid, key=k.public_key.to_dict()) for role, k in keys.items()}
    return keys, dict(reviewer=public.pop("reviewer"), roots={"keys": public})


def approve(keys, review, reason="Reviewed the attached evidence and dependency paths"):
    packet = Envelope(encode(dict(proposal=review["proposal"], reason=reason)), MEDIA, {})
    packet.sign(keys["reviewer"])
    return packet.to_dict()
