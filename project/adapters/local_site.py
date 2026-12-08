"""Local infrastructure provider for the v1 StaticRoute resource."""
from pathlib import Path


def apply(resource, directory, attempt, artifact):
    if resource["apiVersion"] != "assurance.local/v1" or resource["kind"] != "StaticRoute":
        raise ValueError("unsupported infrastructure resource")
    identity = resource["metadata"]
    directory.mkdir()
    files = {"tenant": identity["tenant"], "subject": identity["name"], "attempt": attempt,
             "artifact": artifact, "index.html": resource["spec"]["content"]}
    for name, value in files.items():
        (directory / name).write_bytes(value.encode("utf-8"))
