# Verify a producer-bound export

A producer hashes the final bytes it submits for one job. A consumer retrieves the named artifact through the normal download endpoint. The observer verifies the producer signature, hashes the consumer file independently, and passes both observations to the compiled Lean decision. It returns a verdict and the evidence used for that verdict.

| Inputs | Verdict |
| --- | --- |
| Completed job, trusted binding for the requested subject and identical digests | Matched |
| Comparable completed job and bytes contradict the signed binding | Mismatch |
| Missing binding, untrusted signer, wrong subject, missing completion or unavailable bytes | Indeterminate |

The subject includes the tenant, policy version, job ID and artifact name. The host configures an Ed25519 public key for the producer and its allowed tenant and policy. Supply that pin from operator-controlled configuration. The producer signs a DSSE envelope with payload type `application/vnd.assurance.export-manifest.v1+json`. Its JSON payload has this form:

```json
{
  "subject": {"tenant": "team-a", "policy": "p1", "job": "job-2", "name": "report.bin"},
  "sha256": "<64 lowercase hex digits>"
}
```

The pin file contains `tenant`, `policy`, and a `producer` record with the securesystemslib key `id` and public `key`. The request file contains the four subject fields. The collector supplies the completed job ID from the status read and a fresh local copy of the bytes it retrieved. Omit `--completed-job` if status did not establish completion. Unavailable observations can be represented by absent manifest or download paths. A malformed trust configuration is an operational error.

From the project directory with the pinned Lean/Lake 4.35.0 toolchain, Python 3.11+, and the packages in `runtime/requirements.txt`:

```text
lake build observe_signed_export
lake env leanchecker AssuranceRuntime.ExportProvenance
python -B runtime/test_signed_export.py
python -B runtime/observe_signed_export.py request.json pin.json manifest.json download.bin --completed-job job-2
```

The test generates fresh keys and synthetic files. It exercises genuine, substituted and missing bytes, absent and contradictory completion, all four subject fields, a changed payload, another signing key, the wrong DSSE payload type, an invalid digest and a misconfigured pin.

The theorem `matched_iff_bound_bytes` characterizes a match exactly: an admitted binding has the requested subject, the completion names the requested job, and the downloaded digest equals the signed digest. `missing_binding` and `wrong_subject` prove indeterminate regardless of which bytes the consumer saw. The host supplies cryptographic verification, trusted key configuration, identity of the endpoint and independence of the read. The example uses a static pin and a job identity intended to denote one finalized output. Key revocation, repeated finalization under the same identity, viewer authorization and provider availability need their own policies. [Lean declaration and proofs](AssuranceRuntime/ExportProvenance.lean) · [Verification bridge](runtime/observe_signed_export.py)
