# Observe a completed render job

A consumer requests the captions for one job. The local observer compares three separately supplied inputs. A provider status document names the completed job and lists its output files. An operator-trusted manifest names the expected job, filename and SHA-256. The observer hashes the bytes of the file the consumer obtained. A provider-supplied checksum cannot substitute for this read.

From `project/` with Lean/Lake 4.35.0 and Python 3.11 or newer, run:

```sh
lake build AssuranceLib +AssuranceRuntime.ArtifactObservation
lake env leanchecker AssuranceRuntime.ArtifactObservation
lake env lean ../docs/MoreExamples.lean
python -B runtime/validate_artifact.py ../validation/render
```

Choose a fresh output directory. The last command constructs disposable files, exercises the observer and writes a receipt per case plus `verdicts.json`. To inspect the swapped file through the same interface:

```sh
python -B runtime/observe_artifact.py job-41 captions.vtt ../validation/render/swapped-bytes/status.json ../validation/render/swapped-bytes/manifest.json ../validation/render/swapped-bytes/captions.vtt
```

| Control | Expected verdict | Reason |
| --- | --- | --- |
| Genuine completion | matched | Requested job, trusted binding and read digest agree. |
| Swapped bytes | mismatch | The provider advertises the original checksum but the retrieved bytes hash differently. |
| Wrong job | mismatch | The completion belongs to another job, even though the bytes match. |
| Missing manifest or a binding for a different file | indeterminate | There is no usable independent expectation for the request. |
| Unreadable or missing file | indeterminate | No digest was observed. |
| Pending job or duplicate filename in listing | indeterminate | There is no unambiguous completion for the requested file. |

The [Lean module](AssuranceRuntime/ArtifactObservation.lean) characterizes all three verdicts for every modeled evidence value. The Python collector reads JSON and a regular file and supplies the normalized evidence to the Lean entry point. Receipts retain the requested identity, reported completion job, expected and observed digest, collection notes and observation time. A completed comparison writes its verdict to stdout and exits zero, including a mismatch. A checker failure produces a process error. Consumers must inspect the verdict.

The manifest must come from an independently trusted source. In this local lab the fixture operator supplies it. The caller identifies the consumer-side file path. The provider report and byte read are separate observations; this lab assumes a stable file during reading. It exercises a local snapshot of a render workflow. Retrieval from a staging provider, signer validation for the render manifest, freshness policy, and recovery across retries are remaining pilot work. Digest equality establishes byte identity under the hash assumption. It says nothing about the quality of the captions.
