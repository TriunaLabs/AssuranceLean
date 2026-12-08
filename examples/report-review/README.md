# A report from author to reviewer

An author model proposes a summary, exact citations, a review size and the reviewer’s requested access. The host supplies the authorized retrieval set, passage resolver, review prices, budget ledger, current tick and parent grant. One Lean decision checks the proposal. A fresh dispatch adds the reservation and the normalized report with its checked grant to a local SQLite inbox in one transaction. The reviewer receives the delivered packet.

The synthetic team has a 10-unit budget with 6 already reserved. Standard review costs 3 units and extended review costs 7. The author may delegate read access to this report, at tick 4, through exclusive expiry 8. The current retrieved passage is in revision 2. Revision 1 contains identical wording.

## Reproduce the controls

Use Python 3.11+ and Lean/Lake 4.35.0. From the repository root:

```sh
cd project
lake build +AssuranceRuntime.ReportReview
lake env leanchecker AssuranceRuntime.ReportReview
cd ..
python -B examples/report-review/validate.py validation/report-review
```

Use a fresh output directory. It contains the actual proposal, receipt, database and independently read inbox for each case. The successful run also tests an exact retry and a retry with a changed summary under the same operation key. [Recorded outcomes](../../evidence/report-review.json)

## Submit a proposal and inspect delivery

From the repository root after building the Lean module:

```sh
python -B examples/report-review/review.py init review.sqlite
python -B examples/report-review/review.py submit review.sqlite review-1 --proposal examples/report-review/proposal.json
python -B examples/report-review/review.py inbox review.sqlite
```

The `submit` command also accepts one model-generated JSON object on stdin. Use the example as the output schema. The host assigns the operation key. The gate constructs the reservation identity from the normalized typed proposal, and the host delivers the normalized data returned by the gate. A completed submission reports its decision in JSON. A rejection also returns a successful process exit; inspect `decision`. A malformed input or checker failure exits with an error.

## Run an actual local author and reviewer

Any model that emits the proposal format can supply the author input. This optional adapter uses an already-installed local Ollama model. Replace `MODEL` with its name and run from the repository root with a fresh database:

```sh
python -B examples/report-review/review.py init live-review.sqlite
python -B examples/report-review/local_model.py --model MODEL author | python -B examples/report-review/review.py submit live-review.sqlite review-1
python -B examples/report-review/local_model.py --model MODEL review live-review.sqlite review-1
```

The reviewer reads its committed packet and assesses the summary against the quote. With no delivered packet it returns `no delivery` before calling the model. The assessment is model output; Lean checks citation provenance, budget eligibility and delegation scope. The fixture prices represent units reserved for a review task. Actual model inference usage and provider invoices require separate accounting.

## What the proof and host cover

The [composition theorem](../../project/AssuranceRuntime/ReportReview.lean) characterizes fresh dispatch for arbitrary modeled inputs. It uses the three existing contracts and proves that the citations are authorized and exact, the operation is new and fits the budget, and the child grant satisfies its issuer, scope and time conditions. The [gate entry point](../../project/ReportReviewGate.lean) binds the report, price and requested access for this fixture.

Checks run in citation, budget, then handoff order. A budget check only tests eligibility. Booking occurs with delivery after all checks succeed. Exact retries create neither a second reservation nor a second packet. The host takes a SQLite write lock before reading the ledger and holds it through the commit. The inbox command is a local inspection interface. A production host would authenticate readers and grant issuers, check live time and revocation at access, and mediate any external model calls or writes.
