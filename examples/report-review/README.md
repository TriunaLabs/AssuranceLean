# A report from author to reviewer

An author model proposes a summary, exact citations, a review size and the reviewer’s requested access. The host supplies the authorized retrieval set, passage resolver, review prices, budget ledger, current tick and parent grant. One Lean decision checks the proposal. A fresh dispatch adds the reservation and the normalized report with its checked grant to a local SQLite inbox in one transaction. The reviewer receives the delivered packet.

The synthetic team has a 10-unit budget with 6 already reserved. Standard review costs 3 units and extended review costs 7. The reviewer’s read grant has the validity window [4, 8). A new store’s host clock starts at tick 4 and advances one tick per elapsed minute. The current retrieved passage is in revision 2. Revision 1 contains identical wording.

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
python -B examples/report-review/review.py open review.sqlite review-1
```

The `submit` command also accepts one model-generated JSON object on stdin. Use the example as the output schema. The host assigns the operation key. The gate constructs the reservation identity from the normalized typed proposal, and the host delivers the normalized data returned by the gate. A completed submission reports its decision in JSON. A rejection also returns a successful process exit; inspect `decision`. A malformed input or checker failure exits with an error.

## Run an actual local author and reviewer

Any model that emits the proposal format can supply the author input. This optional adapter uses an already-installed local Ollama model. Replace `MODEL` with its name and run from the repository root with a fresh database:

```sh
python -B examples/report-review/review.py init live-review.sqlite
python -B examples/report-review/local_model.py --model MODEL author | python -B examples/report-review/review.py submit live-review.sqlite review-1
python -B examples/report-review/local_model.py --model MODEL review live-review.sqlite review-1
```

The reviewer calls the same guarded open as the CLI and passes an allowed packet to the model. Missing deliveries return `noDelivery`. Expired and revoked grants return a decision without a packet or a model call. The assessment is model output. The fixture prices represent units reserved for a review task. Actual model inference usage and provider invoices require separate accounting.

## Expire or revoke an already delivered grant

From the repository root, build the module as above and run:

```sh
cd project
lake env lean ../docs/ReviewerAccessControls.lean
cd ..
python -B examples/report-review/validate_open.py validation/reviewer-open
```

The controls create two fresh stores with operator-driven clocks, dispatch successfully, then open at tick 7. One store advances to tick 8. In the other, revocation commits while the clock is still at 7. Each case checks the CLI, the reviewer’s model-call boundary, the delivery count and the reservation total. A third control drives the wall clock across expiry during the gate check. [Recorded results](../../evidence/reviewer-open.json)

For a manual replay, initialize a fresh store with `init STORE --manual-clock`, submit the proposal, and use `advance STORE 7`, `open STORE review-1` and `revoke STORE review-1`. Open again at the same tick. The manual clock only moves forward. In wall-clock mode the host persists the highest sampled tick. Legacy stores without a clock migrate on the next guarded operation at tick 8, the expiry of their historical fixture grants.

## What the proof and host cover

The [composition theorem](../../project/AssuranceRuntime/ReportReview.lean) characterizes fresh dispatch for arbitrary modeled inputs. It uses the three existing contracts and proves that the citations are authorized and exact, the operation is new and fits the budget, and the child grant satisfies its issuer, scope and time conditions. The [gate entry point](../../project/ReportReviewGate.lean) binds the report, price and requested access for this fixture.

Checks run in citation, budget, then handoff order. Booking occurs with delivery after all checks succeed. Exact retries create neither a second reservation nor a second packet. The inbox command returns historical operation IDs. The open command loads the grant and revocation for that operation under the same SQLite write lock used by revocation. It releases the packet only for an allowed open, sampling the clock again before release. A tick change triggers a fresh decision. Revocation takes effect on commit and governs subsequent opens. Content already delivered to a reader cannot be recalled.

This is a local single-reviewer fixture. The host binds the reviewer principal, tenant and resource. Direct database access and operator commands assume a trusted local operator. A deployed service must authenticate principals, protect the store and administrative interface, and supply its authoritative clock and revocation feed.
