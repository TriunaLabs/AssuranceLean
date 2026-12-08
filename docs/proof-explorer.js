const views = {
  refunds: {
    root: 'refund_cap_from_capture',
    claim: 'Start with one capture and an empty refund ledger. After any finite sequence of requests, the sum of posted refunds is at most the captured amount.',
    boundary: 'Scope the ledger and request IDs to the same immutable capture. For each request, read the committed rows, decide and post under one writer transaction.',
    walkthrough: '#refunds'
  },
  'refund-race': {
    root: 'competing_refund_cannot_book',
    claim: 'If one refund books and the two amounts together would exceed the cap, the next refund cannot book against the updated ledger. The roles of the two requests are interchangeable.',
    boundary: 'Serialize the two decisions against the current balance. Each payment rail would also need durable idempotency keys and settlement reconciliation.',
    walkthrough: '#refunds'
  },
  dispatch: {
    root: 'dispatch_iff',
    claim: 'A fresh dispatch requires supported citations, a new reservation within budget, and an active child grant within its parent. Together those conditions are sufficient for the modeled evaluator to dispatch.',
    boundary: 'Supply authorized retrieval keys, versioned passages, a trusted ledger and current grants. The local workflow commits booking and delivery together.',
    walkthrough: '#report-workflow'
  },
  expiry: {
    root: 'expired_never_opens',
    claim: 'At or after expiry, the report cannot open. Assuming the open succeeded would imply that the clock was strictly before expiry.',
    boundary: 'Authenticate the caller, load the grant attached to this delivery and its current revocation record, and check a trusted clock before releasing the packet.',
    walkthrough: '#reviewer-open'
  },
  budget: {
    root: 'history_within',
    claim: 'Start with reservations within the limit. One request preserves that bound, so induction carries it through any finite history of requests.',
    boundary: 'Bind each operation to its real price and serialize reservations on a durable ledger. Vendor billing needs its own settlement evidence.',
    walkthrough: '#spending'
  },
  artifact: {
    root: 'indeterminate_iff',
    claim: 'When the evidence establishes neither a matching file nor a comparable contradiction, the observer reports an indeterminate result.',
    boundary: 'Independently obtain the expected job-to-file binding and the bytes a consumer actually read.',
    walkthrough: '#render'
  },
  payment: {
    root: 'payment_guard',
    claim: 'Every modeled committed payment effect has permission for that invocation. The proof uses a general guard rule that also appears in the rollout proof.',
    boundary: 'Authenticate capabilities and request flags. The receipt must account for all effects committed by the writer.',
    walkthrough: '#contract'
  },
  deployment: {
    root: 'request_guard',
    claim: 'Every modeled rollout creation request has a covering grant and carries the exact accepted attempt and target. Inspect the shared guard here and in the payment view.',
    boundary: 'Authenticate CI evidence, target identity, grant and decision time. The actual writer must mediate every rollout.',
    walkthrough: '#deployment'
  }
};

const labels = {
  refund_cap_from_capture: 'Total refunds never exceed the original capture',
  refund_history_within: 'A finite request history preserves the cap',
  refund_step_within: 'One refund preserves the cap',
  refund_book_iff: 'Book only a positive, fresh refund that fits',
  competing_refund_cannot_book: 'An over-cap pair cannot both book',
  dispatch_iff: 'Dispatch exactly when all three contracts hold',
  accept_iff: 'Check the acceptance conditions',
  book_iff: 'Book a fresh operation within the remaining limit',
  issue_iff: 'Issue an active grant within the parent’s authority',
  expired_never_opens: 'An expired grant cannot open the report',
  opened_iff: 'Opening requires a current, scoped read grant for this holder',
  history_within: 'Every finite request history preserves the budget',
  step_within: 'One request preserves the budget',
  indeterminate_iff: 'Insufficient evidence leaves the result open',
  matched_iff: 'A match needs a bound job, file and digest',
  mismatch_iff: 'A mismatch needs a comparable contradiction',
  payment_guard: 'Every committed payment effect is permitted',
  request_guard: 'Every rollout request is covered and has the requested identity',
  accepted_guard: 'A local guard on each emission also holds across calls'
};
const sourceFiles = {
  'AssuranceRuntime.Refunds': 'AssuranceRuntime/Refunds',
  'AssuranceRuntime.ReportReview': 'AssuranceRuntime/ReportReview',
  'AssuranceRuntime.LLMContracts': 'AssuranceRuntime/LLMContracts',
  'AssuranceRuntime.ArtifactObservation': 'AssuranceRuntime/ArtifactObservation',
  'Assurance.Payment.Workflow': 'AssuranceLean/PaymentGuard',
  'Assurance.Deployment': 'AssuranceLean/Deployment',
  'AssuranceLib': 'AssuranceLean/Guard'
};

const byName = new Map(proofData.theorems.map(row => [row.name, row]));
const picker = document.querySelector('#view');
function element(tag, value) {
  const node = document.createElement(tag);
  node.textContent = value;
  return node;
}

function proofNode(row) {
  const item = document.createElement('li');
  const details = document.createElement('details');
  details.className = 'node';
  const short = row.name.split('.').pop();
  let label = labels[short] || short;
  if (row.name.endsWith('Citations.accept_iff')) label = 'Require a nonempty list of supported citations';
  if (row.name === 'Assurance.Deployment.accept_iff') label = 'Accept the rollout exactly when its inputs are covered';
  const summary = element('summary', label);
  summary.append(element('code', row.name));
  const content = document.createElement('div');
  content.append(element('pre', row.type), element('p', 'Transitive Lean axioms: ' + (row.axioms.join(', ') || 'none')));
  const prefix = Object.keys(sourceFiles).find(key => row.name.startsWith(key + '.'));
  if (prefix) {
    const link = element('a', 'Read the Lean source');
    link.href = 'https://github.com/TriunaLabs/AssuranceLean/blob/main/project/' + sourceFiles[prefix] + '.lean';
    content.append(link);
  }
  details.append(summary, content);
  item.append(details);
  if (row.uses.length) {
    const children = document.createElement('ul');
    for (const name of row.uses) children.append(proofNode(byName.get(name)));
    item.append(children);
  }
  return item;
}

function show() {
  const key = location.hash.slice(1);
  picker.value = Object.hasOwn(views, key) ? key : 'dispatch';
  const view = views[picker.value];
  const root = proofData.theorems.find(row => row.name.endsWith('.' + view.root));
  document.querySelector('#claim').textContent = view.claim;
  document.querySelector('#boundary').textContent = view.boundary;
  document.querySelector('#walk').href = 'index.html' + view.walkthrough;
  document.querySelector('#tree').replaceChildren(proofNode(root));
}
picker.addEventListener('change', () => { location.hash = picker.value; });
window.addEventListener('hashchange', show);
show();
