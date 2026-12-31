"""Independent set-based search over the six public review observations."""
from itertools import combinations

INPUTS = ("context", "direct", "backup", "confirmation", "review", "veto")
VARIANTS = ("original", "skipConfirmation", "ignoreVeto", "skipReview")
ROWS = tuple(frozenset(subset) for size in range(len(INPUTS) + 1)
             for subset in combinations(INPUTS, size))


def decision(row, variant):
    """Evaluate alternative evidence routes and the protected review rule separately."""
    if variant not in VARIANTS or not row.issubset(INPUTS):
        raise ValueError("unsupported review query")
    required = {"context", "review"}
    if variant == "skipReview":
        required.remove("review")
    inverse = {"veto"} if variant != "ignoreVeto" else set()
    backup = {"backup", "confirmation"} if variant != "skipConfirmation" else {"backup"}
    routes = {"direct": {"direct"}, "independent": backup}
    active = [name for name, pins in routes.items() if pins <= row and "context" in row]
    accepts = bool(active and required <= row and not row & inverse)
    protected = ("review" in row and "context" in row and "veto" not in row
                 and ("direct" in row or {"confirmation", "backup"} <= row))
    return accepts, protected, active


def discover(variant, limit=len(ROWS)):
    if type(limit) is not int or not 0 <= limit <= len(ROWS):
        raise ValueError("invalid search bound")
    examined = ROWS[:limit]
    violations, positives = [], 0
    for row in examined:
        accepts, required, _ = decision(row, variant)
        positives += int(accepts)
        if accepts and not required:
            violations.append(row)
    complete = limit == len(ROWS)
    status = ("counterexample" if violations else "bounded-no-witness" if not complete
              else "entailed" if positives else "vacuous")
    return dict(status=status, examined=limit, complete=complete, satisfying=positives,
                violations=len(violations), witness=sorted(violations[0]) if violations else None,
                cost=len(violations[0]) if violations else None)


def check_witness(variant, witness):
    if (not isinstance(witness, list) or len(set(witness)) != len(witness)
            or not set(witness) <= set(INPUTS)):
        raise ValueError("invalid interpretation")
    row = frozenset(witness)
    accepts, target, _ = decision(row, variant)
    if not accepts or target:
        raise ValueError("interpretation does not refute target")
    if any(decision(w, variant)[:2] == (True, False) for w in ROWS if len(w) < len(row)):
        raise ValueError("smaller interpretation exists")
