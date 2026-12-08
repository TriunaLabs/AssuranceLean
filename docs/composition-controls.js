// Recorded output of composition_controls.
const compositionControls = {
  "add-write": {
    "verdict": "issuerRefused"
  },
  "drop-parent": {
    "premise": "AuthenticatedParent",
    "verdict": "omittedPremise"
  },
  "drop-snapshot": {
    "premise": "RevocationSnapshot",
    "verdict": "omittedPremise"
  },
  "early-open": {
    "verdict": "readerRefused"
  },
  "expired-snapshot": {
    "premise": "RevocationSnapshot",
    "reason": "expired",
    "verdict": "needsReview"
  },
  "extend-expiry": {
    "verdict": "issuerRefused"
  },
  "missing-parent": {
    "premise": "AuthenticatedParent",
    "reason": "missing",
    "verdict": "needsReview"
  },
  "missing-snapshot": {
    "premise": "RevocationSnapshot",
    "reason": "missing",
    "verdict": "needsReview"
  },
  "onward-delegation": {
    "verdict": "readerRefused"
  },
  "other-snapshot": {
    "premise": "RevocationSnapshot",
    "reason": "wrongTenant",
    "verdict": "needsReview"
  },
  "revoked": {
    "verdict": "readerRefused"
  },
  "valid": {
    "verdict": "opened"
  },
  "wrong-reviewer": {
    "verdict": "readerRefused"
  }
};
