// Recorded by project/runtime/demo_premises.py
const premiseControls = {
  "at-start": {
    "export": "supported",
    "refund": "supported"
  },
  "both-expired": {
    "export": "expired",
    "refund": "expired"
  },
  "both-missing": {
    "export": "missing",
    "refund": "missing"
  },
  "last-valid": {
    "export": "supported",
    "refund": "supported"
  },
  "reader-expired": {
    "export": "expired",
    "refund": "supported"
  },
  "reader-future": {
    "export": "future",
    "refund": "supported"
  },
  "reader-insufficient": {
    "export": "insufficient",
    "refund": "supported"
  },
  "reader-missing": {
    "export": "missing",
    "refund": "supported"
  },
  "reader-wrong-signer": {
    "export": "missing",
    "refund": "supported"
  },
  "reader-wrong-subject": {
    "export": "wrongScope",
    "refund": "supported"
  },
  "reader-wrong-tenant": {
    "export": "wrongTenant",
    "refund": "supported"
  },
  "writer-expired": {
    "export": "supported",
    "refund": "expired"
  },
  "writer-future": {
    "export": "supported",
    "refund": "future"
  },
  "writer-insufficient": {
    "export": "supported",
    "refund": "insufficient"
  },
  "writer-missing": {
    "export": "supported",
    "refund": "missing"
  },
  "writer-wrong-signer": {
    "export": "supported",
    "refund": "missing"
  },
  "writer-wrong-subject": {
    "export": "supported",
    "refund": "wrongScope"
  },
  "writer-wrong-tenant": {
    "export": "supported",
    "refund": "wrongTenant"
  }
};
