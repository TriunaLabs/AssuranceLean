import AssuranceLib.Operations
import AssuranceLean.Journal
import AssuranceLean.PaymentGuard
set_option warningAsError true

-- Register already proved domain exports for the same search and catalog interface.
attribute [assurance_rule] AssuranceLib.accepted_guard Assurance.Payment.Workflow.payment_guard
  Assurance.Deployment.request_guard Assurance.Deployment.accepted_stays_one
  Assurance.Deployment.rejected_stays_empty Assurance.Deployment.journal_complete

