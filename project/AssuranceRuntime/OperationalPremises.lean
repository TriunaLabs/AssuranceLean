import AssuranceRuntime.ExportProvenance
import AssuranceRuntime.Refunds

set_option warningAsError true
namespace AssuranceRuntime.OperationalPremises
open Lean Assurance

structure RefundSubject where
  tenant : String
  policy : String
  store : String
  capture : String
  writerDigest : String
  deriving DecidableEq, FromJson

structure WriterObservation where
  contenderSawBusy : Bool
  retriedFromCommittedBalance : Bool
  allWritesMediated : Bool
  deriving FromJson

structure ReadObservation where
  independentConsumerPath : Bool
  readDigest : Option String
  deriving FromJson

assurance_premise SerializedWriter where
  scope := RefundSubject
  evidence := WriterObservation
  tenant := RefundSubject.tenant
  supports := fun w => w.contenderSawBusy && w.retriedFromCommittedBalance && w.allWritesMediated

assurance_premise IndependentRead where
  scope := ExportProvenance.Subject
  evidence := ReadObservation
  tenant := ExportProvenance.Subject.tenant
  supports := fun r => r.independentConsumerPath && r.readDigest.isSome

assurance_dependency RefundCap on SerializedWriter using Refunds.refund_cap_from_capture
assurance_dependency SignedExport on IndependentRead using ExportProvenance.matched_iff_bound_bytes

structure Review where
  now : Nat
  refund : RefundSubject
  exportSubject : ExportProvenance.Subject
  writer : Option (PremiseEvidence RefundSubject WriterObservation)
  reader : Option (PremiseEvidence ExportProvenance.Subject ReadObservation)
  deriving FromJson

def review (i : Review) : Json :=
  Json.mkObj [("refund", RefundCap.report i.refund i.now i.writer),
              ("export", SignedExport.report i.exportSubject i.now i.reader)]

end AssuranceRuntime.OperationalPremises
