import Lake
open Lake DSL
package assuranceLean where
  version := v!"0.16.0-alpha.1"
@[default_target]
lean_lib AssuranceLean

lean_lib IncrementTest

lean_lib AssuranceLib

lean_lib AssuranceAgent where
  roots := #[`AssuranceAgent.Check, `AssuranceAgent.Goals]

lean_lib AssuranceRuntime
@[default_target]
lean_exe assurance_gate where
  root := `RuntimeGate

@[default_target]
lean_exe adapter_check where
  root := `AdapterCheck

lean_exe refund_gate where
  root := `RefundGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

@[default_target]
lean_exe refund_receipt_info where
  root := `RefundReceiptInfo

lean_exe observe_signed_export where
  root := `ObserveSignedExport

lean_exe case_history where
  root := `CaseHistoryGate

lean_exe premise_review where
  root := `PremiseReview

lean_exe context_check where
  root := `ContextGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe codeguard_check where
  root := `CodeGuardGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe enterprise_check where
  root := `EnterpriseGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe guarded_review where
  root := `GuardGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe argument_review where
  root := `ArgumentGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe revalidate where
  root := `RevalidationGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe resolve_review where
  root := `ResolutionGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe minimum_evidence where
  root := `MinimumEvidenceGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]

lean_exe derive_obligations where
  root := `ObligationGate
  moreLinkArgs := if System.Platform.isWindows then #["-Wl,--no-insert-timestamp"] else #[]
