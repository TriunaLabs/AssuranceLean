import AssuranceRuntime.ContextGuard
import AssuranceRuntime.Custody
import AssuranceLean.Curriculum
import AssuranceLean.EvidenceProfiles
import AssuranceLean.Language
set_option warningAsError true
open AssuranceRuntime.ContextGuard AssuranceRuntime.Custody Assurance.Curriculum Assurance.Profiles

run_cmd
  Lean.Elab.Command.liftTermElabM do
    for n in [``ordinary, ``lineage, ``no_native, ``exact_resume, ``no_implicit_authority, ``gates,
              ``limit, ``no_unknown, ``composite, ``stale, ``one_domain, ``absent_coverage,
              ``no_inference_export, ``bounded_export, ``half_open, ``union_exact, ``once_per_tick,
              ``requires_current, ``no_ticket_override, ``Assurance.Curriculum.resume, ``exact_survivor,
              ``agreement, ``enumerates, ``minimum_iff, ``unique, ``invalid, ``exact_fraction,
              ``actual_union, ``one_reference, ``supported, ``held, ``all_required, ``virtual_only,
              ``Assurance.Research.observedAgreementProof, ``Assurance.Research.difference_impossible,
              ``Assurance.Research.gated, ``Assurance.Research.distinct_worlds, ``Assurance.Research.attribution,
              ``Assurance.Patent.all_times, ``Assurance.Patent.no_times, ``Assurance.Legal.timestamp_only,
              ``Assurance.PaymentRetry.never_stage_twice, ``Assurance.PaymentRetry.exact_replay] do
      Assurance.Language.auditAxioms n

#guard !unanimous []
#guard !single ⟨["A","B"], [["A"],["B"]], 1, 2, 3, [true], false⟩
#guard !protectedProfile ⟨true, ["one"], [⟨["one"], true⟩]⟩
#guard protectedProfile ⟨true, ["one","two"], [⟨["one","two"], true⟩]⟩
#guard (unionTicks [⟨1,4⟩,⟨3,6⟩] ⟨2,7⟩).length == 4
#guard invoice (List.replicate 7 .yes)
#guard !invoice (List.replicate 7 .unknown)
