import AssuranceRuntime.ContextGuard
import AssuranceRuntime.ContextReuse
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
              ``Assurance.PaymentRetry.never_stage_twice, ``Assurance.PaymentRetry.exact_replay,
              ``Assurance.Completeness.complete_iff, ``Assurance.Completeness.required_witness,
              ``Assurance.Completeness.omitted, ``Assurance.Completeness.no_reuse,
              ``Assurance.Completeness.all_usable, ``prior_use_complete,
              ``Assurance.Research.research_complete, ``Assurance.Research.submission_checked,
              ``Assurance.Correspondence.agrees_iff, ``Assurance.Correspondence.reject_mismatch,
              ``Assurance.Correspondence.supported_role, ``Assurance.Research.study_correspondence,
              ``Assurance.Research.same_counts, ``use_correspondence,
              ``AssuranceRuntime.ContextReuse.exact_reuse, ``AssuranceRuntime.ContextReuse.reject_drift,
              ``AssuranceRuntime.ContextReuse.research_review, ``AssuranceRuntime.ContextReuse.practice_review,
              ``AssuranceRuntime.ContextReuse.before_dispatch, ``AssuranceRuntime.ContextReuse.before_accept,
              ``AssuranceRuntime.ContextReuse.blocked_source, ``AssuranceRuntime.ContextReuse.stale_step,
              ``AssuranceRuntime.ContextReuse.exact_impact, ``AssuranceRuntime.ContextReuse.restart_append,
              ``AssuranceRuntime.ContextReuse.disjoint_append,
              ``AssuranceRuntime.ContextReuse.restart_preserves, ``AssuranceRuntime.ContextReuse.restart_denies,
              ``AssuranceRuntime.ContextReuse.terminal, ``AssuranceRuntime.ContextReuse.no_revival] do
      Assurance.Language.auditAxioms n

#guard !unanimous []
#guard !single ⟨⟨"x","op","","","site","cfg","tx",1,"effect","y"⟩,
  ["A","B"], [["A"],["B"]], 1, 2, 3, "", [], false⟩
#guard !protectedProfile ⟨true, ["one"], [⟨["one"], true⟩]⟩
#guard protectedProfile ⟨true, ["one","two"], [⟨["one","two"], true⟩]⟩
#guard (unionTicks [⟨1,4⟩,⟨3,6⟩] ⟨2,7⟩).length == 4
#guard invoice (List.replicate 7 .yes)
#guard !invoice (List.replicate 7 .unknown)
