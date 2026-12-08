import AssuranceAgent.Check
import AssuranceAgent.Goals
set_option warningAsError true

set_option linter.unusedSimpArgs false in
/-- Checked contribution for AgentGoals.TwoWrites. -/
@[assurance_rule] theorem AssuranceLib.Agent.two_writes_isolate : AgentGoals.TwoWrites := by
  unfold AgentGoals.TwoWrites
  intros
  first
  | agent_trial 0 (simp (disch := assumption) only [AssuranceLib.other_tenant_unchanged])
#agent_receipt AssuranceLib.Agent.two_writes_isolate against AgentGoals.TwoWrites

set_option linter.unusedSimpArgs false in
/-- Checked contribution for AgentGoals.StableObservation. -/
@[assurance_rule] theorem AssuranceLib.Agent.stable_observation : AgentGoals.StableObservation := by
  unfold AgentGoals.StableObservation
  intros
  first
  | agent_trial 0 (simp (disch := assumption) only [AssuranceLib.replay_stable, Assurance.Deployment.journal_complete, Assurance.Deployment.rejected_stays_empty])
#agent_receipt AssuranceLib.Agent.stable_observation against AgentGoals.StableObservation
