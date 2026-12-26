(*  Title:   Main_Results.thy
    Content: a check that the theorems of this session depend on no oracle
*)

section \<open>Main results\<close>

theory Main_Results
  imports Proof_Steps Instance Enabled_Rewrites Times Auxiliary_Library Composition
begin

text \<open>The build fails here if one of the theorems uses an oracle; \<open>sorry\<close> is one.\<close>

ML \<open>
  val theorems =
    @{thms TLA.module_sound TLA.proof_sound TLA.prover_accepts TLA.PTL_accepts TLA.checker_accepts
      TLA.ENABLEDrules ENABLEDrules_needs_condition
      denotations_now.cdot_rule cdot_assoc cdot_disj cdot_state cdot_enabled cdot_mono cdot_invariant cdot_square
      standard_interpretation.checker_obligation_accepted
      denotations.By_Only_assertion denotations.mark_of_alias_is_free
      tla_interpretation.always_sound tla_interpretation.always_box
      truth_values.enabled_either truth_values.enabled_exists truth_values.enabled_ifthen
      truth_values.enabled_both truth_values.enabled_state truth_values.enabled_assignment
      truth_values.enabled_member truth_values.enabled_case truth_values.enabled_state_needs_boolean
      tla_functions.Prophecy_Array_exists tla_numbers.StutterBefore};
  val () =
    if null (Thm_Deps.all_oracles theorems) then ()
    else error "a theorem depends on an oracle";
\<close>

end
