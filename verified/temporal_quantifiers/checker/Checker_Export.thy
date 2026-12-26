(*  Title:   Checker_Export.thy
    Content: the export of the checker to OCaml; a check that the theorems depend on no oracle
*)

section \<open>Export\<close>

theory Checker_Export
  imports Closed_Formulas
begin

text \<open>
  The build fails here if one of the theorems uses an oracle; \<open>sorry\<close> is one.
\<close>

ML \<open>
  val checker_theorems =
    @{thms standard_interpretation.checker_sound standard_interpretation.checker_sound_no_facts
      standard_interpretation.TRACE_valid standard_interpretation.INSERT_valid
      tla_interpretation.proved_step_is_derived tla_interpretation.denotes_connectives
      tla_interpretation.denotes_state tla_interpretation.denotes_action
      tla_interpretation.denotes_square tla_interpretation.denotes_ENABLED
      tla_interpretation.denotes_fairness tla_interpretation.denotes_EE
      sv.standard_interpretation_axioms};
  val () =
    if null (Thm_Deps.all_oracles checker_theorems) then ()
    else error "a theorem about the checker depends on an oracle";
\<close>

text \<open>
  One OCaml module, \<open>Ee_checker\<close>.  Trusted code uses \<open>check\<close>, the types \<open>tm\<close>, \<open>hyp\<close>, \<open>obligation\<close>, \<open>rule\<close>, and the
  abbreviations.  The other functions are there for code that needs no trust: the search for witnesses,
  and the explanation of a refusal.
\<close>

export_code
    check trace_formula insert_formula mk_neq mk_dia mk_AA mk_angle mk_dia_angle mk_WF mk_SF
    level si wf same regroup allowed lifts replace conjuncts readings ee_body aa_body ee_instance aa_instance
    available assumptions sequents context_si outside names among Obligation Assumed EEIntro Plus PState TVar Suc
  in OCaml module_name Ee_checker file_prefix ee_checker

end
