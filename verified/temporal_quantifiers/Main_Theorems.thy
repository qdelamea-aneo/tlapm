(*  Title:   Main_Theorems.thy
    Content: the results in one place, and a check that they depend on no oracle (hence no sorry)
*)

section \<open>Summary\<close>

theory Main_Theorems
  imports Counterexamples Auxiliary_Variables
begin

text \<open>
  The kernel of the calculus: the four statements that tlapm has to trust, for one concrete type
  of values (\<open>seq_value\<close>, the functions from numbers to numbers) and any type \<open>'x\<close> of variables.
  The general statements, for every type of values, have the same names in the theories
  \<open>Substitution\<close>, \<open>Temporal_Quantifiers\<close> and \<open>Kernel_Axioms\<close>.
\<close>

theorem kernel:
  fixes F G C :: "('x, seq_value) formula" and x v h t k s :: 'x
  shows Intro: "\<turnstile> subst x e F \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: F)"
    and Elim: "\<turnstile> C \<^bold>\<and> F \<^bold>\<longrightarrow> G \<Longrightarrow> insensitive C \<Longrightarrow> independent {x} C \<Longrightarrow>
        insensitive G \<Longrightarrow> independent {x} G \<Longrightarrow> \<turnstile> C \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<longrightarrow> G"
    and Trace: "v \<noteq> h \<Longrightarrow> v \<noteq> t \<Longrightarrow> h \<noteq> t \<Longrightarrow>
        \<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<exists>\<^bold>\<exists>h: \<^bold>\<exists>\<^bold>\<exists>t: seq_values.Trace v h t)"
    and Insert: "v \<noteq> s \<Longrightarrow> k \<noteq> s \<Longrightarrow>
        \<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<forall>\<^bold>\<forall>k: \<box>(Init (\<lambda>w. w k \<in> range sv_num - {sv_num 0})) \<^bold>\<longrightarrow>
              (\<^bold>\<exists>\<^bold>\<exists>s: seq_values.Insert v k s))"
  by (rule EE_intro, rule EE_elim, assumption+, rule seq_values.TRACE, assumption+,
      rule seq_values.INSERT)

text \<open>
  The build fails here if one of the theorems uses an oracle; \<open>sorry\<close> is one.  The theories contain
  no \<open>axiomatization\<close>.
\<close>

ML \<open>
  val main_theorems =
    @{thms kernel stut_eq_iff_slowdown collapse_equation insensitive_iff_slowdown
      insensitive_WF insensitive_SF insensitive_EE independent_EE independent_EE_other
      EE_intro EE_elim EE_unique EE_commute EE_iff_erase Neg_EE AA_elim AA_intro
      subst_EE subst_ENABLED_unprimed subst_ENABLED_fresh subst_fairness_fresh
      tla_values_satisfiable no_tla_values_on_nat
      tla_values.TRACE tla_numbers.INSERT tla_numbers.TRACE_needs_sequences
      elim_unsound_for_action_goal elim_unsound_for_action_context EE_action_depends_on_hidden
      printed_definition_wrong tla_numbers.INSERT_without_premise_contradictory
      ENABLED_intro_unsound WF_intro_unsound
      History Prediction tla_numbers.StutterAfter};
  val () =
    if null (Thm_Deps.all_oracles main_theorems) then ()
    else error "a main theorem depends on an oracle";
\<close>

end
