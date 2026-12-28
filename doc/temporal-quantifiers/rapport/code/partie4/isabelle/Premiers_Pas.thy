(* A first contact with Isabelle: a definition, a proof, an unproved statement. *)
theory Premiers_Pas
  imports TLA_EE.Temporal_Quantifiers
begin

text \<open>A formula is a function from behaviors to truth values.  This one says that \<open>x\<close> never changes.\<close>

definition never_changes :: "'x \<Rightarrow> ('x, 'v) formula"
  where "never_changes x = (\<lambda>\<sigma>. \<forall>n. \<sigma> n x = \<sigma> 0 x)"

theorem five_seven:
  assumes "never_changes x \<sigma>"
  shows "\<sigma> 5 x = \<sigma> 7 x"
proof -
  have "\<sigma> 5 x = \<sigma> 0 x" using assms by (simp add: never_changes_def)
  moreover have "\<sigma> 7 x = \<sigma> 0 x" using assms by (simp add: never_changes_def)
  ultimately show ?thesis by simp
qed

text \<open>A statement that is accepted without proof, and a theorem that uses it.\<close>

lemma not_proved: "\<sigma> 5 x = \<sigma> 7 x" sorry
theorem looks_proved: "\<sigma> 7 x = \<sigma> 5 x" by (rule not_proved[symmetric])

thm_oracles five_seven
thm_oracles looks_proved

ML \<open>
  val n = length (Thm_Deps.all_oracles @{thms five_seven});
  val m = length (Thm_Deps.all_oracles @{thms looks_proved});
  writeln ("five_seven: " ^ string_of_int n ^ " oracle(s); looks_proved: " ^ string_of_int m ^ " oracle(s)")
\<close>
end
