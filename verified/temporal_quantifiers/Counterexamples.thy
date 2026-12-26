(*  Title:   Counterexamples.thy
    Content: the side conditions of the rules cannot be dropped
*)

section \<open>Counterexamples\<close>

theory Counterexamples
  imports Substitution Kernel_Axioms
begin

text \<open>Two variables, with numbers as values, are enough.\<close>

datatype var = X | Y

text \<open>\<open>beh a b\<close> is the behavior in which \<open>X\<close> has the values \<open>a 0, a 1, \<dots>\<close> and \<open>Y\<close> the values
  \<open>b 0, b 1, \<dots>\<close>\<close>

definition beh :: "(nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (var, nat) behavior"
  where "beh a b = (\<lambda>n z. case z of X \<Rightarrow> a n | Y \<Rightarrow> b n)"

lemma beh [simp]: "beh a b n X = a n" "beh a b n Y = b n"
  by (simp_all add: beh_def)

lemma same_state: "s X = t X \<Longrightarrow> s Y = t Y \<Longrightarrow> s = t" for s t :: "(var, 'v) state"
  by (rule ext, rename_tac z, case_tac z) simp_all

lemma beh_except_X: "beh a b \<simeq>\<^bsub>{X}\<^esub> beh c b"
  by (simp add: Equal_except_def equal_except_def beh_def split: var.split)


subsection \<open>Elimination with an action\<close>

text \<open>
  The first change of \<open>\<langle>X, Y\<rangle>\<close> changes \<open>X\<close> from 0 to 1 and does not change \<open>Y\<close>:
\<close>

definition hidden_first :: "(var, nat) formula" where
  "hidden_first = (Init (\<lambda>s. s X = 0) \<^bold>\<and>
                   \<box>[\<lambda>s s'. s X = 0 \<longrightarrow> s' X = 1 \<and> s' Y = s Y]_(\<lambda>s. (s X, s Y)))"

definition Y_unchanged :: "(var, nat) formula" where
  "Y_unchanged = Step (\<lambda>s s'. s' Y = s Y)"

text \<open>
  This formula is a legal TLA formula, and it implies the action \<open>Y' = Y\<close>, in which \<open>X\<close> does not
  occur.  But \<open>\<exists>\<exists>X: hidden_first\<close> says nothing about \<open>Y\<close>: the step of \<open>X\<close> can always be inserted.
\<close>

lemma hidden_first_implies: "\<turnstile> hidden_first \<^bold>\<longrightarrow> Y_unchanged"
proof (rule valid_ImpI)
  fix \<sigma> :: "(var, nat) behavior"
  assume "\<sigma> \<Turnstile> hidden_first"
  then have "\<sigma> 0 X = 0"
    and "(\<sigma> 0 X = 0 \<longrightarrow> \<sigma> (Suc 0) X = 1 \<and> \<sigma> (Suc 0) Y = \<sigma> 0 Y) \<or>
         (\<sigma> (Suc 0) X, \<sigma> (Suc 0) Y) = (\<sigma> 0 X, \<sigma> 0 Y)"
    unfolding hidden_first_def Conj_def sat_Always_Step square_def by (simp add: Init_def, blast)
  then show "\<sigma> \<Turnstile> Y_unchanged" by (auto simp: Y_unchanged_def Step_def)
qed

lemma EE_hidden_first:
  "beh (\<lambda>_. 0) (\<lambda>n. if n = 0 then 0 else 1) \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: hidden_first)"
proof -
  let ?\<sigma> = "beh (\<lambda>_. 0) (\<lambda>n. if n = 0 then 0 else 1)"
  have delay: "slowdown (\<lambda>n. n - 1)" by (rule slowdownI) (auto intro: exI[of _ "Suc _"])
  let ?b = "\<lambda>n::nat. if n \<le> 1 then 0 else 1 :: nat"
  have "?\<sigma> \<circ> (\<lambda>n. n - 1) = beh (\<lambda>_. 0) ?b" by (auto simp: beh_def fun_eq_iff split: var.split)
  then have "?\<sigma> \<approx> beh (\<lambda>_. 0) ?b" using stut_slowdown[OF delay, of ?\<sigma>] by (simp add: stut_sym)
  moreover have "beh (\<lambda>n. if n = 0 then 0 else 1) ?b \<Turnstile> hidden_first"
    by (simp add: hidden_first_def Conj_def Init_def sat_Always_Step square_def)
  ultimately show ?thesis unfolding EE_def using beh_except_X by blast
qed

theorem elim_unsound_for_action_goal:
  "insensitive hidden_first"
  "independent {X} Y_unchanged"
  "\<turnstile> hidden_first \<^bold>\<longrightarrow> Y_unchanged"
  "\<not> (\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: hidden_first) \<^bold>\<longrightarrow> Y_unchanged)"
proof -
  show "insensitive hidden_first" unfolding hidden_first_def by (intro insens)
  show "independent {X} Y_unchanged"
    by (simp add: Y_unchanged_def independent_def Step_def Equal_except_def equal_except_def)
  show "\<turnstile> hidden_first \<^bold>\<longrightarrow> Y_unchanged" by (rule hidden_first_implies)
  show "\<not> (\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: hidden_first) \<^bold>\<longrightarrow> Y_unchanged)"
  proof
    let ?\<sigma> = "beh (\<lambda>_. 0) (\<lambda>n. if n = 0 then 0 else 1)"
    assume "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: hidden_first) \<^bold>\<longrightarrow> Y_unchanged"
    then have "(\<^bold>\<exists>\<^bold>\<exists>X: hidden_first) ?\<sigma> \<longrightarrow> Y_unchanged ?\<sigma>" unfolding valid_def Imp_def by (rule spec)
    then have "?\<sigma> \<Turnstile> Y_unchanged" using EE_hidden_first by (rule mp)
    then show False by (simp add: Y_unchanged_def Step_def)
  qed
qed

text \<open>The same with an action in the context \<open>C\<close>, here \<open>Y' \<noteq> Y\<close>, and the goal \<open>FALSE\<close>.\<close>

theorem elim_unsound_for_action_context:
  "independent {X} (\<^bold>\<not> Y_unchanged)"
  "\<turnstile> \<^bold>\<not> Y_unchanged \<^bold>\<and> hidden_first \<^bold>\<longrightarrow> FALSEt"
  "\<not> (\<turnstile> \<^bold>\<not> Y_unchanged \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>X: hidden_first) \<^bold>\<longrightarrow> FALSEt)"
proof -
  show "independent {X} (\<^bold>\<not> Y_unchanged)"
    using elim_unsound_for_action_goal(2) by (rule indep)
  show "\<turnstile> \<^bold>\<not> Y_unchanged \<^bold>\<and> hidden_first \<^bold>\<longrightarrow> FALSEt"
    using hidden_first_implies by (auto simp: valid_def connective_defs)
  show "\<not> (\<turnstile> \<^bold>\<not> Y_unchanged \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>X: hidden_first) \<^bold>\<longrightarrow> FALSEt)"
    using elim_unsound_for_action_goal(4) by (auto simp: valid_def connective_defs)
qed


subsection \<open>A body that is sensitive to stuttering\<close>

text \<open>
  If \<open>F\<close> is an action, \<open>\<exists>\<exists>X: F\<close> may depend on \<open>X\<close>, although \<open>X\<close> is hidden, and although it does not
  even occur in \<open>F\<close>.  So a checker that decides ``\<open>X\<close> does not occur in \<open>C\<close>'' by looking at free
  variables must refuse such bodies inside \<open>C\<close> and \<open>G\<close>.
\<close>

theorem EE_action_depends_on_hidden:
  "independent {X} (\<^bold>\<not> Y_unchanged)"
  "\<not> independent {X} (\<^bold>\<exists>\<^bold>\<exists>X: \<^bold>\<not> Y_unchanged)"
proof -
  show "independent {X} (\<^bold>\<not> Y_unchanged)" by (rule elim_unsound_for_action_context(1))
  text \<open>\<open>Y\<close> changes in the second step; in \<open>\<sigma>'\<close>, \<open>X\<close> changes in the first step.\<close>
  let ?b = "\<lambda>n::nat. if n \<le> 1 then 0 else 1 :: nat"
  define \<sigma> where "\<sigma> = beh (\<lambda>_. 0) ?b"
  define \<sigma>' where "\<sigma>' = beh (\<lambda>n. if n = 0 then 0 else 1) ?b"
  have "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: \<^bold>\<not> Y_unchanged)"
  proof -
    let ?\<rho> = "beh (\<lambda>_. 0) (\<lambda>n. if n = 0 then 0 else 1)"
    have delay: "slowdown (\<lambda>n. n - 1)" by (rule slowdownI) (auto intro: exI[of _ "Suc _"])
    have "?\<rho> \<circ> (\<lambda>n. n - 1) = \<sigma>" by (auto simp: \<sigma>_def beh_def fun_eq_iff split: var.split)
    then have "\<sigma> \<approx> ?\<rho>" using stut_slowdown[OF delay, of ?\<rho>] by simp
    moreover have "?\<rho> \<Turnstile> (\<^bold>\<not> Y_unchanged)" by (simp add: Neg_def Y_unchanged_def Step_def)
    ultimately show ?thesis unfolding EE_def using Equal_except_refl by blast
  qed
  moreover have "\<not> (\<sigma>' \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: \<^bold>\<not> Y_unchanged))"
  proof
    assume "\<sigma>' \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: \<^bold>\<not> Y_unchanged)"
    then obtain \<rho> \<tau> where \<rho>: "\<sigma>' \<approx> \<rho>" "\<rho> \<simeq>\<^bsub>{X}\<^esub> \<tau>" "\<tau> \<Turnstile> (\<^bold>\<not> Y_unchanged)" by (auto simp: EE_def)
    then have change: "\<rho> (Suc 0) Y \<noteq> \<rho> 0 Y"
      by (simp add: Neg_def Y_unchanged_def Step_def Equal_except_def equal_except_def)
    obtain f g where f: "slowdown f" and g: "slowdown g" and fg: "\<sigma>' \<circ> f = \<rho> \<circ> g"
      using \<rho>(1) stut_eq_iff_slowdown by blast
    have fg': "\<sigma>' (f n) = \<rho> (g n)" for n using fg by (metis comp_apply)
    obtain n where n: "g n = 0" "g (Suc n) = Suc 0" using slowdown_crosses[OF g] by metis
    have "\<sigma>' (f n) X = \<sigma>' 0 X" using fg'[of n] n(1) stut_first[OF \<rho>(1)] by simp
    then have "f n = 0" by (simp add: \<sigma>'_def split: if_splits)
    then have "f (Suc n) \<le> 1" using slowdown_step[OF f, of n] by auto
    then have "\<sigma>' (f (Suc n)) Y = \<sigma>' (f n) Y" using \<open>f n = 0\<close> by (simp add: \<sigma>'_def)
    then show False using change fg'[of n] fg'[of "Suc n"] n by simp
  qed
  moreover have "\<sigma> \<simeq>\<^bsub>{X}\<^esub> \<sigma>'" unfolding \<sigma>_def \<sigma>'_def by (rule beh_except_X)
  ultimately show "\<not> independent {X} (\<^bold>\<exists>\<^bold>\<exists>X: \<^bold>\<not> Y_unchanged)" by (metis independent_def)
qed


subsection \<open>The definition printed in \<^emph>\<open>Specifying Systems\<close>, page 316\<close>

text \<open>
  The book first removes stuttering and then compares, except for \<open>x\<close>.  Its \<open>\<natural>\<sigma>\<close> is a sequence with
  domain \<open>{changes \<sigma> i : i \<in> Nat}\<close>, finite if \<open>\<sigma>\<close> stops.  The formula as printed is not well typed;
  we take the reading of the erratum of 2005:
  \<open>\<sigma> \<sim>\<^sub>x \<tau> \<equiv> \<natural>\<sigma> = [n \<in> DOMAIN \<natural>\<tau> \<mapsto> (\<natural>\<tau>[n]) with x set to \<natural>\<sigma>[n](x)]\<close>.
\<close>

definition SS_similar :: "'x \<Rightarrow> ('x, 'v) behavior \<Rightarrow> ('x, 'v) behavior \<Rightarrow> bool"
  where "SS_similar x \<sigma> \<tau> \<longleftrightarrow>
    range (changes \<sigma>) = range (changes \<tau>) \<and>
    (\<forall>n \<in> range (changes \<tau>). \<natural>\<sigma> n = (\<natural>\<tau> n)(x := \<natural>\<sigma> n x))"

definition EE_printed :: "'x \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula"
  where "EE_printed x F = (\<lambda>\<sigma>. \<exists>\<tau>. SS_similar x \<sigma> \<tau> \<and> \<tau> \<Turnstile> F)"

definition X_is_0 :: "(var, nat) formula" where "X_is_0 = \<box>(Init (\<lambda>s. s X = 0))"

text \<open>
  With the printed definition \<open>\<exists>\<exists>X: \<box>(X = 0)\<close> is not valid, although its instance \<open>\<box>(0 = 0)\<close> is.
\<close>

theorem printed_definition_wrong:
  "\<not> (\<turnstile> EE_printed X X_is_0)"
  "\<turnstile> subst X (\<lambda>s. 0) X_is_0"
  "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: X_is_0)"
proof -
  show instance_valid: "\<turnstile> subst X (\<lambda>s. 0) X_is_0"
    by (simp add: valid_def X_is_0_def subst_def sat_Always_Init assign_def)
  then show "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: X_is_0)" by (rule EE_intro_valid)
  text \<open>\<open>X\<close> changes and \<open>Y\<close> does not.\<close>
  define \<sigma> where "\<sigma> = beh (\<lambda>n. if n = 0 then 0 else 1) (\<lambda>_. 0)"
  have "\<not> (\<sigma> \<Turnstile> EE_printed X X_is_0)"
  proof
    assume "\<sigma> \<Turnstile> EE_printed X X_is_0"
    then obtain \<tau> where range: "range (changes \<sigma>) = range (changes \<tau>)"
      and same: "\<And>n. \<natural>\<sigma> (changes \<tau> n) = (\<natural>\<tau> (changes \<tau> n))(X := \<natural>\<sigma> (changes \<tau> n) X)"
      and X: "\<And>n. \<tau> n X = 0"
      by (auto simp: EE_printed_def SS_similar_def X_is_0_def sat_Always_Init)
    have "\<tau> n Y = 0" for n
    proof -
      obtain i where i: "changes \<sigma> i = changes \<tau> n" using range by (metis rangeE rangeI)
      then have "\<sigma> i = (\<tau> n)(X := \<sigma> i X)"
        using same[of n] collapse_changes[of \<sigma> i] collapse_changes[of \<tau> n] by simp
      then have "\<sigma> i Y = ((\<tau> n)(X := \<sigma> i X)) Y" by (rule fun_cong)
      then show ?thesis by (simp add: \<sigma>_def)
    qed
    then have "\<tau> (Suc n) = \<tau> n" for n using X by (intro same_state) simp_all
    then have "changes \<tau> n = 0" for n by (induction n) simp_all
    then have "changes \<sigma> (Suc 0) = 0" using range by (metis rangeE rangeI)
    then have "\<sigma> (Suc 0) = \<sigma> 0" by (simp split: if_splits)
    then have "\<sigma> (Suc 0) X = \<sigma> 0 X" by (rule fun_cong)
    then show False by (simp add: \<sigma>_def)
  qed
  then show "\<not> (\<turnstile> EE_printed X X_is_0)" by (auto simp: valid_def)
qed


subsection \<open>INSERT without its premise\<close>

context tla_numbers
begin

text \<open>If \<open>k\<close> is always 0 there is no counter \<open>s\<close>: it stays at 0 and never changes.\<close>

theorem Insert_needs_premise:
  fixes v k s :: 'x
  assumes distinct: "v \<noteq> s" "k \<noteq> s"
  shows "\<turnstile> \<box>(Init (\<lambda>w. w k = num 0)) \<^bold>\<longrightarrow> \<^bold>\<not> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume k: "\<sigma> \<Turnstile> \<box>(Init (\<lambda>w. w k = num 0))"
  have "\<not> (\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s))"
  proof
    assume "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)"
    then obtain f \<tau> where \<tau>: "\<sigma> \<circ> f \<simeq>\<^bsub>{s}\<^esub> \<tau>" "\<tau> \<Turnstile> Insert v k s"
      unfolding EE_is_EE_set EE_set_iff_slowdown[OF insensitive_Insert] by blast
    have k0: "\<tau> n k = num 0" for n
    proof -
      have "\<tau> n k = \<sigma> (f n) k"
        using \<tau>(1) distinct by (simp add: Equal_except_def equal_except_def)
      then show ?thesis using k by (simp add: sat_Always_Init)
    qed
    have init: "\<tau> 0 s = \<tau> 0 k"
      and step: "(if \<tau> n s = num 0 then \<tau> (Suc n) s = \<tau> (Suc n) k
                  else \<tau> (Suc n) v = \<tau> n v \<and> \<tau> (Suc n) s = \<tau> n s \<ominus> num 1) \<or>
                 \<tau> (Suc n) s = \<tau> n s \<and> \<tau> (Suc n) v = \<tau> n v"
      and live: "\<exists>n\<ge>m. \<tau> n s = num 0 \<and> \<tau> (Suc n) s \<noteq> \<tau> n s" for n m
      using \<tau>(2) unfolding sat_Insert by blast+
    have "\<tau> n s = num 0" for n
    proof (induction n)
      case 0
      show ?case using init k0 by simp
    next
      case (Suc n)
      then show ?case using step[of n] k0[of "Suc n"] by auto
    qed
    then show False using live by metis
  qed
  then show "\<sigma> \<Turnstile> (\<^bold>\<not> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s))" by (simp add: Neg_def)
qed

text \<open>Hence the closed formula without the premise implies \<open>FALSE\<close>: as an axiom it would be
  inconsistent.\<close>

corollary INSERT_without_premise_contradictory:
  fixes v k s :: 'x
  assumes "v \<noteq> s" "k \<noteq> s"
  shows "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<forall>\<^bold>\<forall>k: \<^bold>\<exists>\<^bold>\<exists>s: Insert v k s) \<^bold>\<longrightarrow> FALSEt"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume "\<sigma> \<Turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<forall>\<^bold>\<forall>k: \<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)"
  then have "\<sigma> \<Turnstile> (\<^bold>\<forall>\<^bold>\<forall>k: \<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)" by (rule valid_ImpD[OF AA_elim_same])
  then have "\<sigma> \<Turnstile> subst k (\<lambda>_. num 0) (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)" by (rule valid_ImpD[OF AA_elim])
  then have "assign k (\<lambda>_. num 0) \<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)" by (simp add: subst_def)
  moreover have "assign k (\<lambda>_. num 0) \<sigma> \<Turnstile> \<box>(Init (\<lambda>w. w k = num 0))"
    by (simp add: sat_Always_Init assign_def)
  ultimately show "\<sigma> \<Turnstile> FALSEt"
    using valid_ImpD[OF Insert_needs_premise[OF assms]] by (auto simp: Neg_def)
qed

end


subsection \<open>Substitution under \<open>ENABLED\<close>\<close>

text \<open>
  \<open>X_only\<close> is \<open>X' \<noteq> X \<and> Y' = Y\<close>.  It is always enabled.  Replacing \<open>X\<close> by \<open>Y\<close> in its text gives
  \<open>Y' \<noteq> Y \<and> Y' = Y\<close>, which never is.  So from the valid \<open>\<not> ENABLED (Y' \<noteq> Y \<and> Y' = Y)\<close> one must
  not conclude \<open>\<exists>\<exists>X: \<not> ENABLED (X' \<noteq> X \<and> Y' = Y)\<close>, which is false in every behavior.
  Note that the witness \<open>Y\<close> is a variable: the condition is that \<open>Y\<close> does not occur in \<open>X_only\<close>.
\<close>

definition X_only :: "(var, nat) action" where "X_only = (\<lambda>s s'. s' X \<noteq> s X \<and> s' Y = s Y)"

lemma X_only_enabled: "ENABLED X_only s"
  unfolding ENABLED_def X_only_def by (rule exI[of _ "s(X := Suc (s X))"]) simp

lemma X_only_replaced: "\<not> ENABLED (subst_act X (\<lambda>s. s Y) X_only) s"
  by (simp add: ENABLED_def X_only_def subst_act_def)

theorem ENABLED_intro_unsound:
  "\<turnstile> \<^bold>\<not> Init (ENABLED (subst_act X (\<lambda>s. s Y) X_only))"
  "\<turnstile> \<^bold>\<not> (\<^bold>\<exists>\<^bold>\<exists>X: \<^bold>\<not> Init (ENABLED X_only))"
  by (simp_all add: valid_def Neg_def Init_def EE_def X_only_enabled X_only_replaced)

text \<open>
  The same error through fairness.  \<open>WF\<^sub>X (X_only) \<and> \<box>[FALSE]\<^sub>X\<close> is contradictory; its text with \<open>Y\<close>
  for \<open>X\<close> is satisfied when \<open>Y\<close> never changes.
\<close>

definition X_fair :: "(var, nat) formula"
  where "X_fair = (WF (\<lambda>s. s X) X_only \<^bold>\<and> \<box>[\<lambda>s s'. False]_(\<lambda>s. s X))"
definition X_fair_text :: "(var, nat) formula" \<comment> \<open>\<open>X_fair\<close> with \<open>Y\<close> written for \<open>X\<close>\<close>
  where "X_fair_text = (WF (\<lambda>s. s Y) (subst_act X (\<lambda>s. s Y) X_only) \<^bold>\<and> \<box>[\<lambda>s s'. False]_(\<lambda>s. s Y))"

theorem WF_intro_unsound:
  "beh a (\<lambda>_. 0) \<Turnstile> X_fair_text"
  "\<not> (\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: X_fair))"
proof -
  have "\<not> ENABLED (angle (subst_act X (\<lambda>s. s Y) X_only) (\<lambda>s. s Y)) s" for s
    using X_only_replaced by (simp add: ENABLED_def angle_def)
  then show "beh a (\<lambda>_. 0) \<Turnstile> X_fair_text"
    unfolding X_fair_text_def WF_def Conj_def Disj_def sat_Always_Eventually sat_suffix_Init
      sat_Always_Step by (auto simp: square_def)
  have "\<not> (\<tau> \<Turnstile> X_fair)" for \<tau>
  proof
    assume "\<tau> \<Turnstile> X_fair"
    then have stays: "\<tau> (Suc n) X = \<tau> n X" for n
      unfolding X_fair_def Conj_def sat_Always_Step by (simp add: square_def)
    have "\<tau> \<Turnstile> WF (\<lambda>s. s X) X_only" using \<open>\<tau> \<Turnstile> X_fair\<close> by (simp add: X_fair_def Conj_def)
    moreover have "ENABLED (angle X_only (\<lambda>s. s X)) s" for s
      using X_only_enabled[of s] by (auto simp: ENABLED_def angle_def X_only_def)
    ultimately obtain n where "\<tau> (Suc n) X \<noteq> \<tau> n X"
      unfolding WF_def Disj_def sat_Always_Eventually sat_suffix_Init sat_suffix_Step angle_def
      by blast
    then show False using stays by blast
  qed
  then show "\<not> (\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>X: X_fair))" by (simp add: EE_def)
qed

end
