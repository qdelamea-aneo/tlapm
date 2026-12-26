(*  Title:   Temporal_Quantifiers.thy
    Content: \EE and \AA by definition (49) of "The Temporal Logic of Actions", and their laws
*)

section \<open>The temporal quantifiers\<close>

theory Temporal_Quantifiers
  imports Formulas
begin

subsection \<open>Definitions\<close>

text \<open>
  Equation (49) of \<^emph>\<open>The Temporal Logic of Actions\<close>: \<open>\<sigma>\<close> satisfies \<open>\<exists>\<exists>x: F\<close> if, after adding or
  removing stuttering steps (this gives \<open>\<rho>\<close>), and then changing the values of \<open>x\<close> (this gives \<open>\<tau>\<close>),
  one can obtain a behavior that satisfies \<open>F\<close>.  Here \<open>x\<close> is an element of the type of variables,
  not a variable of the logic: nothing is bound in the sense of Isabelle.
\<close>

definition EE :: "'x \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (\<open>(\<^bold>\<exists>\<^bold>\<exists>_: _)\<close> [51, 10] 10)
  where "(\<^bold>\<exists>\<^bold>\<exists>x: F) = (\<lambda>\<sigma>. \<exists>\<rho> \<tau>. \<sigma> \<approx> \<rho> \<and> \<rho> \<simeq>\<^bsub>{x}\<^esub> \<tau> \<and> \<tau> \<Turnstile> F)"

definition AA :: "'x \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (\<open>(\<^bold>\<forall>\<^bold>\<forall>_: _)\<close> [51, 10] 10)
  where "(\<^bold>\<forall>\<^bold>\<forall>x: F) = (\<^bold>\<not> (\<^bold>\<exists>\<^bold>\<exists>x: \<^bold>\<not> F))"

text \<open>
  The same definition for a set \<open>X\<close> of variables.  It is a device for the proofs; it also shows that
  \<open>\<exists>\<exists>x: \<exists>\<exists>y: F\<close> hides the pair of variables (theorem \<open>EE_EE\<close>).
\<close>

definition EE_set :: "'x set \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula"
  where "EE_set X F = (\<lambda>\<sigma>. \<exists>\<rho> \<tau>. \<sigma> \<approx> \<rho> \<and> \<rho> \<simeq>\<^bsub>X\<^esub> \<tau> \<and> \<tau> \<Turnstile> F)"

lemma EE_is_EE_set: "(\<^bold>\<exists>\<^bold>\<exists>x: F) = EE_set {x} F"
  by (simp add: EE_def EE_set_def)


subsection \<open>Introduction and elimination\<close>

theorem EE_set_intro: "\<turnstile> F \<^bold>\<longrightarrow> EE_set X F"
  unfolding valid_def Imp_def EE_set_def by (meson Equal_except_refl stut_refl)

theorem EE_set_elim:
  assumes valid: "\<turnstile> C \<^bold>\<and> F \<^bold>\<longrightarrow> G"
    and C: "insensitive C" "independent X C"
    and G: "insensitive G" "independent X G"
  shows "\<turnstile> C \<^bold>\<and> EE_set X F \<^bold>\<longrightarrow> G"
  unfolding valid_def Imp_def Conj_def
proof (intro allI impI)
  fix \<sigma>
  assume "\<sigma> \<Turnstile> C \<and> \<sigma> \<Turnstile> EE_set X F"
  then obtain \<rho> \<tau> where \<sigma>: "\<sigma> \<Turnstile> C" and \<rho>: "\<sigma> \<approx> \<rho>" and \<tau>: "\<rho> \<simeq>\<^bsub>X\<^esub> \<tau>" "\<tau> \<Turnstile> F"
    by (auto simp: EE_set_def)
  have "\<rho> \<Turnstile> C" using C(1) \<rho> \<sigma> by (rule insensitive_stut)
  with C(2) \<tau>(1) have "\<tau> \<Turnstile> C" by (rule independentD)
  then have "\<tau> \<Turnstile> G" using valid \<tau>(2) by (simp add: valid_def Imp_def Conj_def)
  with G(2) Equal_except_sym[OF \<tau>(1)] have "\<rho> \<Turnstile> G" by (rule independentD)
  with G(1) stut_sym[OF \<rho>] show "\<sigma> \<Turnstile> G" by (rule insensitive_stut)
qed

text \<open>
  The two rules for one variable.  Elimination has a context \<open>C\<close>: the conjunction of the
  assumptions.  \<open>C\<close> and \<open>G\<close> must be insensitive and must not contain \<open>x\<close>.  \<^emph>\<open>Nothing is required of
  \<open>F\<close>.\<close>  Introduction is here the case where the witness is \<open>x\<close> itself; the general rule, with a
  state function, is in the theory \<open>Substitution\<close>.
\<close>

theorem EE_intro_same: "\<turnstile> F \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: F)"
  unfolding EE_is_EE_set by (rule EE_set_intro)

theorem EE_elim:
  assumes "\<turnstile> C \<^bold>\<and> F \<^bold>\<longrightarrow> G"
    and "insensitive C" "independent {x} C" "insensitive G" "independent {x} G"
  shows "\<turnstile> C \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<longrightarrow> G"
  unfolding EE_is_EE_set using assms by (rule EE_set_elim)

lemma EE_set_mono:
  assumes "\<turnstile> F \<^bold>\<longrightarrow> G"
  shows "\<turnstile> EE_set X F \<^bold>\<longrightarrow> EE_set X G"
  using assms unfolding valid_def Imp_def EE_set_def by blast

theorem EE_mono: "\<turnstile> F \<^bold>\<longrightarrow> G \<Longrightarrow> \<turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: G)"
  unfolding EE_is_EE_set by (rule EE_set_mono)


subsection \<open>\<open>\<exists>\<exists>x: F\<close> is insensitive to stuttering and independent of \<open>x\<close>\<close>

theorem insensitive_EE_set [insens]: "insensitive (EE_set X F)"
  unfolding insensitive_def EE_set_def by (meson stut_sym stut_trans)

theorem insensitive_EE [insens]: "insensitive (\<^bold>\<exists>\<^bold>\<exists>x: F)"
  unfolding EE_is_EE_set by (rule insensitive_EE_set)

text \<open>If \<open>F\<close> is insensitive, it is enough to add stuttering steps to \<open>\<sigma>\<close>, never to remove any.\<close>

lemma EE_set_iff_slowdown:
  assumes F: "insensitive F"
  shows "(\<sigma> \<Turnstile> EE_set X F) \<longleftrightarrow> (\<exists>f \<tau>. slowdown f \<and> \<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau> \<and> \<tau> \<Turnstile> F)"
proof
  assume "\<sigma> \<Turnstile> EE_set X F"
  then obtain \<rho> \<tau> where \<rho>: "\<sigma> \<approx> \<rho>" "\<rho> \<simeq>\<^bsub>X\<^esub> \<tau>" and \<tau>: "\<tau> \<Turnstile> F" by (auto simp: EE_set_def)
  then obtain f g where fg: "slowdown f" "slowdown g" "\<sigma> \<circ> f = \<rho> \<circ> g"
    using stut_eq_iff_slowdown by blast
  have "\<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau> \<circ> g" unfolding fg(3) using \<rho>(2) by (rule Equal_except_comp)
  moreover have "\<tau> \<circ> g \<Turnstile> F" using insensitiveD[OF F fg(2)] \<tau> by blast
  ultimately show "\<exists>f \<tau>. slowdown f \<and> \<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau> \<and> \<tau> \<Turnstile> F" using fg(1) by blast
next
  assume "\<exists>f \<tau>. slowdown f \<and> \<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau> \<and> \<tau> \<Turnstile> F"
  then show "\<sigma> \<Turnstile> EE_set X F" unfolding EE_set_def using stut_slowdown stut_sym by blast
qed

text \<open>
  For independence, \<open>F\<close> must be insensitive (a counterexample is in the theory \<open>Counterexamples\<close>).
  The proof also covers variables \<open>Y\<close> that do not occur in \<open>F\<close>.
\<close>

theorem independent_EE_set:
  fixes F :: "('x, 'v) formula"
  assumes F: "insensitive F" "independent Y F"
  shows "independent (X \<union> Y) (EE_set X F)"
proof -
  have "\<sigma>' \<Turnstile> EE_set X F" if same: "\<sigma> \<simeq>\<^bsub>X \<union> Y\<^esub> \<sigma>'" and \<sigma>: "\<sigma> \<Turnstile> EE_set X F"
    for \<sigma> \<sigma>' :: "('x, 'v) behavior"
  proof -
    obtain f \<tau> where f: "slowdown f" and \<tau>: "\<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau>" "\<tau> \<Turnstile> F"
      using \<sigma> by (auto simp: EE_set_iff_slowdown[OF F(1)])
    text \<open>\<open>\<tau>'\<close> takes the variables \<open>X\<close> from \<open>\<tau>\<close> and the other ones from \<open>\<sigma>'\<close>.\<close>
    define \<tau>' where "\<tau>' n y = (if y \<in> X then \<tau> n y else \<sigma>' (f n) y)" for n y
    have "\<sigma>' \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau>'" by (simp add: Equal_except_def equal_except_def \<tau>'_def)
    moreover have "\<tau> \<simeq>\<^bsub>Y\<^esub> \<tau>'"
      using same \<tau>(1) by (simp add: Equal_except_def equal_except_def \<tau>'_def) metis
    then have "\<tau>' \<Turnstile> F" using F(2) \<tau>(2) by (metis independentD)
    ultimately show ?thesis using f by (auto simp: EE_set_iff_slowdown[OF F(1)])
  qed
  then show ?thesis unfolding independent_def using Equal_except_sym by blast
qed

lemma independent_subset: "independent X F \<Longrightarrow> Y \<subseteq> X \<Longrightarrow> independent Y F"
proof -
  assume F: "independent X F" and YX: "Y \<subseteq> X"
  have "\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau>" if "\<sigma> \<simeq>\<^bsub>Y\<^esub> \<tau>" for \<sigma> \<tau> :: "('a, 'b) behavior"
    using that YX by (auto simp: Equal_except_def equal_except_def)
  then show "independent Y F" using F unfolding independent_def by blast
qed

lemma independent_empty [indep]: "independent {} F"
  by (simp add: independent_def Equal_except_def equal_except_def flip: fun_eq_iff)

theorem independent_EE [indep]: "insensitive F \<Longrightarrow> independent {x} (\<^bold>\<exists>\<^bold>\<exists>x: F)"
  unfolding EE_is_EE_set using independent_EE_set[OF _ independent_empty, of F "{x}"] by simp

theorem independent_EE_other [indep]:
  "insensitive F \<Longrightarrow> independent Y F \<Longrightarrow> independent Y (\<^bold>\<exists>\<^bold>\<exists>x: F)"
  unfolding EE_is_EE_set by (rule independent_subset[OF independent_EE_set]) auto


subsection \<open>Uniqueness\<close>

text \<open>
  A property \<open>H\<close> that is implied by \<open>F\<close>, insensitive, and independent of \<open>x\<close> is implied by \<open>\<exists>\<exists>x: F\<close>
  (\<open>EE_strongest\<close>).  If \<open>F\<close> is insensitive, \<open>\<exists>\<exists>x: F\<close> has these three properties itself: it is the strongest
  such \<open>H\<close>.

  \<open>EE_unique\<close> says when another definition of the quantifier is equivalent to (49).  Let \<open>F\<close> be insensitive,
  and let \<open>H\<close> be the other meaning of \<open>\<exists>\<exists>x: F\<close>.  The theorem assumes of \<open>H\<close>:
  \<^enum> \<open>F \<longrightarrow> H\<close> is valid (the introduction rule);
  \<^enum> \<open>H\<close> is insensitive;
  \<^enum> \<open>H\<close> is independent of \<open>x\<close>;
  \<^enum> \<open>H \<longrightarrow> G\<close> is valid for every insensitive \<open>G\<close> independent of \<open>x\<close> such that \<open>F \<longrightarrow> G\<close> is valid
    (the elimination rule).

  The two rules alone do not determine the quantifier: \<open>H = F\<close> satisfies the first, the second and the
  fourth hypothesis.
\<close>

theorem EE_strongest:
  assumes "\<turnstile> F \<^bold>\<longrightarrow> H" "insensitive H" "independent {x} H"
  shows "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<longrightarrow> H"
proof -
  have "\<turnstile> TRUEt \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<longrightarrow> H"
    using assms by (intro EE_elim insens indep) (simp_all add: valid_def connective_defs)
  then show ?thesis by (simp add: valid_def connective_defs)
qed

theorem EE_unique:
  assumes F: "insensitive F"
    and H: "\<turnstile> F \<^bold>\<longrightarrow> H" "insensitive H" "independent {x} H"
    and least: "\<And>G. \<turnstile> F \<^bold>\<longrightarrow> G \<Longrightarrow> insensitive G \<Longrightarrow> independent {x} G \<Longrightarrow> \<turnstile> H \<^bold>\<longrightarrow> G"
  shows "H = (\<^bold>\<exists>\<^bold>\<exists>x: F)"
proof
  fix \<sigma>
  have "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<longrightarrow> H" using H by (rule EE_strongest)
  moreover have "\<turnstile> H \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: F)"
    using EE_intro_same insensitive_EE independent_EE[OF F] by (rule least)
  ultimately show "(\<sigma> \<Turnstile> H) = (\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F))" by (auto simp: valid_def Imp_def)
qed

corollary EE_absorb:
  assumes "insensitive F" "independent {x} F"
  shows "(\<^bold>\<exists>\<^bold>\<exists>x: F) = F"
  by (rule EE_unique[symmetric]) (use assms in \<open>simp_all add: valid_def Imp_def\<close>)


subsection \<open>Two quantifiers, conjunction, disjunction\<close>

theorem EE_set_EE_set:
  assumes F: "insensitive F"
  shows "EE_set X (EE_set Y F) = EE_set (X \<union> Y) F"
proof
  fix \<sigma>
  show "(\<sigma> \<Turnstile> EE_set X (EE_set Y F)) = (\<sigma> \<Turnstile> EE_set (X \<union> Y) F)"
  proof
    assume "\<sigma> \<Turnstile> EE_set X (EE_set Y F)"
    then obtain f \<rho> where f: "slowdown f" and \<rho>: "\<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<rho>" "\<rho> \<Turnstile> EE_set Y F"
      by (auto simp: EE_set_iff_slowdown[OF insensitive_EE_set])
    then obtain g \<tau> where g: "slowdown g" and \<tau>: "\<rho> \<circ> g \<simeq>\<^bsub>Y\<^esub> \<tau>" "\<tau> \<Turnstile> F"
      by (auto simp: EE_set_iff_slowdown[OF F])
    have "\<sigma> \<circ> (f \<circ> g) \<simeq>\<^bsub>X \<union> Y\<^esub> \<tau>"
      using \<rho>(1) \<tau>(1) by (simp add: Equal_except_def equal_except_def)
    then show "\<sigma> \<Turnstile> EE_set (X \<union> Y) F"
      using slowdown_comp[OF f g] \<tau>(2) by (auto simp: EE_set_iff_slowdown[OF F])
  next
    assume "\<sigma> \<Turnstile> EE_set (X \<union> Y) F"
    then obtain f \<tau> where f: "slowdown f" and \<tau>: "\<sigma> \<circ> f \<simeq>\<^bsub>X \<union> Y\<^esub> \<tau>" "\<tau> \<Turnstile> F"
      by (auto simp: EE_set_iff_slowdown[OF F])
    define \<rho> where "\<rho> n y = (if y \<in> X then \<tau> n y else \<sigma> (f n) y)" for n y
    have "\<rho> \<simeq>\<^bsub>Y\<^esub> \<tau>" using \<tau>(1) by (simp add: Equal_except_def equal_except_def \<rho>_def)
    then have "\<rho> \<Turnstile> EE_set Y F" using \<tau>(2) unfolding EE_set_def by (meson stut_refl)
    moreover have "\<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<rho>" by (simp add: Equal_except_def equal_except_def \<rho>_def)
    ultimately show "\<sigma> \<Turnstile> EE_set X (EE_set Y F)"
      using f by (auto simp: EE_set_iff_slowdown[OF insensitive_EE_set])
  qed
qed

corollary EE_EE: "insensitive F \<Longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: \<^bold>\<exists>\<^bold>\<exists>y: F) = EE_set {x, y} F"
  by (simp add: EE_is_EE_set EE_set_EE_set insert_commute)

theorem EE_commute: "insensitive F \<Longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: \<^bold>\<exists>\<^bold>\<exists>y: F) = (\<^bold>\<exists>\<^bold>\<exists>y: \<^bold>\<exists>\<^bold>\<exists>x: F)"
  by (simp add: EE_EE insert_commute)

theorem EE_Conj:
  assumes "insensitive C" "independent {x} C"
  shows "(C \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>x: F)) = (\<^bold>\<exists>\<^bold>\<exists>x: C \<^bold>\<and> F)"
proof
  fix \<sigma>
  have "(\<sigma> \<Turnstile> C) = (\<tau> \<Turnstile> C)" if "\<sigma> \<approx> \<rho>" "\<rho> \<simeq>\<^bsub>{x}\<^esub> \<tau>" for \<rho> \<tau>
    using assms that by (metis insensitive_def independent_def)
  then show "(\<sigma> \<Turnstile> (C \<^bold>\<and> (\<^bold>\<exists>\<^bold>\<exists>x: F))) = (\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: C \<^bold>\<and> F))"
    unfolding EE_def Conj_def by blast
qed

theorem EE_Disj: "(\<^bold>\<exists>\<^bold>\<exists>x: F \<^bold>\<or> G) = ((\<^bold>\<exists>\<^bold>\<exists>x: F) \<^bold>\<or> (\<^bold>\<exists>\<^bold>\<exists>x: G))"
  unfolding EE_def Disj_def by blast


subsection \<open>\<open>\<forall>\<forall>\<close> is the dual\<close>

theorem Neg_EE: "(\<^bold>\<not> (\<^bold>\<exists>\<^bold>\<exists>x: F)) = (\<^bold>\<forall>\<^bold>\<forall>x: \<^bold>\<not> F)"
  and Neg_AA: "(\<^bold>\<not> (\<^bold>\<forall>\<^bold>\<forall>x: F)) = (\<^bold>\<exists>\<^bold>\<exists>x: \<^bold>\<not> F)"
  by (simp_all add: AA_def Neg_def)

lemma sat_AA:
  "(\<sigma> \<Turnstile> (\<^bold>\<forall>\<^bold>\<forall>x: F)) \<longleftrightarrow> (\<forall>\<rho> \<tau>. \<sigma> \<approx> \<rho> \<longrightarrow> \<rho> \<simeq>\<^bsub>{x}\<^esub> \<tau> \<longrightarrow> \<tau> \<Turnstile> F)"
  unfolding AA_def EE_def Neg_def by blast

theorem insensitive_AA [insens]: "insensitive (\<^bold>\<forall>\<^bold>\<forall>x: F)"
  and independent_AA [indep]: "insensitive F \<Longrightarrow> independent {x} (\<^bold>\<forall>\<^bold>\<forall>x: F)"
  and independent_AA_other [indep]:
    "insensitive F \<Longrightarrow> independent Y F \<Longrightarrow> independent Y (\<^bold>\<forall>\<^bold>\<forall>x: F)"
  unfolding AA_def by (intro insens indep; assumption)+

theorem AA_elim_same: "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>x: F) \<^bold>\<longrightarrow> F"
  unfolding valid_def Imp_def sat_AA by (meson Equal_except_refl stut_refl)

theorem AA_intro:
  assumes "\<turnstile> C \<^bold>\<longrightarrow> F" "insensitive C" "independent {x} C"
  shows "\<turnstile> C \<^bold>\<longrightarrow> (\<^bold>\<forall>\<^bold>\<forall>x: F)"
proof -
  have "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: \<^bold>\<not> F) \<^bold>\<longrightarrow> \<^bold>\<not> C"
    using assms by (intro EE_strongest insens indep) (auto simp: valid_def connective_defs)
  then show ?thesis unfolding AA_def valid_def connective_defs by blast
qed

corollary AA_valid: "(\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>x: F)) \<longleftrightarrow> (\<turnstile> F)"
  unfolding valid_def sat_AA by (meson Equal_except_refl stut_refl)

theorem AA_mono: "\<turnstile> F \<^bold>\<longrightarrow> G \<Longrightarrow> \<turnstile> (\<^bold>\<forall>\<^bold>\<forall>x: F) \<^bold>\<longrightarrow> (\<^bold>\<forall>\<^bold>\<forall>x: G)"
  unfolding valid_def Imp_def sat_AA by blast


subsection \<open>The corrected definition of \<^emph>\<open>Specifying Systems\<close>\<close>

text \<open>
  The erratum of 2016 to page 316 of \<^emph>\<open>Specifying Systems\<close> (reported by D. Doligez) defines
  \<open>\<exists>\<exists>\<close> in one step: replace the values of \<open>x\<close> by a constant \<open>c\<close> in both behaviors, then compare up to
  stuttering.  For an insensitive \<open>F\<close> it agrees with (49).  The definition that is printed in the
  book is refuted in the theory \<open>Counterexamples\<close>.
\<close>

definition erase :: "'x \<Rightarrow> 'v \<Rightarrow> ('x, 'v) behavior \<Rightarrow> ('x, 'v) behavior"
  where "erase x c \<sigma> = (\<lambda>n. (\<sigma> n)(x := c))"

theorem EE_iff_erase:
  fixes F :: "('x, 'v) formula"
  assumes F: "insensitive F"
  shows "(\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F)) \<longleftrightarrow> (\<exists>\<tau>. \<natural>(erase x c \<sigma>) = \<natural>(erase x c \<tau>) \<and> \<tau> \<Turnstile> F)"
proof -
  have erase_iff: "\<sigma> \<circ> f \<simeq>\<^bsub>{x}\<^esub> \<tau> \<circ> g \<longleftrightarrow> erase x c \<sigma> \<circ> f = erase x c \<tau> \<circ> g"
    for f g and \<tau> :: "('x, 'v) behavior"
    by (auto simp: Equal_except_def equal_except_def erase_def fun_eq_iff)
  show ?thesis
  proof
    assume "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F)"
    then obtain f \<tau> where f: "slowdown f" and \<tau>: "\<sigma> \<circ> f \<simeq>\<^bsub>{x}\<^esub> \<tau>" "\<tau> \<Turnstile> F"
      by (auto simp: EE_is_EE_set EE_set_iff_slowdown[OF F])
    then have "erase x c \<sigma> \<circ> f = erase x c \<tau>" using erase_iff[of f \<tau> "\<lambda>n. n"] by (simp add: comp_def)
    then show "\<exists>\<tau>. \<natural>(erase x c \<sigma>) = \<natural>(erase x c \<tau>) \<and> \<tau> \<Turnstile> F"
      using collapse_of_slowdown[OF f] \<tau>(2) by metis
  next
    assume "\<exists>\<tau>. \<natural>(erase x c \<sigma>) = \<natural>(erase x c \<tau>) \<and> \<tau> \<Turnstile> F"
    then obtain \<tau> where "erase x c \<sigma> \<approx> erase x c \<tau>" and \<tau>: "\<tau> \<Turnstile> F" by (auto simp: stut_eq_def)
    then obtain f g where fg: "slowdown f" "slowdown g" "\<sigma> \<circ> f \<simeq>\<^bsub>{x}\<^esub> \<tau> \<circ> g"
      using stut_eq_iff_slowdown erase_iff by metis
    moreover have "\<tau> \<circ> g \<Turnstile> F" using insensitiveD[OF F fg(2)] \<tau> by blast
    ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F)" by (auto simp: EE_is_EE_set EE_set_iff_slowdown[OF F])
  qed
qed

end
