(*  Title:   Substitution.thy
    Content: introduction of \EE with a state function as witness; what substitution means;
             why it does not commute with ENABLED
*)

section \<open>Introduction with a state function\<close>

theory Substitution
  imports Temporal_Quantifiers
begin

subsection \<open>The meaning of \<open>F[e/x]\<close>\<close>

text \<open>
  Let \<open>e\<close> be a state function.  \<open>assign x e \<sigma>\<close> gives to \<open>x\<close>, in every state of \<open>\<sigma>\<close>, the value of \<open>e\<close>
  in that state.  The substitution of \<open>e\<close> for \<open>x\<close> is defined by its meaning: \<open>F[e/x]\<close> holds of \<open>\<sigma>\<close>
  if and only if \<open>F\<close> holds of \<open>assign x e \<sigma>\<close>; the same for state functions and actions.
  The lemmas \<open>subst\<close> below show that this is what replacing \<open>x\<close> by \<open>e\<close> in the text computes, for all
  operators except \<open>ENABLED\<close> and \<open>\<cdot>\<close>.
\<close>

definition assign :: "'x \<Rightarrow> ('x, 'v, 'v) statefun \<Rightarrow> ('x, 'v) behavior \<Rightarrow> ('x, 'v) behavior"
  where "assign x e \<sigma> = (\<lambda>n. (\<sigma> n)(x := e (\<sigma> n)))"

definition subst :: "'x \<Rightarrow> ('x, 'v, 'v) statefun \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula"
  where "subst x e F = (\<lambda>\<sigma>. assign x e \<sigma> \<Turnstile> F)"
definition subst_sf :: "'x \<Rightarrow> ('x, 'v, 'v) statefun \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> ('x, 'v, 'a) statefun"
  where "subst_sf x e f = (\<lambda>s. f (s(x := e s)))"
definition subst_act :: "'x \<Rightarrow> ('x, 'v, 'v) statefun \<Rightarrow> ('x, 'v) action \<Rightarrow> ('x, 'v) action"
  where "subst_act x e A = (\<lambda>s t. A (s(x := e s)) (t(x := e t)))"

text \<open>
  Introduction of \<open>\<exists>\<exists>\<close>.  There is no condition on \<open>F\<close>: neither insensitivity nor freshness.
  \<open>e\<close> may even contain \<open>x\<close>.  All the difficulty is in computing \<open>F[e/x]\<close>.
\<close>

theorem EE_intro: "\<turnstile> subst x e F \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>x: F)"
  unfolding valid_def Imp_def
proof (intro allI impI)
  fix \<sigma>
  assume "\<sigma> \<Turnstile> subst x e F"
  then have "assign x e \<sigma> \<Turnstile> F" by (simp add: subst_def)
  moreover have "\<sigma> \<simeq>\<^bsub>{x}\<^esub> assign x e \<sigma>" by (simp add: assign_def Equal_except_def equal_except_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F)" unfolding EE_def using stut_refl by blast
qed

corollary EE_intro_valid: "\<turnstile> subst x e F \<Longrightarrow> \<turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F)"
proof (rule validI)
  fix \<sigma>
  assume "\<turnstile> subst x e F"
  then have "\<sigma> \<Turnstile> subst x e F" by (rule validD)
  then show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: F)" by (rule valid_ImpD[OF EE_intro])
qed

corollary AA_elim: "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>x: F) \<^bold>\<longrightarrow> subst x e F"
  using EE_intro[of x e "\<^bold>\<not> F"] by (simp add: valid_def Imp_def AA_def Neg_def subst_def) blast

text \<open>The schema NAME: a state function that does not contain \<open>x\<close> can be given the name \<open>x\<close>.\<close>

corollary EE_name:
  assumes "independent_sf {x} e"
  shows "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>x: \<box>(Init (\<lambda>s. s x = e s)))"
proof -
  have "e (s(x := c)) = e s" for s c
    by (rule independent_sfD[OF assms]) (simp add: equal_except_def)
  then have "\<sigma> \<Turnstile> subst x e (\<box>(Init (\<lambda>s. s x = e s)))" for \<sigma>
    by (simp add: subst_def sat_Always_Init assign_def)
  then show ?thesis by (intro validI valid_ImpD[OF EE_intro])
qed


subsection \<open>Substitution in the text\<close>

lemma subst_connectives [simp]:
  "subst x e TRUEt = TRUEt"
  "subst x e FALSEt = FALSEt"
  "subst x e (\<^bold>\<not> F) = (\<^bold>\<not> subst x e F)"
  "subst x e (F \<^bold>\<and> G) = (subst x e F \<^bold>\<and> subst x e G)"
  "subst x e (F \<^bold>\<or> G) = (subst x e F \<^bold>\<or> subst x e G)"
  "subst x e (F \<^bold>\<longrightarrow> G) = (subst x e F \<^bold>\<longrightarrow> subst x e G)"
  "subst x e (F \<^bold>\<longleftrightarrow> G) = (subst x e F \<^bold>\<longleftrightarrow> subst x e G)"
  "subst x e (\<^bold>\<forall>c. H c) = (\<^bold>\<forall>c. subst x e (H c))"
  "subst x e (\<^bold>\<exists>c. H c) = (\<^bold>\<exists>c. subst x e (H c))"
  by (simp_all add: subst_def connective_defs)

lemma subst_modalities [simp]:
  "subst x e (\<box>F) = \<box>(subst x e F)"
  "subst x e (\<diamond>F) = \<diamond>(subst x e F)"
  "subst x e (Init P) = Init (subst_sf x e P)"
  "subst x e (Step A) = Step (subst_act x e A)"
  by (simp_all add: subst_def assign_def Always_def Eventually_def Init_def Step_def suffix_def
      subst_sf_def subst_act_def)

lemma subst_square [simp]:
  "subst_act x e (square A v) = square (subst_act x e A) (subst_sf x e v)"
  "subst_act x e (angle A v) = angle (subst_act x e A) (subst_sf x e v)"
  by (simp_all add: subst_act_def subst_sf_def square_def angle_def)

text \<open>
  Under another temporal quantifier, the bound variable \<open>y\<close> must not occur in \<open>e\<close> (no capture).
\<close>

lemma subst_EE:
  fixes F :: "('x, 'v) formula"
  assumes yx: "y \<noteq> x" and e: "independent_sf {y} e" and F: "insensitive F"
  shows "subst x e (\<^bold>\<exists>\<^bold>\<exists>y: F) = (\<^bold>\<exists>\<^bold>\<exists>y: subst x e F)"
proof
  fix \<sigma> :: "('x, 'v) behavior"
  have F': "insensitive (subst x e F)"
  proof -
    have "assign x e (\<rho> \<circ> f) = assign x e \<rho> \<circ> f" for \<rho> :: "('x, 'v) behavior" and f
      by (simp add: assign_def fun_eq_iff)
    then show ?thesis using F by (simp add: insensitive_iff_slowdown subst_def)
  qed
  have same_e: "e s = e t" if "s =\<^bsub>{y}\<^esub> t" for s t using e that by (rule independent_sfD)
  show "(\<sigma> \<Turnstile> subst x e (\<^bold>\<exists>\<^bold>\<exists>y: F)) = (\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>y: subst x e F))"
  proof
    assume "\<sigma> \<Turnstile> subst x e (\<^bold>\<exists>\<^bold>\<exists>y: F)"
    then obtain f \<tau> where f: "slowdown f"
      and \<tau>: "assign x e \<sigma> \<circ> f \<simeq>\<^bsub>{y}\<^esub> \<tau>" "\<tau> \<Turnstile> F"
      by (auto simp: subst_def EE_is_EE_set EE_set_iff_slowdown[OF F])
    text \<open>Give back to \<open>x\<close> the values that it has in \<open>\<sigma>\<close>.\<close>
    define \<tau>' where "\<tau>' n = (\<tau> n)(x := \<sigma> (f n) x)" for n
    have off_y: "((\<sigma> (f n))(x := e (\<sigma> (f n)))) z = \<tau> n z" if "z \<noteq> y" for n z
      using \<tau>(1) that by (simp add: Equal_except_def equal_except_def assign_def)
    have \<tau>': "\<sigma> (f n) =\<^bsub>{y}\<^esub> \<tau>' n" for n
      unfolding equal_except_def
    proof (intro allI impI)
      fix z assume "z \<notin> {y}"
      then show "\<sigma> (f n) z = \<tau>' n z" using off_y[of z n] by (cases "z = x") (simp_all add: \<tau>'_def)
    qed
    have "\<tau> n x = e (\<sigma> (f n))" for n using off_y[of x n] yx by simp
    then have "\<tau> n x = e (\<tau>' n)" for n using same_e[OF \<tau>'] by simp
    then have "assign x e \<tau>' = \<tau>" by (auto simp: assign_def \<tau>'_def fun_eq_iff)
    then have "\<tau>' \<Turnstile> subst x e F" using \<tau>(2) by (simp add: subst_def)
    moreover have "\<sigma> \<circ> f \<simeq>\<^bsub>{y}\<^esub> \<tau>'" using \<tau>' by (simp add: Equal_except_def)
    ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>y: subst x e F)"
      using f by (auto simp: EE_is_EE_set EE_set_iff_slowdown[OF F'])
  next
    assume "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>y: subst x e F)"
    then obtain f \<tau> where f: "slowdown f" and \<tau>: "\<sigma> \<circ> f \<simeq>\<^bsub>{y}\<^esub> \<tau>" "assign x e \<tau> \<Turnstile> F"
      unfolding EE_is_EE_set EE_set_iff_slowdown[OF F'] unfolding subst_def by blast
    have "e (\<sigma> (f n)) = e (\<tau> n)" for n
      using \<tau>(1) by (intro same_e) (simp add: Equal_except_def)
    then have "assign x e \<sigma> \<circ> f \<simeq>\<^bsub>{y}\<^esub> assign x e \<tau>"
      using \<tau>(1) by (simp add: Equal_except_def equal_except_def assign_def)
    then show "\<sigma> \<Turnstile> subst x e (\<^bold>\<exists>\<^bold>\<exists>y: F)"
      using f \<tau>(2) by (auto simp: subst_def EE_is_EE_set EE_set_iff_slowdown[OF F])
  qed
qed


subsection \<open>\<open>ENABLED\<close>\<close>

text \<open>
  \<open>(ENABLED A)[e/x]\<close> asks for a next state \<open>t\<close> in which \<open>x\<close> has any value;
  \<open>ENABLED (A[e/x])\<close> asks in addition that \<open>x\<close> has the value of \<open>e\<close> in \<open>t\<close>.
  Only one implication holds in general.
\<close>

lemma subst_ENABLED_imp:
  "ENABLED (subst_act x e A) s \<Longrightarrow> subst_sf x e (ENABLED A) s"
  unfolding ENABLED_def subst_act_def subst_sf_def by blast

text \<open>The composition \<open>A \<cdot> B\<close> hides an intermediate state in the same way.\<close>

lemma subst_Compose_imp:
  "Compose (subst_act x e A) (subst_act x e B) s t \<Longrightarrow> subst_act x e (Compose A B) s t"
  unfolding Compose_def subst_act_def by blast

text \<open>
  Two cases where they are equal for \<open>ENABLED\<close>.  First, \<open>x'\<close> does not occur in \<open>A\<close>, that is, \<open>A\<close> does not depend on
  the value of \<open>x\<close> in the next state.  In particular \<open>x\<close> does not occur in \<open>A\<close>.
\<close>

lemma subst_ENABLED_unprimed:
  assumes unprimed: "\<And>s t t'. t =\<^bsub>{x}\<^esub> t' \<Longrightarrow> A s t = A s t'"
  shows "subst_sf x e (ENABLED A) = ENABLED (subst_act x e A)"
proof -
  have "A s (t(x := e t)) = A s t" for s t by (rule unprimed) (simp add: equal_except_def)
  then show ?thesis by (simp add: ENABLED_def subst_act_def subst_sf_def)
qed

text \<open>
  Second, \<open>e\<close> is a variable \<open>y\<close>, \<^emph>\<open>and \<open>y'\<close> does not occur in \<open>A\<close>\<close>.  The second condition cannot be
  dropped: see \<open>ENABLED_intro_unsound\<close> in the theory \<open>Counterexamples\<close>.
\<close>

lemma subst_ENABLED_fresh:
  assumes fresh: "\<And>s t t'. t =\<^bsub>{y}\<^esub> t' \<Longrightarrow> A s t = A s t'"
  shows "subst_sf x (\<lambda>s. s y) (ENABLED A) = ENABLED (subst_act x (\<lambda>s. s y) A)"
proof
  fix s
  show "subst_sf x (\<lambda>s. s y) (ENABLED A) s = ENABLED (subst_act x (\<lambda>s. s y) A) s"
  proof
    assume "subst_sf x (\<lambda>s. s y) (ENABLED A) s"
    then obtain t where t: "A (s(x := s y)) t" by (auto simp: subst_sf_def ENABLED_def)
    define u where "u = t(y := t x)"
    have "u(x := u y) = u" by (auto simp: u_def)
    moreover have "A (s(x := s y)) u = A (s(x := s y)) t"
      by (rule fresh) (simp add: u_def equal_except_def)
    ultimately have "A (s(x := s y)) (u(x := u y))" using t by simp
    then show "ENABLED (subst_act x (\<lambda>s. s y) A) s" by (auto simp: ENABLED_def subst_act_def)
  qed (rule subst_ENABLED_imp)
qed

text \<open>The consequences for fairness.\<close>

lemma subst_fairness_unprimed:
  assumes "independent_act {x} A" "independent_sf {x} v"
  shows "subst x e (WF v A) = WF (subst_sf x e v) (subst_act x e A)"
    and "subst x e (SF v A) = SF (subst_sf x e v) (subst_act x e A)"
proof -
  have "subst_sf x e (ENABLED (angle A v)) = ENABLED (subst_act x e (angle A v))"
    using assms unfolding independent_act_def independent_sf_def
    by (intro subst_ENABLED_unprimed) (metis angle_def equal_except_refl)
  then have "subst_sf x e (\<lambda>s. \<not> ENABLED (angle A v) s) =
      (\<lambda>s. \<not> ENABLED (angle (subst_act x e A) (subst_sf x e v)) s)"
    by (simp add: subst_sf_def fun_eq_iff)
  then show "subst x e (WF v A) = WF (subst_sf x e v) (subst_act x e A)"
    and "subst x e (SF v A) = SF (subst_sf x e v) (subst_act x e A)"
    by (simp_all add: WF_def SF_def)
qed

lemma subst_fairness_fresh:
  assumes "independent_act {y} A" "independent_sf {y} v"
  shows "subst x (\<lambda>s. s y) (WF v A) = WF (subst_sf x (\<lambda>s. s y) v) (subst_act x (\<lambda>s. s y) A)"
    and "subst x (\<lambda>s. s y) (SF v A) = SF (subst_sf x (\<lambda>s. s y) v) (subst_act x (\<lambda>s. s y) A)"
proof -
  have "subst_sf x (\<lambda>s. s y) (ENABLED (angle A v)) = ENABLED (subst_act x (\<lambda>s. s y) (angle A v))"
    using assms unfolding independent_act_def independent_sf_def
    by (intro subst_ENABLED_fresh) (metis angle_def equal_except_refl)
  then have "subst_sf x (\<lambda>s. s y) (\<lambda>s. \<not> ENABLED (angle A v) s) =
      (\<lambda>s. \<not> ENABLED (angle (subst_act x (\<lambda>s. s y) A) (subst_sf x (\<lambda>s. s y) v)) s)"
    by (simp add: subst_sf_def fun_eq_iff)
  then show "subst x (\<lambda>s. s y) (WF v A) = WF (subst_sf x (\<lambda>s. s y) v) (subst_act x (\<lambda>s. s y) A)"
    and "subst x (\<lambda>s. s y) (SF v A) = SF (subst_sf x (\<lambda>s. s y) v) (subst_act x (\<lambda>s. s y) A)"
    by (simp_all add: WF_def SF_def)
qed

end
