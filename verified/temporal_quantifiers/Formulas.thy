(*  Title:   Formulas.thy
    Content: the formulas of TLA as predicates on behaviors; insensitivity to stuttering;
             independence of variables
*)

section \<open>The formulas of TLA\<close>

theory Formulas
  imports Behaviors
begin

subsection \<open>Definitions\<close>

text \<open>
  There is no syntax here.  A state function, an action or a formula is its meaning:
  a function of a state, a relation between two states, a predicate on behaviors.
  A state function may have any type \<open>'a\<close>; a pair \<open>(e s, f s)\<close> stands for the tuple \<open>\<langle>e, f\<rangle>\<close>.
\<close>

type_synonym ('x, 'v, 'a) statefun = "('x, 'v) state \<Rightarrow> 'a"
type_synonym ('x, 'v) action = "('x, 'v) state \<Rightarrow> ('x, 'v) state \<Rightarrow> bool"
type_synonym ('x, 'v) formula = "('x, 'v) behavior \<Rightarrow> bool"

text \<open>\<open>\<sigma> \<Turnstile> F\<close> says that \<open>\<sigma>\<close> satisfies \<open>F\<close>, and \<open>\<turnstile> F\<close> that every behavior satisfies \<open>F\<close>.\<close>

abbreviation (input) satisfies :: "('x, 'v) behavior \<Rightarrow> ('x, 'v) formula \<Rightarrow> bool" (infix \<open>\<Turnstile>\<close> 50)
  where "\<sigma> \<Turnstile> F \<equiv> F \<sigma>"

definition valid :: "('x, 'v) formula \<Rightarrow> bool" (\<open>(\<turnstile> _)\<close> [25] 25)
  where "(\<turnstile> F) \<longleftrightarrow> (\<forall>\<sigma>. \<sigma> \<Turnstile> F)"

text \<open>The propositional connectives and the rigid quantifiers.\<close>

definition TRUEt :: "('x, 'v) formula" where "TRUEt = (\<lambda>\<sigma>. True)"
definition FALSEt :: "('x, 'v) formula" where "FALSEt = (\<lambda>\<sigma>. False)"
definition Neg :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (\<open>\<^bold>\<not> _\<close> [40] 40)
  where "(\<^bold>\<not> F) = (\<lambda>\<sigma>. \<not> F \<sigma>)"
definition Conj :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (infixr \<open>\<^bold>\<and>\<close> 35)
  where "(F \<^bold>\<and> G) = (\<lambda>\<sigma>. F \<sigma> \<and> G \<sigma>)"
definition Disj :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (infixr \<open>\<^bold>\<or>\<close> 30)
  where "(F \<^bold>\<or> G) = (\<lambda>\<sigma>. F \<sigma> \<or> G \<sigma>)"
definition Imp :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (infixr \<open>\<^bold>\<longrightarrow>\<close> 27)
  where "(F \<^bold>\<longrightarrow> G) = (\<lambda>\<sigma>. F \<sigma> \<longrightarrow> G \<sigma>)"
definition Equiv :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (infixr \<open>\<^bold>\<longleftrightarrow>\<close> 26)
  where "(F \<^bold>\<longleftrightarrow> G) = (\<lambda>\<sigma>. F \<sigma> \<longleftrightarrow> G \<sigma>)"
definition Rigid_All :: "('c \<Rightarrow> ('x, 'v) formula) \<Rightarrow> ('x, 'v) formula" (binder \<open>\<^bold>\<forall>\<close> 10)
  where "(\<^bold>\<forall>c. F c) = (\<lambda>\<sigma>. \<forall>c. F c \<sigma>)"
definition Rigid_Ex :: "('c \<Rightarrow> ('x, 'v) formula) \<Rightarrow> ('x, 'v) formula" (binder \<open>\<^bold>\<exists>\<close> 10)
  where "(\<^bold>\<exists>c. F c) = (\<lambda>\<sigma>. \<exists>c. F c \<sigma>)"

text \<open>
  \<open>Init P\<close> is the state predicate \<open>P\<close> used as a formula: it speaks about the first state.
  \<open>Step A\<close> is the action \<open>A\<close> used as a formula: it speaks about the first step.
  TLA+ has no notation for the two embeddings, and forbids the second one except in
  \<open>\<box>[A]\<^sub>v\<close> and \<open>\<diamond>\<langle>A\<rangle>\<^sub>v\<close>.  tlapm accepts it, and the semantics gives it this meaning.
\<close>

definition Init :: "('x, 'v, bool) statefun \<Rightarrow> ('x, 'v) formula"
  where "Init P = (\<lambda>\<sigma>. P (\<sigma> 0))"
definition Step :: "('x, 'v) action \<Rightarrow> ('x, 'v) formula"
  where "Step A = (\<lambda>\<sigma>. A (\<sigma> 0) (\<sigma> 1))"

definition Always :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (\<open>\<box>_\<close> [60] 60)
  where "(\<box>F) = (\<lambda>\<sigma>. \<forall>n. F (\<sigma>\<^bsup>+n\<^esup>))"
definition Eventually :: "('x, 'v) formula \<Rightarrow> ('x, 'v) formula" (\<open>\<diamond>_\<close> [60] 60)
  where "(\<diamond>F) = (\<lambda>\<sigma>. \<exists>n. F (\<sigma>\<^bsup>+n\<^esup>))"

text \<open>\<open>[A]\<^sub>v\<close> is \<open>A \<or> v' = v\<close> and \<open>\<langle>A\<rangle>\<^sub>v\<close> is \<open>A \<and> v' \<noteq> v\<close>.\<close>

definition square :: "('x, 'v) action \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> ('x, 'v) action"
  where "square A v = (\<lambda>s t. A s t \<or> v t = v s)"
definition angle :: "('x, 'v) action \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> ('x, 'v) action"
  where "angle A v = (\<lambda>s t. A s t \<and> v t \<noteq> v s)"

abbreviation Box_Act (\<open>\<box>[_]'__\<close> [0, 1000] 60)
  where "\<box>[A]_v \<equiv> \<box>(Step (square A v))"
abbreviation Dia_Act (\<open>\<diamond>\<langle>_\<rangle>'__\<close> [0, 1000] 60)
  where "\<diamond>\<langle>A\<rangle>_v \<equiv> \<diamond>(Step (angle A v))"

text \<open>\<open>ENABLED A\<close> quantifies over the whole next state, hence over all primed variables.\<close>

definition ENABLED :: "('x, 'v) action \<Rightarrow> ('x, 'v, bool) statefun"
  where "ENABLED A = (\<lambda>s. \<exists>t. A s t)"
definition Compose :: "('x, 'v) action \<Rightarrow> ('x, 'v) action \<Rightarrow> ('x, 'v) action"
  where "Compose A B = (\<lambda>s t. \<exists>u. A s u \<and> B u t)" \<comment> \<open>\<open>A \<cdot> B\<close> in TLA+\<close>

definition WF :: "('x, 'v, 'a) statefun \<Rightarrow> ('x, 'v) action \<Rightarrow> ('x, 'v) formula"
  where "WF v A = (\<box>\<diamond>\<langle>A\<rangle>_v \<^bold>\<or> \<box>\<diamond>(Init (\<lambda>s. \<not> ENABLED (angle A v) s)))"
definition SF :: "('x, 'v, 'a) statefun \<Rightarrow> ('x, 'v) action \<Rightarrow> ('x, 'v) formula"
  where "SF v A = (\<box>\<diamond>\<langle>A\<rangle>_v \<^bold>\<or> \<diamond>\<box>(Init (\<lambda>s. \<not> ENABLED (angle A v) s)))"

lemmas connective_defs =
  TRUEt_def FALSEt_def Neg_def Conj_def Disj_def Imp_def Equiv_def Rigid_All_def Rigid_Ex_def

lemma validI: "(\<And>\<sigma>. \<sigma> \<Turnstile> F) \<Longrightarrow> \<turnstile> F"
  and validD: "\<turnstile> F \<Longrightarrow> \<sigma> \<Turnstile> F"
  and valid_ImpI: "(\<And>\<sigma>. \<sigma> \<Turnstile> F \<Longrightarrow> \<sigma> \<Turnstile> G) \<Longrightarrow> \<turnstile> F \<^bold>\<longrightarrow> G"
  and valid_ImpD: "\<turnstile> F \<^bold>\<longrightarrow> G \<Longrightarrow> \<sigma> \<Turnstile> F \<Longrightarrow> \<sigma> \<Turnstile> G"
  by (simp_all add: valid_def Imp_def)

text \<open>The meaning of the combinations, state by state.\<close>

lemma suffix_state: "(\<sigma>\<^bsup>+m\<^esup>) n = \<sigma> (m + n)"
  and suffix_suffix: "(\<sigma>\<^bsup>+m\<^esup>)\<^bsup>+n\<^esup> = \<sigma>\<^bsup>+(m + n)\<^esup>"
  by (simp_all add: suffix_def add.assoc)

lemma sat_Always: "(\<sigma> \<Turnstile> \<box>F) \<longleftrightarrow> (\<forall>n. \<sigma>\<^bsup>+n\<^esup> \<Turnstile> F)"
  and sat_Eventually: "(\<sigma> \<Turnstile> \<diamond>F) \<longleftrightarrow> (\<exists>n. \<sigma>\<^bsup>+n\<^esup> \<Turnstile> F)"
  by (simp_all add: Always_def Eventually_def)

lemma sat_suffix_Init: "(\<sigma>\<^bsup>+n\<^esup> \<Turnstile> Init P) \<longleftrightarrow> P (\<sigma> n)"
  and sat_suffix_Step: "(\<sigma>\<^bsup>+n\<^esup> \<Turnstile> Step A) \<longleftrightarrow> A (\<sigma> n) (\<sigma> (Suc n))"
  by (simp_all add: Init_def Step_def suffix_def)

lemma sat_Always_Init: "(\<sigma> \<Turnstile> \<box>(Init P)) \<longleftrightarrow> (\<forall>n. P (\<sigma> n))"
  and sat_Always_Step: "(\<sigma> \<Turnstile> \<box>(Step A)) \<longleftrightarrow> (\<forall>n. A (\<sigma> n) (\<sigma> (Suc n)))"
  by (simp_all add: sat_Always sat_suffix_Init sat_suffix_Step)

lemma sat_Always_Eventually: "(\<sigma> \<Turnstile> \<box>\<diamond>F) \<longleftrightarrow> (\<forall>m. \<exists>n\<ge>m. \<sigma>\<^bsup>+n\<^esup> \<Turnstile> F)"
proof -
  have "(\<exists>n. F (\<sigma>\<^bsup>+(m + n)\<^esup>)) \<longleftrightarrow> (\<exists>n\<ge>m. F (\<sigma>\<^bsup>+n\<^esup>))" for m by (metis le_add1 le_iff_add)
  then show ?thesis by (simp only: sat_Always sat_Eventually suffix_suffix)
qed

lemma Eventually_iff: "(\<diamond>F) = (\<^bold>\<not> \<box>(\<^bold>\<not> F))"
  by (simp add: Always_def Eventually_def Neg_def)

lemma Dia_Act_iff: "\<diamond>\<langle>A\<rangle>_v = (\<^bold>\<not> \<box>[\<lambda>s t. \<not> A s t]_v)"
  by (auto simp: fun_eq_iff Always_def Eventually_def Neg_def Step_def square_def angle_def)


subsection \<open>Insensitivity to stuttering\<close>

text \<open>A formula is insensitive to stuttering if it has the same value for equivalent behaviors.\<close>

definition insensitive :: "('x, 'v) formula \<Rightarrow> bool"
  where "insensitive F \<longleftrightarrow> (\<forall>\<sigma> \<tau>. \<sigma> \<approx> \<tau> \<longrightarrow> (\<sigma> \<Turnstile> F) = (\<tau> \<Turnstile> F))"

theorem insensitive_iff_slowdown:
  fixes F :: "('x, 'v) formula"
  shows "insensitive F \<longleftrightarrow> (\<forall>\<sigma> f. slowdown f \<longrightarrow> (\<sigma> \<circ> f \<Turnstile> F) = (\<sigma> \<Turnstile> F))"
proof
  assume "insensitive F"
  then show "\<forall>\<sigma> f. slowdown f \<longrightarrow> (\<sigma> \<circ> f \<Turnstile> F) = (\<sigma> \<Turnstile> F)"
    using stut_slowdown by (metis insensitive_def)
next
  assume F: "\<forall>\<sigma> f. slowdown f \<longrightarrow> (\<sigma> \<circ> f \<Turnstile> F) = (\<sigma> \<Turnstile> F)"
  show "insensitive F"
    unfolding insensitive_def
  proof (intro allI impI)
    fix \<sigma> \<tau> :: "('x, 'v) behavior"
    assume "\<sigma> \<approx> \<tau>"
    then obtain f g where fg: "slowdown f" "slowdown g" "\<sigma> \<circ> f = \<tau> \<circ> g"
      using stut_eq_iff_slowdown by blast
    have "(\<sigma> \<Turnstile> F) = (\<sigma> \<circ> f \<Turnstile> F)" using F fg(1) by blast
    also have "\<dots> = (\<tau> \<circ> g \<Turnstile> F)" by (simp only: fg(3))
    also have "\<dots> = (\<tau> \<Turnstile> F)" using F fg(2) by blast
    finally show "(\<sigma> \<Turnstile> F) = (\<tau> \<Turnstile> F)" .
  qed
qed

lemma insensitiveD: "insensitive F \<Longrightarrow> slowdown f \<Longrightarrow> (\<sigma> \<circ> f \<Turnstile> F) \<longleftrightarrow> (\<sigma> \<Turnstile> F)"
  by (simp add: insensitive_iff_slowdown)

lemma insensitive_stut: "insensitive F \<Longrightarrow> \<sigma> \<approx> \<tau> \<Longrightarrow> \<sigma> \<Turnstile> F \<Longrightarrow> \<tau> \<Turnstile> F"
  by (simp add: insensitive_def)

text \<open>It is inherited from the parts.  The lemmas are collected under the name \<open>insens\<close>.\<close>

named_theorems insens \<open>insensitivity to stuttering\<close>

lemma insensitive_connectives [insens]:
  "insensitive TRUEt"
  "insensitive FALSEt"
  "insensitive F \<Longrightarrow> insensitive (\<^bold>\<not> F)"
  "insensitive F \<Longrightarrow> insensitive G \<Longrightarrow> insensitive (F \<^bold>\<and> G)"
  "insensitive F \<Longrightarrow> insensitive G \<Longrightarrow> insensitive (F \<^bold>\<or> G)"
  "insensitive F \<Longrightarrow> insensitive G \<Longrightarrow> insensitive (F \<^bold>\<longrightarrow> G)"
  "insensitive F \<Longrightarrow> insensitive G \<Longrightarrow> insensitive (F \<^bold>\<longleftrightarrow> G)"
  by (simp_all add: insensitive_def connective_defs)

lemma insensitive_quantifiers [insens]:
  "(\<And>c. insensitive (F c)) \<Longrightarrow> insensitive (\<^bold>\<forall>c. F c)"
  "(\<And>c. insensitive (F c)) \<Longrightarrow> insensitive (\<^bold>\<exists>c. F c)"
  by (simp_all add: insensitive_def connective_defs)

lemma insensitive_Init [insens]: "insensitive (Init P)"
  by (simp add: insensitive_def Init_def stut_first)

lemma insensitive_Always [insens]:
  assumes F: "insensitive F"
  shows "insensitive (\<box>F)"
  unfolding insensitive_iff_slowdown
proof (intro allI impI)
  fix \<sigma> :: "('a, 'b) behavior" and f
  assume f: "slowdown f"
  have "(\<sigma> \<circ> f \<Turnstile> \<box>F) \<longleftrightarrow> (\<forall>n. \<sigma>\<^bsup>+f n\<^esup> \<Turnstile> F)"
    by (simp add: sat_Always slowdown_suffix(2)[OF f] insensitiveD[OF F slowdown_suffix(1)[OF f]])
  also have "\<dots> \<longleftrightarrow> (\<forall>m. \<sigma>\<^bsup>+m\<^esup> \<Turnstile> F)" using slowdown_reaches[OF f] by metis
  finally show "(\<sigma> \<circ> f \<Turnstile> \<box>F) = (\<sigma> \<Turnstile> \<box>F)" by (simp add: sat_Always)
qed

lemma insensitive_Eventually [insens]: "insensitive F \<Longrightarrow> insensitive (\<diamond>F)"
  by (simp add: Eventually_iff insens)

text \<open>
  \<open>\<box>A\<close> is insensitive as soon as the action \<open>A\<close> allows every stuttering step.  This is the
  reason for the form \<open>\<box>[A]\<^sub>v\<close>: a stuttering step leaves every state function \<open>v\<close> unchanged.
\<close>

lemma insensitive_Always_Step:
  assumes stutter: "\<And>s. A s s"
  shows "insensitive (\<box>(Step A))"
  unfolding insensitive_iff_slowdown sat_Always_Step
proof (intro allI impI iffI)
  fix \<sigma> :: "('a, 'b) behavior" and f m
  assume f: "slowdown f" and A: "\<forall>n. A ((\<sigma> \<circ> f) n) ((\<sigma> \<circ> f) (Suc n))"
  obtain n where "f n = m" "f (Suc n) = Suc m" using slowdown_crosses[OF f] by metis
  then show "A (\<sigma> m) (\<sigma> (Suc m))" using A[rule_format, of n] by simp
next
  fix \<sigma> :: "('a, 'b) behavior" and f n
  assume f: "slowdown f" and A: "\<forall>m. A (\<sigma> m) (\<sigma> (Suc m))"
  show "A ((\<sigma> \<circ> f) n) ((\<sigma> \<circ> f) (Suc n))"
    using slowdown_step[OF f, of n] A stutter by auto
qed

theorem insensitive_Box_Act [insens]: "insensitive (\<box>[A]_v)"
  by (rule insensitive_Always_Step) (simp add: square_def)

theorem insensitive_Dia_Act [insens]: "insensitive (\<diamond>\<langle>A\<rangle>_v)"
  unfolding Dia_Act_iff by (intro insens)

theorem insensitive_WF [insens]: "insensitive (WF v A)"
  and insensitive_SF [insens]: "insensitive (SF v A)"
  unfolding WF_def SF_def by (intro insens)+


subsection \<open>Independence of variables\<close>

text \<open>
  \<open>s =\<^bsub>X\<^esub> t\<close>: the states \<open>s\<close> and \<open>t\<close> are equal except for the values of the variables in the set
  \<open>X\<close>.  \<open>\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau>\<close>: the same for behaviors, state by state.  For one variable \<open>x\<close> we write \<open>{x}\<close>.
\<close>

definition equal_except :: "('x, 'v) state \<Rightarrow> 'x set \<Rightarrow> ('x, 'v) state \<Rightarrow> bool"
    (\<open>(_ =\<^bsub>_\<^esub> _)\<close> [51, 0, 51] 50)
  where "s =\<^bsub>X\<^esub> t \<longleftrightarrow> (\<forall>y. y \<notin> X \<longrightarrow> s y = t y)"

definition Equal_except :: "('x, 'v) behavior \<Rightarrow> 'x set \<Rightarrow> ('x, 'v) behavior \<Rightarrow> bool"
    (\<open>(_ \<simeq>\<^bsub>_\<^esub> _)\<close> [51, 0, 51] 50)
  where "\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<longleftrightarrow> (\<forall>n. \<sigma> n =\<^bsub>X\<^esub> \<tau> n)"

lemma equal_except_refl [simp]: "s =\<^bsub>X\<^esub> s"
  and equal_except_sym: "s =\<^bsub>X\<^esub> t \<Longrightarrow> t =\<^bsub>X\<^esub> s"
  and equal_except_trans: "s =\<^bsub>X\<^esub> t \<Longrightarrow> t =\<^bsub>X\<^esub> u \<Longrightarrow> s =\<^bsub>X\<^esub> u"
  by (simp_all add: equal_except_def)

lemma Equal_except_refl [simp]: "\<sigma> \<simeq>\<^bsub>X\<^esub> \<sigma>"
  and Equal_except_sym: "\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<Longrightarrow> \<tau> \<simeq>\<^bsub>X\<^esub> \<sigma>"
  and Equal_except_trans: "\<rho> \<simeq>\<^bsub>X\<^esub> \<sigma> \<Longrightarrow> \<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<Longrightarrow> \<rho> \<simeq>\<^bsub>X\<^esub> \<tau>"
  and Equal_except_comp: "\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<Longrightarrow> \<sigma> \<circ> f \<simeq>\<^bsub>X\<^esub> \<tau> \<circ> f"
  and Equal_except_suffix: "\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<Longrightarrow> \<sigma>\<^bsup>+n\<^esup> \<simeq>\<^bsub>X\<^esub> \<tau>\<^bsup>+n\<^esup>"
  by (simp_all add: Equal_except_def equal_except_def suffix_def)

text \<open>
  A formula is independent of \<open>X\<close> if its value does not depend on the values of the variables in
  \<open>X\<close>.  This is the meaning of ``\<open>x\<close> does not occur in \<open>F\<close>'', which is syntactic.  The same
  notion for state functions and for actions.
\<close>

definition independent :: "'x set \<Rightarrow> ('x, 'v) formula \<Rightarrow> bool"
  where "independent X F \<longleftrightarrow> (\<forall>\<sigma> \<tau>. \<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<longrightarrow> (\<sigma> \<Turnstile> F) = (\<tau> \<Turnstile> F))"
definition independent_sf :: "'x set \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> bool"
  where "independent_sf X e \<longleftrightarrow> (\<forall>s t. s =\<^bsub>X\<^esub> t \<longrightarrow> e s = e t)"
definition independent_act :: "'x set \<Rightarrow> ('x, 'v) action \<Rightarrow> bool"
  where "independent_act X A \<longleftrightarrow>
    (\<forall>s t s' t'. s =\<^bsub>X\<^esub> t \<longrightarrow> s' =\<^bsub>X\<^esub> t' \<longrightarrow> A s s' = A t t')"

lemma independentD: "independent X F \<Longrightarrow> \<sigma> \<simeq>\<^bsub>X\<^esub> \<tau> \<Longrightarrow> \<sigma> \<Turnstile> F \<Longrightarrow> \<tau> \<Turnstile> F"
  by (simp add: independent_def)

lemma independent_sfD: "independent_sf X e \<Longrightarrow> s =\<^bsub>X\<^esub> t \<Longrightarrow> e s = e t"
  by (simp add: independent_sf_def)

named_theorems indep \<open>independence of variables\<close>

lemma independent_connectives [indep]:
  "independent X TRUEt"
  "independent X FALSEt"
  "independent X F \<Longrightarrow> independent X (\<^bold>\<not> F)"
  "independent X F \<Longrightarrow> independent X G \<Longrightarrow> independent X (F \<^bold>\<and> G)"
  "independent X F \<Longrightarrow> independent X G \<Longrightarrow> independent X (F \<^bold>\<or> G)"
  "independent X F \<Longrightarrow> independent X G \<Longrightarrow> independent X (F \<^bold>\<longrightarrow> G)"
  "independent X F \<Longrightarrow> independent X G \<Longrightarrow> independent X (F \<^bold>\<longleftrightarrow> G)"
  by (simp_all add: independent_def connective_defs)

lemma independent_quantifiers [indep]:
  "(\<And>c. independent X (F c)) \<Longrightarrow> independent X (\<^bold>\<forall>c. F c)"
  "(\<And>c. independent X (F c)) \<Longrightarrow> independent X (\<^bold>\<exists>c. F c)"
  by (simp_all add: independent_def connective_defs)

lemma independent_modalities [indep]:
  "independent X F \<Longrightarrow> independent X (\<box>F)"
  "independent X F \<Longrightarrow> independent X (\<diamond>F)"
  "independent_sf X P \<Longrightarrow> independent X (Init P)"
  "independent_act X A \<Longrightarrow> independent X (Step A)"
proof -
  assume F: "independent X F"
  have same: "(\<sigma>\<^bsup>+n\<^esup> \<Turnstile> F) = (\<tau>\<^bsup>+n\<^esup> \<Turnstile> F)" if "\<sigma> \<simeq>\<^bsub>X\<^esub> \<tau>" for \<sigma> \<tau> n
    using F Equal_except_suffix[OF that] by (simp add: independent_def)
  show "independent X (\<box>F)" and "independent X (\<diamond>F)"
    by (simp_all add: independent_def Always_def Eventually_def same)
next
  assume "independent_sf X P"
  then show "independent X (Init P)"
    by (simp add: independent_def independent_sf_def Init_def Equal_except_def)
next
  assume "independent_act X A"
  then show "independent X (Step A)"
    by (simp add: independent_def independent_act_def Step_def Equal_except_def)
qed

lemma independent_square [indep]:
  "independent_act X A \<Longrightarrow> independent_sf X v \<Longrightarrow> independent_act X (square A v)"
  "independent_act X A \<Longrightarrow> independent_sf X v \<Longrightarrow> independent_act X (angle A v)"
  by (simp_all add: independent_act_def independent_sf_def square_def angle_def)

lemma independent_ENABLED [indep]: "independent_act X A \<Longrightarrow> independent_sf X (ENABLED A)"
  unfolding independent_act_def independent_sf_def ENABLED_def by (metis equal_except_refl)

lemma independent_Compose [indep]:
  "independent_act X A \<Longrightarrow> independent_act X B \<Longrightarrow> independent_act X (Compose A B)"
  unfolding independent_act_def Compose_def by (metis equal_except_refl)

lemma independent_not_sf [indep]: "independent_sf X P \<Longrightarrow> independent_sf X (\<lambda>s. \<not> P s)"
  by (simp add: independent_sf_def)

theorem independent_fairness [indep]:
  "independent_act X A \<Longrightarrow> independent_sf X v \<Longrightarrow> independent X (WF v A)"
  "independent_act X A \<Longrightarrow> independent_sf X v \<Longrightarrow> independent X (SF v A)"
  unfolding WF_def SF_def by (intro indep; assumption)+

end
