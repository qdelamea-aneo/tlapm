(*  Title:   Evaluation.thy
    Content: the value of a term in a behavior; the link with the semantic layer
*)

section \<open>The meaning of the terms\<close>

theory Evaluation
  imports Syntax TLA_EE.Substitution
begin

subsection \<open>Inserting a variable in a behavior\<close>

text \<open>
  Variables are numbers, so a state is a function from numbers to values.  \<open>ins c x s\<close> is the state
  \<open>s\<close> with a new variable at place \<open>c\<close>, which has the value \<open>x\<close>; \<open>Ins c w \<sigma>\<close> does it in every state
  of a behavior, with the values \<open>w 0\<close>, \<open>w 1\<close>, \dots
\<close>

definition ins :: "nat \<Rightarrow> 'v \<Rightarrow> (nat, 'v) state \<Rightarrow> (nat, 'v) state"
  where "ins c x s = (\<lambda>i. if i < c then s i else if i = c then x else s (i - 1))"

definition Ins :: "nat \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> (nat, 'v) behavior \<Rightarrow> (nat, 'v) behavior"
  where "Ins c w \<sigma> = (\<lambda>n. ins c (w n) (\<sigma> n))"

text \<open>\<open>del c s\<close> removes the variable \<open>c\<close>.\<close>

definition del :: "nat \<Rightarrow> (nat, 'v) state \<Rightarrow> (nat, 'v) state"
  where "del c s = (\<lambda>i. if i < c then s i else s (Suc i))"

lemma del_ins [simp]: "del c (ins c x s) = s"
  by (auto simp: del_def ins_def fun_eq_iff)

lemma ins_del [simp]: "ins c (s c) (del c s) = s"
  by (auto simp: del_def ins_def fun_eq_iff)

lemma Ins_state: "Ins c w \<sigma> n = ins c (w n) (\<sigma> n)"
  by (simp add: Ins_def)

lemma Ins_suffix: "(Ins c w \<sigma>)\<^bsup>+n\<^esup> = Ins c (w\<^bsup>+n\<^esup>) (\<sigma>\<^bsup>+n\<^esup>)"
  by (simp add: Ins_def suffix_def)

lemma Ins_comp: "Ins c w \<sigma> \<circ> f = Ins c (w \<circ> f) (\<sigma> \<circ> f)"
  by (simp add: Ins_def comp_def)

lemma Ins_Ins: "Ins 0 u (Ins c w \<sigma>) = Ins (Suc c) w (Ins 0 u \<sigma>)"
  by (auto simp: Ins_def ins_def fun_eq_iff)

text \<open>\<open>two s t\<close> is the behavior that starts with the step from \<open>s\<close> to \<open>t\<close>.\<close>

definition two :: "'s \<Rightarrow> 's \<Rightarrow> nat \<Rightarrow> 's" where "two s t = (\<lambda>n. if n = 0 then s else t)"

lemma two_simps [simp]: "two s t 0 = s" "two s t (Suc n) = t" "(two s t)\<^bsup>+Suc n\<^esup> = (\<lambda>_. t)"
  by (simp_all add: two_def suffix_def)

lemma two_ins: "two (ins c x s) (ins c y t) = Ins c (two x y) (two s t)"
  by (auto simp: two_def Ins_def)

lemma suffix_0 [simp]: "\<sigma>\<^bsup>+0\<^esup> = \<sigma>"
  by (simp add: suffix_def)


subsection \<open>The value of a term\<close>

text \<open>
  An interpretation of the constant symbols and of the parameters.

  \<^item> \<open>\<V>\<close> gives the values of \<open>TRUE\<close> and \<open>FALSE\<close>, and \<open>istrue v\<close> says that the value \<open>v\<close> is \<open>TRUE\<close>.  As in
    the logic that tlapm uses, a formula whose value is not a Boolean is not true.
  \<^item> \<open>\<I> s\<close> is the operator that the symbol \<open>s\<close> denotes, and \<open>\<B> s n\<close> the operator that the binder \<open>s\<close>
    denotes: it receives the values of the domains, and the body as a function of the values of
    the bound identifiers.
  \<^item> \<open>\<P> p\<close> is the formula for which the parameter \<open>p\<close> stands.
\<close>

locale tla_interpretation =
  fixes \<V> :: "bool \<Rightarrow> 'v" and istrue :: "'v \<Rightarrow> bool"
    and \<I> :: "sym \<Rightarrow> 'v list \<Rightarrow> 'v"
    and \<B> :: "sym \<Rightarrow> nat \<Rightarrow> 'v list \<Rightarrow> ((nat \<Rightarrow> 'v) \<Rightarrow> 'v) \<Rightarrow> 'v"
    and \<P> :: "nat \<Rightarrow> (nat, 'v) behavior \<Rightarrow> 'v"
  assumes istrue_\<V> [simp]: "istrue (\<V> b) = b"
begin

text \<open>
  A \<open>STATE\<close> parameter sees only the first state of the behavior, an \<open>ACTION\<close> parameter the first two.
\<close>

fun seen :: "param_level \<Rightarrow> (nat, 'v) behavior \<Rightarrow> (nat, 'v) behavior" where
  "seen PState \<sigma> = (\<lambda>_. \<sigma> 0)"
| "seen PAction \<sigma> = two (\<sigma> 0) (\<sigma> 1)"
| "seen PTemporal \<sigma> = \<sigma>"

text \<open>\<open>outer k \<sigma>\<close> forgets the \<open>k\<close> innermost variables.  \<open>bind n v \<xi>\<close> gives values to \<open>n\<close> new rigid ones.\<close>

definition outer :: "nat \<Rightarrow> (nat, 'v) behavior \<Rightarrow> (nat, 'v) behavior"
  where "outer k \<sigma> = (\<lambda>n i. \<sigma> n (i + k))"
definition bind :: "nat \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> (nat \<Rightarrow> 'v)"
  where "bind n v \<xi> = (\<lambda>i. if i < n then v i else \<xi> (i - n))"

text \<open>
  \<open>\<lbrakk>e\<rbrakk> \<xi> \<sigma>\<close> is the value of the term \<open>e\<close> in the behavior \<open>\<sigma>\<close>, when \<open>\<xi>\<close> gives the values of the rigid
  identifiers.  A state function is evaluated in the first state of \<open>\<sigma>\<close>, an action in its first step, as in
  the semantics of TLA.  In the clause of \<open>\<exists>\<exists>\<close>, which is equation (49), the bound variable is new:
  it has no value in \<open>\<sigma>\<close>, so ``equal except on \<open>x\<close>'' becomes ``\<open>\<rho>\<close> with an additional variable''.
\<close>

primrec eval :: "tm \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> (nat, 'v) behavior \<Rightarrow> 'v"  (\<open>\<lbrakk>_\<rbrakk>\<close> [0] 1000) where
  "\<lbrakk>TVar i\<rbrakk> \<xi> \<sigma> = \<sigma> 0 i"
| "\<lbrakk>TRigid i\<rbrakk> \<xi> \<sigma> = \<xi> i"
| "\<lbrakk>TParam l k p\<rbrakk> \<xi> \<sigma> = \<P> p (outer k (seen l \<sigma>))"
| "\<lbrakk>TBool b\<rbrakk> \<xi> \<sigma> = \<V> b"
| "\<lbrakk>TOp s es\<rbrakk> \<xi> \<sigma> = \<I> s (map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es)"
| "\<lbrakk>TBind s n ds e\<rbrakk> \<xi> \<sigma> = \<B> s n (map (\<lambda>d. \<lbrakk>d\<rbrakk> \<xi> \<sigma>) ds) (\<lambda>v. \<lbrakk>e\<rbrakk> (bind n v \<xi>) \<sigma>)"
| "\<lbrakk>TEq a b\<rbrakk> \<xi> \<sigma> = \<V> (\<lbrakk>a\<rbrakk> \<xi> \<sigma> = \<lbrakk>b\<rbrakk> \<xi> \<sigma>)"
| "\<lbrakk>TNot F\<rbrakk> \<xi> \<sigma> = \<V> (\<not> istrue (\<lbrakk>F\<rbrakk> \<xi> \<sigma>))"
| "\<lbrakk>TAnd F G\<rbrakk> \<xi> \<sigma> = \<V> (istrue (\<lbrakk>F\<rbrakk> \<xi> \<sigma>) \<and> istrue (\<lbrakk>G\<rbrakk> \<xi> \<sigma>))"
| "\<lbrakk>TOr F G\<rbrakk> \<xi> \<sigma> = \<V> (istrue (\<lbrakk>F\<rbrakk> \<xi> \<sigma>) \<or> istrue (\<lbrakk>G\<rbrakk> \<xi> \<sigma>))"
| "\<lbrakk>TImp F G\<rbrakk> \<xi> \<sigma> = \<V> (istrue (\<lbrakk>F\<rbrakk> \<xi> \<sigma>) \<longrightarrow> istrue (\<lbrakk>G\<rbrakk> \<xi> \<sigma>))"
| "\<lbrakk>TPrime e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>)"
| "\<lbrakk>TEnabled A\<rbrakk> \<xi> \<sigma> = \<V> (\<exists>t. istrue (\<lbrakk>A\<rbrakk> \<xi> (two (\<sigma> 0) t)))"
| "\<lbrakk>TSquare A v\<rbrakk> \<xi> \<sigma> = \<V> (istrue (\<lbrakk>A\<rbrakk> \<xi> \<sigma>) \<or> \<lbrakk>v\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>v\<rbrakk> \<xi> \<sigma>)"
| "\<lbrakk>TBox F\<rbrakk> \<xi> \<sigma> = \<V> (\<forall>n. istrue (\<lbrakk>F\<rbrakk> \<xi> (\<sigma>\<^bsup>+n\<^esup>)))"
| "\<lbrakk>TEE F\<rbrakk> \<xi> \<sigma> = \<V> (\<exists>\<rho> u. \<sigma> \<approx> \<rho> \<and> istrue (\<lbrakk>F\<rbrakk> \<xi> (Ins 0 u \<rho>)))"

text \<open>\<open>holds \<xi> F\<close> is the formula of the semantic layer that the term \<open>F\<close> denotes.\<close>

definition holds :: "(nat \<Rightarrow> 'v) \<Rightarrow> tm \<Rightarrow> (nat, 'v) formula"
  where "holds \<xi> F = (\<lambda>\<sigma>. istrue (\<lbrakk>F\<rbrakk> \<xi> \<sigma>))"

lemma holds_connectives [simp]:
  "holds \<xi> (TBool b) \<sigma> = b"
  "holds \<xi> (TEq e f) \<sigma> = (\<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>f\<rbrakk> \<xi> \<sigma>)"
  "holds \<xi> (TNot F) \<sigma> = (\<not> holds \<xi> F \<sigma>)"
  "holds \<xi> (TAnd F G) \<sigma> = (holds \<xi> F \<sigma> \<and> holds \<xi> G \<sigma>)"
  "holds \<xi> (TOr F G) \<sigma> = (holds \<xi> F \<sigma> \<or> holds \<xi> G \<sigma>)"
  "holds \<xi> (TImp F G) \<sigma> = (holds \<xi> F \<sigma> \<longrightarrow> holds \<xi> G \<sigma>)"
  "holds \<xi> (TBox F) \<sigma> = (\<forall>n. holds \<xi> F (\<sigma>\<^bsup>+n\<^esup>))"
  "holds \<xi> (TSquare A v) \<sigma> = (holds \<xi> A \<sigma> \<or> \<lbrakk>v\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>v\<rbrakk> \<xi> \<sigma>)"
  "holds \<xi> (TEnabled A) \<sigma> = (\<exists>t. holds \<xi> A (two (\<sigma> 0) t))"
  by (simp_all add: holds_def)

lemma holds_EE: "holds \<xi> (TEE F) \<sigma> = (\<exists>\<rho> u. \<sigma> \<approx> \<rho> \<and> holds \<xi> F (Ins 0 u \<rho>))"
  by (simp add: holds_def)

lemma holds_AA: "holds \<xi> (mk_AA F) \<sigma> = (\<forall>\<rho> u. \<sigma> \<approx> \<rho> \<longrightarrow> holds \<xi> F (Ins 0 u \<rho>))"
  by (auto simp: mk_AA_def holds_def)


subsection \<open>Levels\<close>

lemma max_list_le [simp]: "max_list ls \<le> n \<longleftrightarrow> (\<forall>l \<in> set ls. l \<le> n)"
  by (induction ls) auto

lemma all_list [simp]: "list_all (\<lambda>b. b) (map f es) \<longleftrightarrow> (\<forall>e \<in> set es. f e)"
  by (simp add: list_all_iff)

lemma prime_level_le: "prime_level l \<le> n \<Longrightarrow> n \<le> 2 \<Longrightarrow> l \<le> n - 1"
    "prime_level l \<le> 2 \<longleftrightarrow> l \<le> 1"
  by (auto split: if_splits)

declare prime_level.simps [simp del]

text \<open>
  The value of a term of level \<open>n \<le> 2\<close> depends on the first \<open>n\<close> states of the behavior only: a
  constant on none, a state function on the current one, an action on the current and the next one.
\<close>

theorem level_sound:
  "level e \<le> n \<Longrightarrow> n \<le> 2 \<Longrightarrow> \<forall>i<n. \<sigma> i = \<tau> i \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>"
proof (induction e arbitrary: n \<xi> \<sigma> \<tau>)
  case (TParam l k p)
  then have "seen l \<sigma> = seen l \<tau>" by (cases l) simp_all
  then show ?case by simp
next
  case (TOp s es)
  then have "\<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>" if "e \<in> set es" for e using that by (intro TOp.IH) auto
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<tau>) es" by simp
  then show ?case by (simp only: eval.simps)
next
  case (TBind s m ds e)
  then have "\<lbrakk>d\<rbrakk> \<xi> \<sigma> = \<lbrakk>d\<rbrakk> \<xi> \<tau>" if "d \<in> set ds" for d using that by (intro TBind.IH(1)) auto
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<tau>) ds" by simp
  moreover have "\<lbrakk>e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e\<rbrakk> \<xi>' \<tau>" for \<xi>' using TBind.prems by (intro TBind.IH(2)) auto
  ultimately show ?case by (simp only: eval.simps)
next
  case (TEq a b)
  have "\<lbrakk>a\<rbrakk> \<xi> \<sigma> = \<lbrakk>a\<rbrakk> \<xi> \<tau>" "\<lbrakk>b\<rbrakk> \<xi> \<sigma> = \<lbrakk>b\<rbrakk> \<xi> \<tau>" using TEq.prems by (auto intro!: TEq.IH)
  then show ?case by (simp only: eval.simps)
next
  case (TNot F)
  have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" using TNot.prems by (auto intro!: TNot.IH)
  then show ?case by (simp only: eval.simps)
next
  case (TAnd F G)
  have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" using TAnd.prems by (auto intro!: TAnd.IH)
  then show ?case by (simp only: eval.simps)
next
  case (TOr F G)
  have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" using TOr.prems by (auto intro!: TOr.IH)
  then show ?case by (simp only: eval.simps)
next
  case (TImp F G)
  have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" using TImp.prems by (auto intro!: TImp.IH)
  then show ?case by (simp only: eval.simps)
next
  case (TPrime e)
  have "level e \<le> n - 1" using prime_level_le(1)[of "level e" n] TPrime.prems by simp
  then have "\<lbrakk>e\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>e\<rbrakk> \<xi> (\<tau>\<^bsup>+1\<^esup>)"
    using TPrime.prems by (intro TPrime.IH[of "n - 1"]) (auto simp: suffix_def)
  then show ?case by (simp only: eval.simps)
next
  case (TEnabled A)
  then have "0 < n" by (auto split: if_splits)
  then have "\<sigma> 0 = \<tau> 0" using TEnabled.prems by blast
  then show ?case by simp
next
  case (TSquare A v)
  have "level v \<le> n - 1" using prime_level_le(1)[of "level v" n] TSquare.prems by simp
  then have "\<lbrakk>v\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>v\<rbrakk> \<xi> (\<tau>\<^bsup>+1\<^esup>)" "\<lbrakk>v\<rbrakk> \<xi> \<sigma> = \<lbrakk>v\<rbrakk> \<xi> \<tau>"
    using TSquare.prems by (auto intro!: TSquare.IH(2)[of "n - 1"] simp: suffix_def)
  moreover have "\<lbrakk>A\<rbrakk> \<xi> \<sigma> = \<lbrakk>A\<rbrakk> \<xi> \<tau>" using TSquare.prems by (auto intro!: TSquare.IH(1))
  ultimately show ?case by (simp only: eval.simps)
qed simp_all

lemma level_0: "level e = 0 \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>"
  by (rule level_sound[of _ 0]) simp_all

lemma level_1: "level e \<le> 1 \<Longrightarrow> \<sigma> 0 = \<tau> 0 \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>"
  by (rule level_sound[of _ 1]) simp_all

lemma level_2: "level e \<le> 2 \<Longrightarrow> \<sigma> 0 = \<tau> 0 \<Longrightarrow> \<sigma> 1 = \<tau> 1 \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>"
  by (rule level_sound[of _ 2]) (auto simp: less_Suc_eq numeral_2_eq_2)


subsection \<open>The link with the semantic layer\<close>

text \<open>
  The operators of the syntax denote those of the theories \<open>Formulas\<close> and \<open>Temporal_Quantifiers\<close>.
  \<open>state_of \<xi> e\<close> and \<open>action_of \<xi> A\<close> are the state function and the action that the terms denote.
\<close>

definition state_of :: "(nat \<Rightarrow> 'v) \<Rightarrow> tm \<Rightarrow> (nat, 'v, 'v) statefun"
  where "state_of \<xi> e = (\<lambda>s. \<lbrakk>e\<rbrakk> \<xi> (\<lambda>_. s))"
definition action_of :: "(nat \<Rightarrow> 'v) \<Rightarrow> tm \<Rightarrow> (nat, 'v) action"
  where "action_of \<xi> A = (\<lambda>s t. holds \<xi> A (two s t))"

lemma eval_state: "level e \<le> 1 \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = state_of \<xi> e (\<sigma> 0)"
  unfolding state_of_def by (rule level_1) simp_all

lemma holds_action: "level A \<le> 2 \<Longrightarrow> holds \<xi> A \<sigma> = action_of \<xi> A (\<sigma> 0) (\<sigma> 1)"
  unfolding action_of_def holds_def using level_2[of A \<sigma> "two (\<sigma> 0) (\<sigma> 1)"] by simp

theorem denotes_connectives:
  "holds \<xi> (TNot F) = (\<^bold>\<not> holds \<xi> F)"
  "holds \<xi> (TAnd F G) = (holds \<xi> F \<^bold>\<and> holds \<xi> G)"
  "holds \<xi> (TOr F G) = (holds \<xi> F \<^bold>\<or> holds \<xi> G)"
  "holds \<xi> (TImp F G) = (holds \<xi> F \<^bold>\<longrightarrow> holds \<xi> G)"
  "holds \<xi> (TBox F) = \<box>(holds \<xi> F)"
  "holds \<xi> (mk_dia F) = \<diamond>(holds \<xi> F)"
  by (simp_all add: fun_eq_iff connective_defs Always_def Eventually_def mk_dia_def)

theorem denotes_state: "level e \<le> 1 \<Longrightarrow> holds \<xi> e = Init (\<lambda>s. istrue (state_of \<xi> e s))"
  by (simp add: fun_eq_iff holds_def Init_def eval_state)

theorem denotes_action: "level A \<le> 2 \<Longrightarrow> holds \<xi> A = Step (action_of \<xi> A)"
  by (simp add: fun_eq_iff Step_def holds_action)

theorem denotes_square:
  assumes "level A \<le> 2" "level v \<le> 1"
  shows "holds \<xi> (TSquare A v) = Step (square (action_of \<xi> A) (state_of \<xi> v))"
    and "holds \<xi> (mk_angle A v) = Step (angle (action_of \<xi> A) (state_of \<xi> v))"
  using assms
  by (auto simp: fun_eq_iff Step_def square_def angle_def holds_action eval_state suffix_def mk_angle_def)

lemma denotes_DiaAngle:
  assumes "level A \<le> 2" "level v \<le> 1"
  shows "holds \<xi> (mk_dia_angle A v) = \<diamond>\<langle>action_of \<xi> A\<rangle>_(state_of \<xi> v)"
  using assms unfolding mk_dia_angle_def
  by (auto simp: fun_eq_iff Eventually_def Step_def angle_def holds_action eval_state suffix_def)

lemma denotes_ENABLED:
  assumes "level A \<le> 2"
  shows "holds \<xi> (TEnabled A) = Init (ENABLED (action_of \<xi> A))"
  by (simp add: fun_eq_iff Init_def ENABLED_def action_of_def)

theorem denotes_fairness:
  assumes l: "level A \<le> 2" "level v \<le> 1"
  shows "holds \<xi> (mk_WF v A) = WF (state_of \<xi> v) (action_of \<xi> A)"
    and "holds \<xi> (mk_SF v A) = SF (state_of \<xi> v) (action_of \<xi> A)"
proof -
  have "action_of \<xi> (mk_angle A v) = angle (action_of \<xi> A) (state_of \<xi> v)"
    using l by (auto simp: fun_eq_iff action_of_def angle_def mk_angle_def eval_state suffix_def)
  moreover have "level (mk_angle A v) \<le> 2" using l by (simp add: mk_angle_def prime_level_le)
  ultimately have "holds \<xi> (TNot (TEnabled (mk_angle A v))) =
      Init (\<lambda>s. \<not> ENABLED (angle (action_of \<xi> A) (state_of \<xi> v)) s)"
    by (simp add: denotes_connectives(1) denotes_ENABLED) (simp add: Neg_def Init_def)
  then show "holds \<xi> (mk_WF v A) = WF (state_of \<xi> v) (action_of \<xi> A)"
    and "holds \<xi> (mk_SF v A) = SF (state_of \<xi> v) (action_of \<xi> A)"
    unfolding mk_WF_def mk_SF_def WF_def SF_def
    by (simp_all only: denotes_connectives denotes_DiaAngle[OF l])
qed

end

end
