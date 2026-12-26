(*  Title:   Closed_Formulas.thy
    Content: the formulas TRACE and INSERT of the checker are valid; the main theorem
*)

section \<open>TRACE and INSERT, and the main theorem\<close>

theory Closed_Formulas
  imports Checker_Soundness TLA_EE.Kernel_Axioms
begin

subsection \<open>The standard interpretation\<close>

text \<open>
  What the two formulas need of the constant operators of TLA+:
  numbers, \<open>+\<close>, \<open>-\<close> and function application as in the locale \<open>tla_values\<close>, two tuples are equal
  if and only if their components are, \<open>IF\<close>, and the elements of \<open>Nat \<setminus> {0}\<close>.  All other symbols, all
  binders and all parameters remain arbitrary.
\<close>

locale standard_interpretation =
  tla_interpretation \<V> istrue \<I> \<B> \<P> + tla_values num plus minus app
  for \<V> :: "bool \<Rightarrow> 'v" and istrue :: "'v \<Rightarrow> bool"
    and \<I> :: "sym \<Rightarrow> 'v list \<Rightarrow> 'v"
    and \<B> :: "sym \<Rightarrow> nat \<Rightarrow> 'v list \<Rightarrow> ((nat \<Rightarrow> 'v) \<Rightarrow> 'v) \<Rightarrow> 'v"
    and \<P> :: "nat \<Rightarrow> (nat, 'v) behavior \<Rightarrow> 'v"
    and num :: "nat \<Rightarrow> 'v" and plus minus app :: "'v \<Rightarrow> 'v \<Rightarrow> 'v" +
  assumes I_Num [simp]: "\<I> (Num STR ''0'') [] = num 0" "\<I> (Num STR ''1'') [] = num 1"
    and I_Plus [simp]: "\<I> Plus [a, b] = plus a b"
    and I_Minus [simp]: "\<I> Minus [a, b] = minus a b"
    and I_Apply [simp]: "\<I> Apply [a, b] = app a b"
    and I_Tuple [simp]: "\<I> Tuple as = \<I> Tuple bs \<longleftrightarrow> as = bs"
    and I_If [simp]: "\<I> If [c, a, b] = (if istrue c then a else b)"
    and I_positive [simp]:
      "istrue (\<I> In [a, \<I> SetMinus [\<I> Nats [], \<I> Enum [num 0]]]) \<longleftrightarrow> a \<in> range num - {num 0}"
begin

subsection \<open>TRACE\<close>

text \<open>
  Two quantifiers of the syntax and two of the semantic layer, where the variable of the outer one is
  number 1.  The values \<open>w\<close>, \<open>w'\<close> of the two variables outside the quantifiers do not matter.
\<close>

lemma holds_EE_EE:
  assumes F: "si F" and sem: "Ins 0 w (Ins 0 w' \<beta>) \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>1: \<^bold>\<exists>\<^bold>\<exists>0: holds \<xi> F)"
  shows "holds \<xi> (TEE (TEE F)) \<beta>"
proof -
  from sem obtain \<rho> \<tau> where \<rho>: "Ins 0 w (Ins 0 w' \<beta>) \<approx> \<rho>" and \<tau>: "\<rho> \<simeq>\<^bsub>{1}\<^esub> \<tau>"
    and F\<tau>: "\<tau> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>0: holds \<xi> F)" unfolding EE_def by blast
  from \<rho> obtain w1 \<rho>1 where \<rho>1: "\<rho> = Ins 0 w1 \<rho>1" "Ins 0 w' \<beta> \<approx> \<rho>1" by (rule stut_Ins)
  from \<rho>1(2) obtain w2 \<rho>2 where \<rho>2: "\<rho>1 = Ins 0 w2 \<rho>2" "\<beta> \<approx> \<rho>2" by (rule stut_Ins)
  have "\<tau> n i = Ins 0 w1 (Ins 0 (\<lambda>n. \<tau> n 1) \<rho>2) n i" for n i
  proof (cases "i = 1")
    case True then show ?thesis by (simp add: Ins_def ins_def)
  next
    case False
    then have "\<tau> n i = \<rho> n i" using \<tau> by (simp add: Equal_except_def equal_except_def)
    then show ?thesis using False by (simp add: \<rho>1(1) \<rho>2(1) Ins_def ins_def)
  qed
  then have "\<tau> = Ins 0 w1 (Ins 0 (\<lambda>n. \<tau> n 1) \<rho>2)" by (intro ext)
  then have "holds \<xi> (TEE F) (Ins 0 (\<lambda>n. \<tau> n 1) \<rho>2)" using F\<tau> denotes_EE[OF F] by metis
  then show ?thesis unfolding holds_EE[of \<xi> "TEE F"] using \<rho>2(2) by blast
qed

definition trace_body :: tm where
  "trace_body = (let v = TVar 2; h = TVar 1; t = TVar 0 in
     TAnd (TEq h zero) (TAnd
       (TBox (TSquare (TAnd (mk_neq (TPrime v) v) (TAnd (TEq (TPrime h) (TOp Plus [h, one])) (TEq (TPrime t) t)))
                      (TOp Tuple [h, t, v])))
       (TBox (TEq v (TOp Apply [t, h])))))"

lemma denotes_Trace: "holds \<xi> trace_body = Trace 2 1 0"
proof
  fix \<sigma>
  show "holds \<xi> trace_body \<sigma> = Trace 2 1 0 \<sigma>"
    unfolding sat_Trace by (simp add: trace_body_def Let_def mk_neq_def suffix_def)
qed

theorem TRACE_valid: "holds \<xi> trace_formula \<sigma>"
proof -
  have si: "si trace_body" by (simp add: trace_body_def Let_def mk_neq_def prime_level.simps)
  have "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>1: \<^bold>\<exists>\<^bold>\<exists>0: holds \<xi> trace_body)"
    unfolding denotes_Trace by (rule Trace_exists) simp_all
  then have "holds \<xi> (TEE (TEE trace_body)) \<beta>" for \<beta>
    using holds_EE_EE[OF si] validD by blast
  then show ?thesis unfolding trace_formula_def Let_def holds_AA trace_body_def by blast
qed


subsection \<open>INSERT\<close>

definition insert_body :: tm where
  "insert_body = (let v = TVar 2; k = TVar 1; s = TVar 0 in
     TAnd (TEq s k) (TAnd
       (TBox (TSquare (TOp If [TEq s zero, TEq (TPrime s) (TPrime k),
                               TAnd (TEq (TPrime v) v) (TEq (TPrime s) (TOp Minus [s, one]))])
                      (TOp Tuple [s, v])))
       (TBox (mk_dia_angle (TEq s zero) s))))"

lemma denotes_Insert: "holds \<xi> insert_body = Insert 2 1 0"
proof
  fix \<sigma>
  have fair: "holds \<xi> (TBox (mk_dia_angle (TEq (TVar 0) zero) (TVar 0))) \<sigma> \<longleftrightarrow>
      (\<forall>m. \<exists>n\<ge>m. \<sigma> n 0 = num 0 \<and> \<sigma> (Suc n) 0 \<noteq> \<sigma> n 0)"
  proof -
    have l: "level (TEq (TVar 0) zero) \<le> 2" "level (TVar 0) \<le> 1" by simp_all
    show ?thesis
      unfolding denotes_connectives(5) denotes_DiaAngle[OF l] sat_Always_Eventually sat_suffix_Step angle_def
      by (simp add: action_of_def state_of_def)
  qed
  have "holds \<xi> (TOp If [a, b, c]) \<sigma> = (if holds \<xi> a \<sigma> then holds \<xi> b \<sigma> else holds \<xi> c \<sigma>)" for a b c \<sigma>
    by (simp add: holds_def)
  then show "holds \<xi> insert_body \<sigma> = Insert 2 1 0 \<sigma>"
    unfolding sat_Insert insert_body_def Let_def holds_connectives(4) fair by (simp add: suffix_def)
qed

theorem INSERT_valid: "holds \<xi> insert_formula \<sigma>"
proof -
  let ?premise = "TBox (TOp In [TVar 0, TOp SetMinus [TOp Nats [], TOp Enum [zero]]])"
  have si: "si insert_body"
    by (simp add: insert_body_def Let_def mk_dia_angle_def prime_level.simps)
  have "holds \<xi> (TEE insert_body) \<beta>" if "holds \<xi> ?premise \<beta>" for \<beta>
  proof -
    have "\<beta> n 0 \<in> range num - {num 0}" for n
      using that by (simp only: holds_connectives) (simp add: holds_def suffix_def)
    then have k: "Ins 0 (\<lambda>_. num 0) \<beta> \<Turnstile> \<box>(Init (\<lambda>w. w 1 \<in> range num - {num 0}))"
      unfolding sat_Always_Init by (simp add: Ins_def ins_def)
    have exists: "\<turnstile> \<box>(Init (\<lambda>w :: (nat, 'v) state. w 1 \<in> range num - {num 0})) \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>0: Insert 2 1 0)"
      by (rule Insert_exists) simp_all
    let ?\<beta> = "Ins 0 (\<lambda>_. num 0) \<beta>"
    have "?\<beta> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>0: Insert 2 1 0)" using exists k by (simp only: valid_def Imp_def)
    then have "?\<beta> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>0: holds \<xi> insert_body)" by (simp only: denotes_Insert)
    then show ?thesis by (simp only: denotes_EE[OF si, where w = "\<lambda>_. num 0"])
  qed
  then show ?thesis
    unfolding insert_formula_def Let_def holds_AA holds_connectives insert_body_def by blast
qed


subsection \<open>The main theorem\<close>

text \<open>
  \<^bold>\<open>If the checker accepts an obligation, and the facts that it calls derived hold of every behavior that
  satisfies its assumptions, then the obligation is valid.\<close>  The interpretation of the parameters, of the
  symbols that are not listed above, and of the free rigid identifiers (\<open>\<xi>\<close>) is arbitrary; it is the same
  in the hypothesis and in the conclusion.
\<close>

theorem checker_sound:
  assumes "check r ob" and "\<And>\<Gamma> G. ob = Obligation \<Gamma> G \<Longrightarrow> derived_facts_ok \<xi> \<Gamma>"
  shows "valid_obligation \<xi> ob"
proof (cases ob)
  case (Obligation \<Gamma> G)
  show ?thesis
    unfolding Obligation
  proof (rule check_sound)
    show "check r (Obligation \<Gamma> G)" using assms(1) by (simp only: Obligation)
    show "derived_facts_ok \<xi> \<Gamma>" using assms(2) Obligation by blast
  qed (rule TRACE_valid, rule INSERT_valid)
qed

text \<open>In particular, an accepted obligation without derived facts, such as TRACE itself, is simply valid.\<close>

corollary checker_sound_no_facts:
  "check r (Obligation \<Gamma> G) \<Longrightarrow> \<forall>h \<in> set \<Gamma>. \<exists>u F. h = Assumed u F \<Longrightarrow> valid_obligation \<xi> (Obligation \<Gamma> G)"
  by (rule checker_sound) (auto simp: derived_facts_ok_def)

end


subsection \<open>A standard interpretation exists\<close>

text \<open>
  The assumptions of the locale can be satisfied in Isabelle/HOL, with the values \<open>seq_value\<close> of the
  theory \<open>Kernel_Axioms\<close>.  A tuple is coded by its length and its components.  This
  interpretation only shows that the assumptions are consistent; it is not that of TLA+.
\<close>

definition sv_tuple :: "seq_value list \<Rightarrow> seq_value" where
  "sv_tuple as = (\<lambda>k. case prod_decode k of (i, j) \<Rightarrow>
     (case i of 0 \<Rightarrow> length as | Suc i' \<Rightarrow> if i' < length as then (as ! i') j else 0))"

lemma sv_tuple_eq: "sv_tuple as = sv_tuple bs \<longleftrightarrow> as = bs"
proof
  assume eq: "sv_tuple as = sv_tuple bs"
  have "length as = length bs"
    using fun_cong[OF eq, of "prod_encode (0, 0)"] by (simp add: sv_tuple_def)
  moreover have "(as ! i) j = (bs ! i) j" if "i < length as" for i j
    using fun_cong[OF eq, of "prod_encode (Suc i, j)"] that calculation by (simp add: sv_tuple_def)
  ultimately show "as = bs" by (intro nth_equalityI) auto
qed simp

definition sv_bool :: "bool \<Rightarrow> seq_value" where "sv_bool b = sv_num (if b then 1 else 0)"

fun sv_op :: "sym \<Rightarrow> seq_value list \<Rightarrow> seq_value" where
  "sv_op (Num s) _ = (if s = STR ''1'' then sv_num 1 else sv_num 0)"
| "sv_op Plus [a, b] = sv_plus a b"
| "sv_op Minus [a, b] = sv_minus a b"
| "sv_op Apply [a, b] = sv_app a b"
| "sv_op Tuple as = sv_tuple as"
| "sv_op If [c, a, b] = (if c = sv_num 1 then a else b)"
| "sv_op In [a, S] = sv_bool (a \<in> range sv_num - {sv_num 0})"
| "sv_op _ _ = sv_num 0"

interpretation sv: standard_interpretation sv_bool "\<lambda>v. v = sv_num 1" sv_op \<B> \<P>
    sv_num sv_plus sv_minus sv_app for \<B> \<P>
  by unfold_locales (simp_all add: sv_bool_def sv_tuple_eq seq_values.num_eq del: One_nat_def)

end
