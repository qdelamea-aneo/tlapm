(*  Title:   Enabled_Rewrites.thy
    Content: the rewriting rules of the pragma ENABLEDrewrites, as equations between values
*)

section \<open>The rewriting rules for \<open>ENABLED\<close>\<close>

theory Enabled_Rewrites
  imports TLA_EE.Formulas
begin

text \<open>
  In TLA+ formulas and terms are the same thing: \<open>ENABLED A\<close> is a term whose value is \<open>TRUE\<close> or
  \<open>FALSE\<close>, also if the value of \<open>A\<close> is not Boolean.  An expression is here a function of the current
  and the next state.  \<open>\<V> b\<close> is the value of a truth value, and \<open>istrue v\<close> says that \<open>v\<close> is \<open>TRUE\<close>.
  A rewriting must keep the \<^emph>\<open>value\<close>, not only the truth.
\<close>

type_synonym ('x, 'v) expr = "('x, 'v) state \<Rightarrow> ('x, 'v) state \<Rightarrow> 'v"

locale truth_values =
  fixes \<V> :: "bool \<Rightarrow> 'v" and istrue :: "'v \<Rightarrow> bool"
  assumes istrue_\<V> [simp]: "istrue (\<V> b) = b"
begin

definition enabled :: "('x, 'v) expr \<Rightarrow> ('x, 'v) expr"
  where "enabled A = (\<lambda>s t. \<V> (\<exists>u. istrue (A s u)))"
definition either :: "('x, 'v) expr \<Rightarrow> ('x, 'v) expr \<Rightarrow> ('x, 'v) expr"
  where "either A B = (\<lambda>s t. \<V> (istrue (A s t) \<or> istrue (B s t)))"
definition both :: "('x, 'v) expr \<Rightarrow> ('x, 'v) expr \<Rightarrow> ('x, 'v) expr"
  where "both A B = (\<lambda>s t. \<V> (istrue (A s t) \<and> istrue (B s t)))"
definition ifthen :: "('x, 'v) expr \<Rightarrow> ('x, 'v) expr \<Rightarrow> ('x, 'v) expr \<Rightarrow> ('x, 'v) expr"
  where "ifthen p A B = (\<lambda>s t. if istrue (p s t) then A s t else B s t)"
definition true :: "('x, 'v) expr" where "true = (\<lambda>s t. \<V> True)"

text \<open>\<open>\<exists>i \<in> S : A i\<close>, where \<open>mem a b\<close> says that the value \<open>a\<close> is an element of the value \<open>b\<close>.\<close>

definition exists_in :: "('v \<Rightarrow> 'v \<Rightarrow> bool) \<Rightarrow> ('x, 'v) expr \<Rightarrow> ('v \<Rightarrow> ('x, 'v) expr) \<Rightarrow> ('x, 'v) expr"
  where "exists_in mem S A = (\<lambda>s t. \<V> (\<exists>i. mem i (S s t) \<and> istrue (A i s t)))"

lemmas expr_defs = enabled_def either_def both_def ifthen_def true_def exists_in_def

text \<open>
  \<open>state_expr e\<close>: \<open>e\<close> does not depend on the next state.  \<open>primed X A\<close>: \<open>A\<close> depends on the values
  of the variables in \<open>X\<close> only in the next state.  \<open>boolean e\<close>: all values of \<open>e\<close> are Boolean.
\<close>

definition state_expr :: "('x, 'v) expr \<Rightarrow> bool" where "state_expr e \<longleftrightarrow> (\<forall>s t u. e s t = e s u)"
definition primed :: "'x set \<Rightarrow> ('x, 'v) expr \<Rightarrow> bool"
  where "primed X A \<longleftrightarrow> (\<forall>s t u. (\<forall>x \<in> X. t x = u x) \<longrightarrow> A s t = A s u)"
definition boolean :: "('x, 'v) expr \<Rightarrow> bool" where "boolean e \<longleftrightarrow> (\<forall>s t. e s t \<in> range \<V>)"

lemma \<V>_istrue: "v \<in> range \<V> \<Longrightarrow> \<V> (istrue v) = v"
  by auto

lemma state_exprE:
  assumes "state_expr e" obtains f where "e = (\<lambda>s t. f s)"
proof
  show "e = (\<lambda>s t. e s undefined)" using assms by (auto simp: state_expr_def fun_eq_iff)
qed

theorem enabled_either: "enabled (either A B) = either (enabled A) (enabled B)"
  by (auto simp: expr_defs fun_eq_iff ex_disj_distrib)

theorem enabled_exists:
  assumes "state_expr S" shows "enabled (exists_in mem S A) = exists_in mem S (\<lambda>i. enabled (A i))"
proof -
  obtain f where S: "S = (\<lambda>s t. f s)" using assms by (rule state_exprE)
  have "(\<exists>u i. mem i (f s) \<and> istrue (A i s u)) \<longleftrightarrow> (\<exists>i. mem i (f s) \<and> (\<exists>u. istrue (A i s u)))" for s
    by blast
  then show ?thesis by (simp add: expr_defs S)
qed

theorem enabled_ifthen:
  assumes "state_expr p" shows "enabled (ifthen p A B) = ifthen p (enabled A) (enabled B)"
proof -
  obtain f where "p = (\<lambda>s t. f s)" using assms by (rule state_exprE)
  then show ?thesis by (auto simp: expr_defs fun_eq_iff)
qed

text \<open>No variable is primed in both \<open>A\<close> and \<open>B\<close>.\<close>

theorem enabled_both:
  assumes "primed X A" "primed Y B" "X \<inter> Y = {}"
  shows "enabled (both A B) = both (enabled A) (enabled B)"
proof (intro ext)
  fix s t
  have "\<exists>u. istrue (A s u) \<and> istrue (B s u)" if "istrue (A s u1)" "istrue (B s u2)" for u1 u2
  proof (intro exI conjI)
    let ?u = "\<lambda>x. if x \<in> X then u1 x else u2 x"
    have "A s ?u = A s u1" using assms(1) by (simp add: primed_def)
    then show "istrue (A s ?u)" using that by simp
    have "\<forall>y \<in> Y. ?u y = u2 y" using assms(3) by auto
    then have "B s ?u = B s u2" using assms(2) by (simp add: primed_def)
    then show "istrue (B s ?u)" using that by simp
  qed
  then have "(\<exists>u. istrue (A s u) \<and> istrue (B s u)) \<longleftrightarrow> (\<exists>u. istrue (A s u)) \<and> (\<exists>u. istrue (B s u))"
    by blast
  then show "enabled (both A B) s t = both (enabled A) (enabled B) s t" by (simp add: expr_defs)
qed

corollary enabled_state_conjunct:
  assumes "state_expr p" shows "enabled (both p A) = both (enabled p) (enabled A)"
proof (rule enabled_both)
  show "primed {} p" using assms by (simp add: state_expr_def primed_def)
  show "primed UNIV A" by (simp add: primed_def flip: fun_eq_iff)
qed simp

text \<open>A state-level expression: \<open>ENABLED p\<close> is \<open>p \<and> TRUE\<close>, and is \<open>p\<close> if \<open>p\<close> is Boolean.\<close>

theorem enabled_state:
  assumes "state_expr p"
  shows "enabled p = both p true" and "boolean p \<Longrightarrow> enabled p = p"
proof -
  obtain f where p: "p = (\<lambda>s t. f s)" using assms by (rule state_exprE)
  show "enabled p = both p true" by (simp add: expr_defs p)
  assume "boolean p"
  then have "f s \<in> range \<V>" for s by (simp add: boolean_def p)
  then show "enabled p = p" using \<V>_istrue by (simp add: enabled_def p)
qed

text \<open>The rule \<open>ENABLED p = p\<close> is wrong for any other \<open>p\<close>.\<close>

theorem enabled_state_needs_boolean:
  assumes "state_expr p" "\<not> boolean p" shows "enabled p \<noteq> p"
proof
  assume eq: "enabled p = p"
  from assms(2) obtain s t where "p s t \<notin> range \<V>" unfolding boolean_def by blast
  moreover have "enabled p s t \<in> range \<V>" unfolding enabled_def by (rule rangeI)
  ultimately show False unfolding eq by contradiction
qed

text \<open>
  \<open>ENABLED (x' = e)\<close> is \<open>TRUE\<close>, and \<open>ENABLED (x' \<in> S)\<close> is \<open>S \<noteq> {}\<close>: \<open>S\<close> has an element.
\<close>

theorem enabled_assignment:
  assumes "state_expr e" shows "enabled (\<lambda>s t. \<V> (t x = e s t)) = true"
proof -
  obtain f where e: "e = (\<lambda>s t. f s)" using assms by (rule state_exprE)
  have "\<exists>u. u x = f s" for s by (rule exI[of _ "\<lambda>_. f s"]) simp
  then show ?thesis by (simp add: expr_defs e)
qed

theorem enabled_member:
  assumes "state_expr S" shows "enabled (\<lambda>s t. \<V> (mem (t x) (S s t))) = (\<lambda>s t. \<V> (\<exists>i. mem i (S s t)))"
proof -
  obtain f where S: "S = (\<lambda>s t. f s)" using assms by (rule state_exprE)
  have "(\<exists>u. mem (u x) (f s)) \<longleftrightarrow> (\<exists>i. mem i (f s))" for s
    by (auto intro: exI[of _ "\<lambda>_. i" for i])
  then show ?thesis by (simp add: expr_defs S)
qed

text \<open>
  \<open>CASE\<close>: the value is that of \<^emph>\<open>some\<close> arm whose guard is true, the same choice for the same set of
  values.  \<open>OTHER -> e\<close> is written as a last arm, whose guard is true if no other guard is.  The rule needs
  that exactly one guard is true.
\<close>

definition case_of :: "(('x, 'v) expr \<times> ('x, 'v) expr) list \<Rightarrow> ('x, 'v) expr"
  where "case_of arms = (\<lambda>s t. SOME v. \<exists>(p, A) \<in> set arms. istrue (p s t) \<and> v = A s t)"

lemma case_of_unique:
  assumes "(p, A) \<in> set arms" "istrue (p s t)"
    and "\<And>q B. (q, B) \<in> set arms \<Longrightarrow> istrue (q s t) \<Longrightarrow> B = A"
  shows "case_of arms s t = A s t"
  unfolding case_of_def
proof (rule some_equality)
  show "\<exists>(p, B) \<in> set arms. istrue (p s t) \<and> A s t = B s t" using assms(1,2) by blast
next
  fix v assume "\<exists>(p, B) \<in> set arms. istrue (p s t) \<and> v = B s t"
  then obtain q B where "(q, B) \<in> set arms" "istrue (q s t)" "v = B s t" by blast
  then show "v = A s t" using assms(3) by blast
qed

theorem enabled_case:
  assumes guards: "\<And>p A. (p, A) \<in> set arms \<Longrightarrow> state_expr p"
    and one: "\<exists>!i. i < length arms \<and> istrue (fst (arms ! i) s t)"
  shows "enabled (case_of arms) s t = case_of (map (\<lambda>(p, A). (p, enabled A)) arms) s t"
proof -
  from one obtain i where i: "i < length arms" "istrue (fst (arms ! i) s t)"
    and unique: "\<And>j. j < length arms \<Longrightarrow> istrue (fst (arms ! j) s t) \<Longrightarrow> j = i" by blast
  obtain p A where pA: "arms ! i = (p, A)" by (cases "arms ! i")
  have p: "(p, A) \<in> set arms" using i(1) pA by (metis nth_mem)
  have g: "istrue (q s u) = istrue (q s t)" if "(q, B) \<in> set arms" for q B u
    using guards[OF that] by (metis state_expr_def)
  have B: "B = A" if B: "(q, B) \<in> set arms" "istrue (q s t)" for q B
  proof -
    from B(1) obtain j where j: "j < length arms" "arms ! j = (q, B)" by (metis in_set_conv_nth)
    then have "j = i" using B(2) by (intro unique) simp_all
    then show "B = A" using j(2) pA by simp
  qed
  have "case_of arms s u = A s u" for u
  proof (rule case_of_unique[OF p])
    show "istrue (p s u)" using g[OF p] i(2) pA by simp
    show "C = A" if "(q, C) \<in> set arms" "istrue (q s u)" for q C
      by (rule B[OF that(1)]) (use that(2) g[OF that(1), of u] in blast)
  qed
  then have "enabled (case_of arms) s t = enabled A s t" by (simp add: enabled_def)
  also have "\<dots> = case_of (map (\<lambda>(p, A). (p, enabled A)) arms) s t"
  proof (rule case_of_unique[of p, symmetric])
    show "(p, enabled A) \<in> set (map (\<lambda>(p, A). (p, enabled A)) arms)" using p by force
    show "istrue (p s t)" using i(2) pA by simp
    fix q E assume "(q, E) \<in> set (map (\<lambda>(p, A). (p, enabled A)) arms)" "istrue (q s t)"
    then obtain C where C: "(q, C) \<in> set arms" "E = enabled C" by auto
    then have "C = A" using B \<open>istrue (q s t)\<close> by blast
    then show "E = enabled A" using C(2) by simp
  qed
  finally show ?thesis .
qed

text \<open>
  Without this condition the two sides can differ: in \<open>CASE TRUE -> x' = 0 \<box> TRUE -> x' \<noteq> 0\<close> each
  arm is enabled, but if \<open>CASE\<close> chooses \<open>FALSE\<close> among \<open>TRUE\<close> and \<open>FALSE\<close>, it is never true.
\<close>

theorem enabled_case_needs_condition:
  fixes a b :: 'v
  assumes two: "a \<noteq> b" and choice: "(SOME v. v = \<V> True \<or> v = \<V> False) = \<V> False"
  defines "arms \<equiv> [(\<lambda>s t. \<V> True, \<lambda>s t. \<V> (t () = a)), (\<lambda>s t. \<V> True, \<lambda>s t. \<V> (t () \<noteq> a))]"
  shows "\<not> istrue (enabled (case_of arms) s t)"
    and "istrue (case_of (map (\<lambda>(p, A). (p, enabled A)) arms) s t)"
proof -
  have "case_of arms s u = \<V> False" for s u
  proof -
    have "(\<exists>(p, A) \<in> set arms. istrue (p s u) \<and> v = A s u) \<longleftrightarrow> v = \<V> True \<or> v = \<V> False" for v
      by (cases "u () = a") (auto simp: arms_def)
    then show ?thesis unfolding case_of_def using choice by simp
  qed
  then show "\<not> istrue (enabled (case_of arms) s t)" by (simp add: enabled_def)
  have 1: "\<exists>u :: unit \<Rightarrow> 'v. u () = a" by (rule exI[of _ "\<lambda>_. a"]) simp
  have 2: "\<exists>u :: unit \<Rightarrow> 'v. u () \<noteq> a" by (rule exI[of _ "\<lambda>_. b"]) (use two in simp)
  have "case_of (map (\<lambda>(p, A). (p, enabled A)) arms) s t = \<V> True"
    unfolding case_of_def by (rule some_equality) (use 1 2 in \<open>auto simp: arms_def enabled_def\<close>)
  then show "istrue (case_of (map (\<lambda>(p, A). (p, enabled A)) arms) s t)" by simp
qed

end

end
