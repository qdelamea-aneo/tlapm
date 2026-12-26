(*  Title:   Enabled_Rules.thy
    Content: the pragma ENABLEDrules: from A => B infer ENABLED A => ENABLED B, under the condition
             Expr.Enabled_rules.holds_for_every_next_state
*)

section \<open>The rules for \<open>ENABLED\<close>\<close>

theory Enabled_Rules
  imports Modules
begin

text \<open>
  \<open>now_eq d e\<close>: the denotations \<open>d\<close> and \<open>e\<close> agree on the current state.  They are equal, except that
  the later values of a variable may differ.
\<close>

locale denotations_now = denotations den later rigid_eq
  for den :: "'k \<Rightarrow> 'd set" and later :: "nat \<Rightarrow> 'd \<Rightarrow> 'd" and rigid_eq :: "'d \<Rightarrow> 'd \<Rightarrow> bool" +
  fixes now_eq :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes now_den: "now_eq d e \<Longrightarrow> d \<in> den k \<Longrightarrow> e \<in> den k"
    and now_rigid: "now_eq d e \<Longrightarrow> rigid_eq d e"
begin

definition Now_eq :: "'d list \<Rightarrow> 'd list \<Rightarrow> bool" where "Now_eq = list_all2 now_eq"

text \<open>A formula of level at most 1 depends on the current state only.\<close>

definition state_level :: "('d list \<Rightarrow> bool) \<Rightarrow> bool"
  where "state_level F \<longleftrightarrow> (\<forall>\<rho> \<rho>'. Now_eq \<rho> \<rho>' \<longrightarrow> F \<rho> = F \<rho>')"

text \<open>
  \<open>Enabled next A\<close>: some environment in \<open>next \<rho>\<close> satisfies \<open>A\<close>.  For the intended reading, \<open>next \<rho>\<close>
  contains the environments that begin with the current state of \<open>\<rho>\<close>, followed by any state.
\<close>

definition Enabled :: "('d list \<Rightarrow> 'd list set) \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> 'd list \<Rightarrow> bool"
  where "Enabled next A \<rho> \<longleftrightarrow> (\<exists>\<rho>' \<in> next \<rho>. A \<rho>')"

text \<open>
  \<open>holds_for_every_next_state\<close>: every assumption of the context, usable or hidden, and every domain, has
  level at most 1.  Facts that are marked \<open>derived\<close> are not restricted.
\<close>

fun assumption_state_level :: "('k, 'd) hyp \<Rightarrow> bool" where
  "assumption_state_level (Fact r v t b F) = (derived r \<or> state_level F)"
| "assumption_state_level (Decl k (Some (v, F))) = state_level F"
| "assumption_state_level h = True"

definition holds_for_every_next_state :: "('k, 'd) ctx \<Rightarrow> bool"
  where "holds_for_every_next_state \<Gamma> \<longleftrightarrow> (\<forall>h \<in> set \<Gamma>. assumption_state_level h)"

lemma given_next_state:
  assumes "holds_for_every_next_state \<Gamma>" "right \<Gamma>" "Now_eq \<rho> \<rho>'" "sat given \<Gamma> \<rho>"
  shows "sat given \<Gamma> \<rho>'"
  using assms
proof (induction \<Gamma> arbitrary: \<rho> \<rho>')
  case Nil then show ?case by (simp add: Now_eq_def)
next
  case (Cons h \<Gamma>)
  have \<Gamma>: "holds_for_every_next_state \<Gamma>" "assumption_state_level h"
    using Cons.prems(1) by (auto simp: holds_for_every_next_state_def)
  show ?case
  proof (cases h)
    case (Decl k D)
    then obtain d \<rho>1 where \<rho>: "\<rho> = d # \<rho>1" "d \<in> den k" "domain (Decl k D) \<rho>" "sat given \<Gamma> \<rho>1"
      using Cons.prems(4) by (auto split: list.splits)
    from \<rho>(1) Cons.prems(3) obtain d' \<rho>1' where \<rho>': "\<rho>' = d' # \<rho>1'" "now_eq d d'" "Now_eq \<rho>1 \<rho>1'"
      by (auto simp: Now_eq_def list_all2_Cons1)
    have "domain (Decl k D) \<rho>'"
    proof (cases D)
      case (Some vF)
      then show ?thesis using \<rho>(3) \<Gamma>(2) Cons.prems(3) by (cases vF) (auto simp: Decl state_level_def)
    qed simp
    then show ?thesis
      using Cons.IH[OF \<Gamma>(1) _ \<rho>'(3) \<rho>(4)] Cons.prems(2) \<rho>(2) \<rho>'(1,2) now_den by (auto simp: Decl)
  next
    case (Defn p F)
    then show ?thesis using Cons.IH[OF \<Gamma>(1)] Cons.prems by auto
  next
    case (Fact r v t b F)
    have r: "Rigid_eq \<rho> \<rho>'"
      using Cons.prems(3) by (auto simp: Now_eq_def Rigid_eq_def now_rigid elim: list_all2_mono)
    have "r \<noteq> Proved \<Longrightarrow> F \<rho>'"
      using r \<Gamma>(2) Cons.prems(2-4) unfolding Fact
      by (cases r) (auto simp: derived_def state_level_def rigid_def)
    then show ?thesis using Cons.IH[OF \<Gamma>(1)] Cons.prems by (auto simp: Fact)
  qed
qed

text \<open>
  The premise is the obligation in the \<^emph>\<open>same\<close> context.  It is about the current behavior; the condition
  makes it true for every next state.
\<close>

theorem ENABLEDrules:
  assumes condition: "holds_for_every_next_state \<Gamma>"
    and "next": "\<And>\<rho> \<rho>'. \<rho>' \<in> next \<rho> \<Longrightarrow> Now_eq \<rho> \<rho>'"
  shows "accepted \<Gamma> (\<lambda>\<rho>. A \<rho> \<longrightarrow> B \<rho>) \<Longrightarrow> accepted \<Gamma> (\<lambda>\<rho>. Enabled next A \<rho> \<longrightarrow> Enabled next B \<rho>)"
    and "accepted \<Gamma> (\<lambda>\<rho>. A \<rho> \<longleftrightarrow> B \<rho>) \<Longrightarrow> accepted \<Gamma> (\<lambda>\<rho>. Enabled next A \<rho> \<longleftrightarrow> Enabled next B \<rho>)"
  using given_next_state[OF condition _ "next"] unfolding accepted_def Enabled_def by blast+

text \<open>
  The condition is necessary.  With the assumption \<open>x' = 0\<close>, the premise \<open>x' = 1 \<Rightarrow> FALSE\<close> holds, but
  \<open>ENABLED (x' = 1) \<Rightarrow> ENABLED FALSE\<close> does not.  Here a denotation is the sequence of the values of one variable.
\<close>

end

interpretation one_variable: denotations_now "\<lambda>_ :: unit. UNIV :: (nat \<Rightarrow> nat) set" "\<lambda>n s i. s (n + i)"
    "\<lambda>_ _. True" "\<lambda>s s'. s 0 = s' 0"
  by unfold_locales simp_all

theorem ENABLEDrules_needs_condition:
  defines "\<Gamma> \<equiv> [Fact Assumption True Now False (\<lambda>\<rho>. (\<rho> ! 0) 1 = 0), Decl () None]"
    and "next \<equiv> \<lambda>\<rho> :: (nat \<Rightarrow> nat) list. {\<rho>'. one_variable.Now_eq \<rho> \<rho>'}"
  shows "one_variable.accepted \<Gamma> (\<lambda>\<rho>. (\<rho> ! 0) 1 = 1 \<longrightarrow> False)"
    and "\<not> one_variable.accepted \<Gamma> (\<lambda>\<rho>. one_variable.Enabled next (\<lambda>\<rho>. (\<rho> ! 0) 1 = 1) \<rho> \<longrightarrow>
           one_variable.Enabled next (\<lambda>_. False) \<rho>)"
proof -
  show "one_variable.accepted \<Gamma> (\<lambda>\<rho>. (\<rho> ! 0) 1 = 1 \<longrightarrow> False)"
    by (simp add: one_variable.accepted_def \<Gamma>_def)
  let ?\<rho> = "[\<lambda>_. 0] :: (nat \<Rightarrow> nat) list" and ?\<rho>' = "[\<lambda>i. if i = 1 then 1 else 0] :: (nat \<Rightarrow> nat) list"
  have "one_variable.right \<Gamma>" "one_variable.sat one_variable.given \<Gamma> ?\<rho>" "?\<rho>' \<in> next ?\<rho>"
    by (simp_all add: \<Gamma>_def next_def one_variable.Now_eq_def)
  moreover have "(?\<rho>' ! 0) 1 = 1" by simp
  ultimately show "\<not> one_variable.accepted \<Gamma> (\<lambda>\<rho>. one_variable.Enabled next (\<lambda>\<rho>. (\<rho> ! 0) 1 = 1) \<rho> \<longrightarrow>
           one_variable.Enabled next (\<lambda>_. False) \<rho>)"
    unfolding one_variable.accepted_def one_variable.Enabled_def by blast
qed

end
