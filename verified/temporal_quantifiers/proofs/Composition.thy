(*  Title:   Composition.thy
    Content: laws and rules for the composition of actions, A \cdot B
*)

section \<open>The operator \<open>\<cdot>\<close>\<close>

theory Composition
  imports Enabled_Rules TLA_EE.Formulas
begin

text \<open>
  \<open>A \<cdot> B\<close> is written \<open>Compose A B\<close>: a step from \<open>s\<close> to \<open>t\<close> through some state \<open>u\<close>.  Its definition is what the pragma
  \<open>ExpandCdot\<close> writes.  tlapm has no other rule for this operator; the laws below are candidates for theorems
  of a library.
\<close>

subsection \<open>Laws\<close>

context
  fixes A B C :: "('x, 'v) action" and P :: "('x, 'v, bool) statefun" and v :: "('x, 'v, 'a) statefun"
begin

theorem cdot_assoc: "Compose (Compose A B) C = Compose A (Compose B C)"
  by (auto simp: Compose_def fun_eq_iff)

theorem cdot_disj:
  "Compose (\<lambda>s t. A s t \<or> B s t) C = (\<lambda>s t. Compose A C s t \<or> Compose B C s t)"
  "Compose C (\<lambda>s t. A s t \<or> B s t) = (\<lambda>s t. Compose C A s t \<or> Compose C B s t)"
  by (auto simp: Compose_def fun_eq_iff)

text \<open>A condition on the first state, or on the last one, can be moved out.\<close>

theorem cdot_state:
  "Compose (\<lambda>s t. P s \<and> A s t) B = (\<lambda>s t. P s \<and> Compose A B s t)"
  "Compose A (\<lambda>s t. B s t \<and> P t) = (\<lambda>s t. Compose A B s t \<and> P t)"
  "Compose (\<lambda>s t. A s t \<and> P t) B = Compose A (\<lambda>s t. P s \<and> B s t)"
  by (auto simp: Compose_def fun_eq_iff)

theorem cdot_enabled: "ENABLED (Compose A B) = ENABLED (\<lambda>s t. A s t \<and> ENABLED B t)"
  by (auto simp: Compose_def ENABLED_def fun_eq_iff)

theorem cdot_mono:
  assumes "\<And>s t. A s t \<Longrightarrow> A' s t" "\<And>s t. B s t \<Longrightarrow> B' s t"
  shows "Compose A B s t \<Longrightarrow> Compose A' B' s t"
  using assms unfolding Compose_def by blast

text \<open>An invariant is kept by the composition if both actions keep it.\<close>

theorem cdot_invariant:
  assumes "\<And>s t. P s \<Longrightarrow> A s t \<Longrightarrow> P t" "\<And>s t. P s \<Longrightarrow> B s t \<Longrightarrow> P t"
  shows "P s \<Longrightarrow> Compose A B s t \<Longrightarrow> P t"
  using assms unfolding Compose_def by blast

end

text \<open>\<open>[A]\<^sub>v \<cdot> [B]\<^sub>v\<close> contains the steps of \<open>A\<close>, of \<open>B\<close>, and those that leave the whole state unchanged.\<close>

theorem cdot_square:
  "A s t \<or> B s t \<or> s = t \<Longrightarrow> Compose (square A v) (square B v) s t"
  by (auto simp: Compose_def square_def)


subsection \<open>The proof rule\<close>

text \<open>
  From \<open>A \<Rightarrow> A'\<close> and \<open>B \<Rightarrow> B'\<close> infer \<open>A \<cdot> B \<Rightarrow> A' \<cdot> B'\<close>.  \<open>A\<close> is used from the current state to an arbitrary state, and
  \<open>B\<close> from there.  So the first premise allows assumptions of level at most 1, as \<open>ENABLEDrules\<close> does.
  The second premise is about another current state: it allows assumptions of level 0 only.

  \<open>middle \<rho>\<close> contains the pairs of environments that describe the two steps.
\<close>

context denotations_now
begin

definition Cdot where "Cdot middle A B \<rho> \<longleftrightarrow> (\<exists>(\<rho>\<^sub>1, \<rho>\<^sub>2) \<in> middle \<rho>. A \<rho>\<^sub>1 \<and> B \<rho>\<^sub>2)"

fun assumption_constant :: "('k, 'd) hyp \<Rightarrow> bool" where
  "assumption_constant (Fact r v t b F) = (derived r \<or> rigid F)"
| "assumption_constant (Decl k (Some (v, F))) = rigid F"
| "assumption_constant h = True"

lemma given_constant:
  assumes "\<forall>h \<in> set \<Gamma>. assumption_constant h" "right \<Gamma>" "Rigid_eq \<rho> \<rho>'"
    and fits: "sat (\<lambda>_ _. True) \<Gamma> \<rho>'" and "sat given \<Gamma> \<rho>"
  shows "sat given \<Gamma> \<rho>'"
  using assms
proof (induction \<Gamma> arbitrary: \<rho> \<rho>')
  case (Cons h \<Gamma>)
  show ?case
  proof (cases h)
    case (Decl k D)
    then show ?thesis
      using Cons.prems Cons.IH
      by (cases D) (auto simp: Rigid_eq_def rigid_def split: list.splits, blast)
  next
    case (Defn p F)
    then show ?thesis using Cons.prems Cons.IH by auto
  next
    case (Fact r v t b F)
    have "r \<noteq> Proved \<Longrightarrow> F \<rho>'"
      using Cons.prems unfolding Fact by (cases r) (auto simp: derived_def rigid_def)
    then show ?thesis using Cons.prems Cons.IH by (auto simp: Fact)
  qed
qed simp

theorem cdot_rule:
  assumes first: "\<And>\<rho> \<rho>\<^sub>1 \<rho>\<^sub>2. (\<rho>\<^sub>1, \<rho>\<^sub>2) \<in> middle \<rho> \<Longrightarrow> Now_eq \<rho> \<rho>\<^sub>1"
    and second: "\<And>\<rho> \<rho>\<^sub>1 \<rho>\<^sub>2. (\<rho>\<^sub>1, \<rho>\<^sub>2) \<in> middle \<rho> \<Longrightarrow> sat (\<lambda>_ _. True) \<Gamma> \<rho> \<Longrightarrow>
          Rigid_eq \<rho> \<rho>\<^sub>2 \<and> sat (\<lambda>_ _. True) \<Gamma> \<rho>\<^sub>2"
    and state: "holds_for_every_next_state \<Gamma>"
    and const: "B = B' \<or> (\<forall>h \<in> set \<Gamma>. assumption_constant h)"
    and prem: "accepted \<Gamma> (\<lambda>\<rho>. A \<rho> \<longrightarrow> A' \<rho>)" "accepted \<Gamma> (\<lambda>\<rho>. B \<rho> \<longrightarrow> B' \<rho>)"
  shows "accepted \<Gamma> (\<lambda>\<rho>. Cdot middle A B \<rho> \<longrightarrow> Cdot middle A' B' \<rho>)"
  unfolding accepted_def
proof (intro impI allI)
  fix \<rho> assume r: "right \<Gamma>" and g: "sat given \<Gamma> \<rho>" and "Cdot middle A B \<rho>"
  then obtain \<rho>\<^sub>1 \<rho>\<^sub>2 where m: "(\<rho>\<^sub>1, \<rho>\<^sub>2) \<in> middle \<rho>" and A: "A \<rho>\<^sub>1" and B: "B \<rho>\<^sub>2" by (auto simp: Cdot_def)
  have "sat given \<Gamma> \<rho>\<^sub>1" by (rule given_next_state[OF state r first[OF m] g])
  then have "A' \<rho>\<^sub>1" using prem(1) r A by (simp add: accepted_def)
  moreover have "B' \<rho>\<^sub>2"
  proof (cases "B = B'")
    case False
    have "sat (\<lambda>_ _. True) \<Gamma> \<rho>" using g by (rule sat_mono) simp
    note s = second[OF m this]
    have "sat given \<Gamma> \<rho>\<^sub>2"
      using given_constant[OF _ r _ _ g] s const False by blast
    then show ?thesis using prem(2) r B by (simp add: accepted_def)
  qed (use B in simp)
  ultimately show "Cdot middle A' B' \<rho>" using m by (auto simp: Cdot_def)
qed

end

end
