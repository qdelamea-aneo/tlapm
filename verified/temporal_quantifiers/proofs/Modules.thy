(*  Title:   Modules.thy
    Content: modules as sequences of units, their obligations, and the soundness theorem
*)

section \<open>Modules\<close>

theory Modules
  imports Proof_Trees
begin

text \<open>
  The units of a module after the elaboration, that is, without \<open>EXTENDS\<close> and \<open>INSTANCE\<close>
  (\<open>M_gen.generate\<close>, \<open>M_t.hyps_of_modunit\<close>).

  \<^item> \<open>Declare k\<close>: \<open>CONSTANT\<close> or \<open>VARIABLE\<close>.
  \<^item> \<open>Axiom b F\<close>: \<open>ASSUME\<close> or \<open>AXIOM\<close>; \<open>b\<close> says that it has a name.
  \<^item> \<open>Theorem b A s p\<close>: \<open>THEOREM A\<close> with the proof \<open>p\<close>; \<open>s\<close> is the time computed for its statement.
  \<^item> \<open>Module_Use c\<close>, \<open>Module_Show_Hide f\<close>: \<open>USE\<close> and \<open>HIDE\<close> outside proofs.
  \<^item> \<open>Submodule us\<close>: a nested module.  Its facts are not visible after it.
\<close>

datatype ('k, 'd) module_unit =
    Declare 'k
  | Definition "'d list \<Rightarrow> bool"
  | Axiom bool "'d list \<Rightarrow> bool"
  | Theorem bool "('k, 'd) assertion" time "('k, 'd) proof_tree"
  | Module_Use "'d citation"
  | Module_Show_Hide "nat \<Rightarrow> bool \<Rightarrow> bool"
  | Submodule "('k, 'd) module_unit list"

context denotations
begin

definition name_if :: "bool \<Rightarrow> purpose \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> ('k, 'd) ctx" where
  "name_if b p F = (if b then [Defn p F] else [])"

text \<open>The context in which the proof of a theorem starts, and its time.\<close>

fun theorem_scope ::
    "('k, 'd) ctx \<Rightarrow> bool \<Rightarrow> time \<Rightarrow> ('k, 'd) assertion \<Rightarrow> ('k, 'd) ctx \<times> ('d list \<Rightarrow> bool) \<times> time" where
  "theorem_scope \<Gamma> b s (Assertion \<Delta> C) =
     (let \<Gamma>' = hyps_of True \<Delta> @ name_if b (Theorem_Name s) (Sequent \<Delta> C) @ \<Gamma>
      in (\<Gamma>', C, check_time_change \<Gamma>' Always))"

fun after :: "('k, 'd) ctx \<Rightarrow> ('k, 'd) module_unit \<Rightarrow> ('k, 'd) ctx" where
  "after \<Gamma> (Declare k) = Decl k None # \<Gamma>"
| "after \<Gamma> (Definition F) = Defn User F # \<Gamma>"
| "after \<Gamma> (Axiom b F) = Fact Module_Axiom False Always b F # name_if b User F @ \<Gamma>"
| "after \<Gamma> (Theorem b A s p) =
     Fact Proved False Always b (formula A) # name_if b (Theorem_Name s) (formula A) @ \<Gamma>"
| "after \<Gamma> (Module_Use c) = use_fact \<Gamma> c Always"
| "after \<Gamma> (Module_Show_Hide f) = change_usable f \<Gamma>"
| "after \<Gamma> (Submodule us) = \<Gamma>"

fun module_obligations :: "('k, 'd) ctx \<Rightarrow> ('k, 'd) module_unit list \<Rightarrow> ('k, 'd) obligation set" where
  "module_obligations \<Gamma> [] = {}"
| "module_obligations \<Gamma> (Theorem b A s p # us) =
     (case theorem_scope \<Gamma> b s A of (\<Gamma>', C, t) \<Rightarrow> obligations \<Gamma>' C t p) \<union>
     module_obligations (after \<Gamma> (Theorem b A s p)) us"
| "module_obligations \<Gamma> (Module_Use c # us) =
     {(\<Gamma>, cited \<Gamma> c)} \<union> module_obligations (after \<Gamma> (Module_Use c)) us"
| "module_obligations \<Gamma> (Submodule us' # us) = module_obligations \<Gamma> us' \<union> module_obligations \<Gamma> us"
| "module_obligations \<Gamma> (u # us) = module_obligations (after \<Gamma> u) us"

text \<open>The theorems of a module, each with its context.\<close>

fun theorems :: "('k, 'd) ctx \<Rightarrow> ('k, 'd) module_unit list \<Rightarrow> (('k, 'd) ctx \<times> ('d list \<Rightarrow> bool)) set" where
  "theorems \<Gamma> [] = {}"
| "theorems \<Gamma> (Theorem b A s p # us) =
     {(\<Gamma>, formula A)} \<union> theorems (after \<Gamma> (Theorem b A s p)) us"
| "theorems \<Gamma> (Submodule us' # us) = theorems \<Gamma> us' \<union> theorems \<Gamma> us"
| "theorems \<Gamma> (u # us) = theorems (after \<Gamma> u) us"

text \<open>The conditions on the module: axioms are constant, and the computed times are right.\<close>

fun well_formed :: "('k, 'd) module_unit list \<Rightarrow> bool" where
  "well_formed [] = True"
| "well_formed (Axiom b F # us) \<longleftrightarrow> rigid F \<and> well_formed us"
| "well_formed (Theorem b A s p # us) \<longleftrightarrow>
     assertion_timed A \<and> timed s (formula A) \<and> well_timed p \<and> well_formed us"
| "well_formed (Submodule us' # us) \<longleftrightarrow> well_formed us' \<and> well_formed us"
| "well_formed (u # us) = well_formed us"

lemma scope_Always:
  assumes "right \<Gamma>" and "\<forall>h \<in> set \<Gamma>. keeps_always h" shows "scope \<Gamma> Always"
  using scope_append[of "[]" Always \<Gamma>] assms by (simp add: scope_def check_time_change_def)

lemma theorem_ok:
  assumes \<Gamma>: "right \<Gamma>" and A: "assertion_timed A" "timed s (formula A)"
    and p: "theorem_scope \<Gamma> b s A = (\<Gamma>', C, t)"
  shows "right \<Gamma>'" and "scope \<Gamma>' t"
    and "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow> (\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>)"
proof -
  obtain \<Delta> C' where A': "A = Assertion \<Delta> C'" by (cases A)
  have p': "C = C'" "\<Gamma>' = hyps_of True \<Delta> @ name_if b (Theorem_Name s) (formula A) @ \<Gamma>"
      "t = check_time_change \<Gamma>' Always"
    using p by (auto simp: A' Let_def)
  have "right (name_if b (Theorem_Name s) (formula A) @ \<Gamma>)"
    using \<Gamma> A(2) by (auto simp: name_if_def timed_def)
  then show \<Gamma>': "right \<Gamma>'" unfolding p'(2) by (rule right_hyps_of) (use A(1) A' in simp)
  have "scope [] Always" by (simp add: scope_def)
  from scope_append[OF this, of \<Gamma>'] \<Gamma>' show "scope \<Gamma>' t" by (simp add: p'(3))
  have "sat given (name_if b (Theorem_Name s) (formula A) @ \<Gamma>) \<rho> = sat given \<Gamma> \<rho>" for \<rho>
    by (simp add: name_if_def)
  then show "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow> (\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>)"
    by (simp add: p'(1,2) Sequent_iff A')
qed

lemma module_enough:
  assumes "right \<Gamma>" "scope \<Gamma> Always" "well_formed us"
    and "\<And>\<Delta> H. (\<Delta>, H) \<in> module_obligations \<Gamma> us \<Longrightarrow> accepted \<Delta> H"
  shows "(\<forall>(\<Delta>, T) \<in> theorems \<Gamma> us. \<forall>\<rho>. sat given \<Delta> \<rho> \<longrightarrow> T \<rho>) \<and>
    (\<forall>(\<Delta>, H) \<in> module_obligations \<Gamma> us. right \<Delta>)"
  using assms
proof (induction \<Gamma> us rule: module_obligations.induct)
  case (2 \<Gamma> b A s p us)
  obtain \<Gamma>' C t where ts: "theorem_scope \<Gamma> b s A = (\<Gamma>', C, t)" by (cases "theorem_scope \<Gamma> b s A")
  have wf: "assertion_timed A" "timed s (formula A)" "well_timed p" "well_formed us"
    using "2.prems"(3) by auto
  note ok = theorem_ok[OF "2.prems"(1) wf(1,2) ts]
  have acc: "\<forall>(\<Delta>, H) \<in> obligations \<Gamma>' C t p. accepted \<Delta> H" using "2.prems"(4) by (auto simp: ts)
  note proof_sound = proof_sound[OF ok(1,2) wf(3) acc]
  have A: "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>" using ok(3) proof_sound(1) by blast
  let ?\<Gamma> = "after \<Gamma> (Theorem b A s p)"
  have sat: "sat given ?\<Gamma> \<rho> = sat given \<Gamma> \<rho>" for \<rho> by (simp add: name_if_def)
  have "right ?\<Gamma>"
    using "2.prems"(1) A scope_necessitation[OF "2.prems"(2) A] wf(2)
    by (auto simp: name_if_def timed_def)
  moreover have "scope ?\<Gamma> Always" using "2.prems"(2) unfolding scope_def sat .
  ultimately have "(\<forall>(\<Delta>, T) \<in> theorems ?\<Gamma> us. \<forall>\<rho>. sat given \<Delta> \<rho> \<longrightarrow> T \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> module_obligations ?\<Gamma> us. right \<Delta>)"
    by (rule "2.IH") (use "2.prems"(4) wf(4) in auto)
  then show ?case using A proof_sound(2) by (auto simp: ts)
next
  case (3 \<Gamma> c us)
  have c: "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> cited \<Gamma> c \<rho>"
    using "3.prems"(1) "3.prems"(4)[of \<Gamma> "cited \<Gamma> c"] by (auto simp: accepted_def)
  note ok = use_fact_ok[OF "3.prems"(1,2) c]
  have "(\<forall>(\<Delta>, T) \<in> theorems (after \<Gamma> (Module_Use c)) us. \<forall>\<rho>. sat given \<Delta> \<rho> \<longrightarrow> T \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> module_obligations (after \<Gamma> (Module_Use c)) us. right \<Delta>)"
    by (rule "3.IH") (use "3.prems" ok(1,2) in auto)
  then show ?case using "3.prems"(1) by auto
next
  case (4 \<Gamma> us' us)
  have "(\<forall>(\<Delta>, T) \<in> theorems \<Gamma> us'. \<forall>\<rho>. sat given \<Delta> \<rho> \<longrightarrow> T \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> module_obligations \<Gamma> us'. right \<Delta>)"
    by (rule "4.IH"(1)) (use "4.prems" in auto)
  moreover have "(\<forall>(\<Delta>, T) \<in> theorems \<Gamma> us. \<forall>\<rho>. sat given \<Delta> \<rho> \<longrightarrow> T \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> module_obligations \<Gamma> us. right \<Delta>)"
    by (rule "4.IH"(2)) (use "4.prems" in auto)
  ultimately show ?case by auto
next
  case ("5_1" \<Gamma> k us)
  have "scope (Decl k None # \<Gamma>) Always"
    using "5_1.prems"(2) by (auto simp: scope_def later_den split: list.splits)
  with "5_1" show ?case by simp
next
  case ("5_2" \<Gamma> F us)
  then show ?case by (simp add: scope_def)
next
  case ("5_3" \<Gamma> b F us)
  have F: "rigid F" using "5_3.prems"(3) by simp
  have "right (after \<Gamma> (Axiom b F))" using "5_3.prems"(1) F by (simp add: name_if_def)
  moreover have "scope (after \<Gamma> (Axiom b F)) Always"
    using "5_3.prems"(2) rigid_closed[OF F] by (auto simp: scope_def name_if_def closed_def)
  ultimately show ?case using "5_3" by simp
next
  case ("5_4" \<Gamma> f us)
  have "scope (change_usable f \<Gamma>) Always" using "5_4.prems"(2) by (simp add: scope_def change_usable_sat)
  with "5_4" change_usable_ok[OF "5_4.prems"(1)] show ?case by simp
qed simp

text \<open>
  \<^bold>\<open>The theorem on modules.\<close>  If every generated obligation is accepted, then every theorem of the
  module holds for all constants that satisfy the axioms and for all behaviors.  Moreover, in every
  obligation the marks are right.
\<close>

theorem module_sound:
  assumes "well_formed us" and "\<forall>(\<Delta>, H) \<in> module_obligations [] us. accepted \<Delta> H"
  shows "(\<Gamma>, T) \<in> theorems [] us \<Longrightarrow> sat given \<Gamma> \<rho> \<Longrightarrow> T \<rho>"
    and "(\<Delta>, H) \<in> module_obligations [] us \<Longrightarrow> right \<Delta>"
proof -
  have "right []" "scope [] Always" by (simp_all add: scope_def)
  from module_enough[OF this assms(1)] assms(2)
  have *: "(\<forall>(\<Delta>, T) \<in> theorems [] us. \<forall>\<rho>. sat given \<Delta> \<rho> \<longrightarrow> T \<rho>) \<and>
    (\<forall>(\<Delta>, H) \<in> module_obligations [] us. right \<Delta>)" by blast
  show "(\<Gamma>, T) \<in> theorems [] us \<Longrightarrow> sat given \<Gamma> \<rho> \<Longrightarrow> T \<rho>"
    and "(\<Delta>, H) \<in> module_obligations [] us \<Longrightarrow> right \<Delta>" using * by blast+
qed

end

end
