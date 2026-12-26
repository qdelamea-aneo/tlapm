(*  Title:   Contexts.thy
    Content: contexts of proof obligations: declarations, assumptions, proved facts, their marks
             and times; what it means that a mark is right
*)

section \<open>Contexts and marks\<close>

theory Contexts
  imports Main
begin

subsection \<open>Declarations and formulas\<close>

text \<open>
  A context declares constants, variables and parameters (\<open>NEW CONSTANT\<close>, \<open>NEW VARIABLE\<close>,
  \<open>NEW STATE\<close>, \dots).  An \<^emph>\<open>environment\<close> gives a denotation to each of them.  The denotation of a
  variable is the sequence of its values, so an environment contains the behavior.

  Contexts and environments are lists with the \<^emph>\<open>newest\<close> element first, as in the indices of tlapm.
  A formula in the scope of \<open>n\<close> declarations is a predicate on environments of length \<open>n\<close>.  To
  use it after a new declaration is to evaluate it in the tail of the environment: this is the
  \<open>shift\<close> of tlapm.

  \<open>den k\<close> is the set of denotations that a declaration of kind \<open>k\<close> allows.  \<open>later n d\<close> is
  the denotation \<open>d\<close> seen \<open>n\<close> steps later.  \<open>rigid_eq d e\<close> says that \<open>d\<close> and \<open>e\<close> may differ only in
  the values of a variable.  Theory \<open>Instance\<close> gives the intended denotations.
\<close>

locale denotations =
  fixes den :: "'k \<Rightarrow> 'd set"
    and later :: "nat \<Rightarrow> 'd \<Rightarrow> 'd"
    and rigid_eq :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes later_den: "d \<in> den k \<Longrightarrow> later n d \<in> den k"
    and later_rigid: "rigid_eq d (later n d)"
begin

abbreviation Later :: "nat \<Rightarrow> 'd list \<Rightarrow> 'd list" where "Later n \<equiv> map (later n)"

definition Rigid_eq :: "'d list \<Rightarrow> 'd list \<Rightarrow> bool" where "Rigid_eq = list_all2 rigid_eq"

lemma Later_rigid: "Rigid_eq \<rho> (Later n \<rho>)"
  by (simp add: Rigid_eq_def list_all2_conv_all_nth later_rigid)

text \<open>
  \<open>closed F\<close>: if \<open>F\<close> holds now, it holds at every later time.  For such a formula \<open>F\<close> and \<open>\<box>F\<close> are the same.
  \<open>rigid F\<close>: the truth of \<open>F\<close> does not depend on the variables.
\<close>

definition closed :: "('d list \<Rightarrow> bool) \<Rightarrow> bool"
  where "closed F \<longleftrightarrow> (\<forall>\<rho> n. F \<rho> \<longrightarrow> F (Later n \<rho>))"

definition rigid :: "('d list \<Rightarrow> bool) \<Rightarrow> bool"
  where "rigid F \<longleftrightarrow> (\<forall>\<rho> \<rho>'. Rigid_eq \<rho> \<rho>' \<longrightarrow> F \<rho> = F \<rho>')"

lemma rigid_closed: "rigid F \<Longrightarrow> closed F"
  using Later_rigid by (auto simp: rigid_def closed_def)

end


subsection \<open>Hypotheses\<close>

text \<open>
  The time of a fact.  \<open>Always\<close> means for the PTL backend that it may read the fact \<open>F\<close> as \<open>\<box>F\<close>.
\<close>

datatype time = Now | Always

text \<open>
  The origin of a fact.  tlapm keeps one bit, the property \<open>Expr.Provenance.derived\<close>: it is absent for
  \<open>Assumption\<close>, and present for \<open>Module_Axiom\<close> (an \<open>ASSUME\<close> or \<open>AXIOM\<close> of a module) and for \<open>Proved\<close>.
\<close>

datatype origin = Assumption | Module_Axiom | Proved

definition derived :: "origin \<Rightarrow> bool" where "derived r \<longleftrightarrow> r \<noteq> Assumption"

text \<open>
  What a definition is for: written by the user; the name of a step; the name of a step inside the
  proof of that step, where it stands for the conjunction of the assumptions of the step; the name
  of a theorem, with the time that \<open>Expr.Temporal_props.compute_time\<close> finds for the statement.
\<close>

datatype purpose = User | Step_Name | Step_Assumptions | Theorem_Name time

text \<open>
  \<^item> \<open>Decl k D\<close>: a declaration; \<open>D\<close> is the formula \<open>c \<in> S\<close> for \<open>NEW c \<in> S\<close>, and whether it is usable.
  \<^item> \<open>Fact r v t b F\<close>: a fact \<open>F\<close> of origin \<open>r\<close>, usable or hidden (\<open>v\<close>), with a time \<open>t\<close>.  \<open>b\<close> says that it
    is written as the name of the definition just before it.
  \<^item> \<open>Defn p F\<close>: a definition whose body is the formula \<open>F\<close>.  Definitions of other things play no role here.
\<close>

datatype ('k, 'd) hyp =
    Decl 'k "(bool \<times> ('d list \<Rightarrow> bool)) option"
  | Fact origin bool time bool "'d list \<Rightarrow> bool"
  | Defn purpose "'d list \<Rightarrow> bool"

type_synonym ('k, 'd) ctx = "('k, 'd) hyp list"

context denotations
begin

text \<open>
  \<open>sat R \<Gamma> \<rho>\<close>: the environment \<open>\<rho>\<close> fits the declarations of \<open>\<Gamma>\<close>, and satisfies what \<open>R\<close> reads in
  each hypothesis.  A hypothesis is read in the environment of its own position.
\<close>

fun sat :: "(('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool) \<Rightarrow> ('k, 'd) ctx \<Rightarrow> 'd list \<Rightarrow> bool" where
  "sat R [] \<rho> \<longleftrightarrow> \<rho> = []"
| "sat R (Decl k D # \<Gamma>) \<rho> \<longleftrightarrow>
     (case \<rho> of [] \<Rightarrow> False | d # \<rho>' \<Rightarrow> d \<in> den k \<and> R (Decl k D) \<rho> \<and> sat R \<Gamma> \<rho>')"
| "sat R (Fact r v t b F # \<Gamma>) \<rho> \<longleftrightarrow> R (Fact r v t b F) \<rho> \<and> sat R \<Gamma> \<rho>"
| "sat R (Defn p F # \<Gamma>) \<rho> \<longleftrightarrow> sat R \<Gamma> \<rho>"

lemma sat_mono:
  "sat R \<Gamma> \<rho> \<Longrightarrow> (\<And>h \<rho>'. h \<in> set \<Gamma> \<Longrightarrow> R h \<rho>' \<Longrightarrow> R' h \<rho>') \<Longrightarrow> sat R' \<Gamma> \<rho>"
proof (induction \<Gamma> arbitrary: \<rho>)
  case (Cons h \<Gamma>)
  have IH: "sat R \<Gamma> \<rho>' \<Longrightarrow> sat R' \<Gamma> \<rho>'" for \<rho>' using Cons.IH Cons.prems(2) by simp
  have h: "R h \<rho>' \<Longrightarrow> R' h \<rho>'" for \<rho>' using Cons.prems(2) by simp
  show ?case using Cons.prems(1) IH h by (cases h) (auto split: list.splits)
qed simp

lemma sat_conj: "sat (\<lambda>h \<rho>. R h \<rho> \<and> R' h \<rho>) \<Gamma> \<rho> \<longleftrightarrow> sat R \<Gamma> \<rho> \<and> sat R' \<Gamma> \<rho>"
proof (induction \<Gamma> arbitrary: \<rho>)
  case (Cons h \<Gamma>)
  then show ?case by (cases h) (auto split: list.splits)
qed simp

text \<open>The readings.  \<open>given\<close>: the assumptions, the domains and the axioms, usable or not.\<close>

fun domain :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "domain (Decl k (Some (v, F))) \<rho> = F \<rho>"
| "domain h \<rho> = True"

fun assumed :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "assumed (Fact r v t b F) \<rho> = (r = Assumption \<longrightarrow> F \<rho>)"
| "assumed h \<rho> = domain h \<rho>"

fun axiom :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "axiom (Fact r v t b F) \<rho> = (r = Module_Axiom \<longrightarrow> F \<rho>)"
| "axiom h \<rho> = True"

fun given :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "given (Fact r v t b F) \<rho> = (r \<noteq> Proved \<longrightarrow> F \<rho>)"
| "given h \<rho> = domain h \<rho>"

fun marked :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "marked (Fact r v t b F) \<rho> = (derived r \<longrightarrow> F \<rho>)"
| "marked h \<rho> = True"

fun every :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "every (Fact r v t b F) \<rho> = (F \<rho> \<and> (t = Always \<longrightarrow> (\<forall>n. F (Later n \<rho>))))"
| "every h \<rho> = domain h \<rho>"

lemma given_iff: "sat given \<Gamma> \<rho> \<longleftrightarrow> sat assumed \<Gamma> \<rho> \<and> sat axiom \<Gamma> \<rho>"
proof -
  have "given h \<rho> \<longleftrightarrow> assumed h \<rho> \<and> axiom h \<rho>" for h :: "('k, 'd) hyp" and \<rho>
    by (cases "(h, \<rho>)" rule: given.cases) (auto intro: origin.exhaust)
  then have eq: "given = (\<lambda>h \<rho>. assumed h \<rho> \<and> axiom h \<rho>)" by (simp add: fun_eq_iff)
  show ?thesis unfolding eq by (rule sat_conj)
qed


subsection \<open>The invariant: every mark is right\<close>

text \<open>
  \<open>right \<Gamma>\<close> says for each hypothesis of \<open>\<Gamma>\<close>:

  \<^item> a \<^emph>\<open>proved\<close> fact is true in \<^emph>\<open>every\<close> environment that satisfies the assumptions and the axioms that
    precede it, not only in the environment that the proof is about; if its time is \<open>Always\<close>, it is also
    true at all later times;
  \<^item> an \<^emph>\<open>assumption\<close> whose time is \<open>Always\<close> stays true, if what precedes it holds;
  \<^item> an \<^emph>\<open>axiom\<close> is constant: \<open>Module.Elab.normalize\<close> refuses an \<open>ASSUME\<close> whose level is not 0;
  \<^item> a fact that is written as a name follows the definition of this name;
  \<^item> the time recorded for the statement of a theorem is right.
\<close>

fun right :: "('k, 'd) ctx \<Rightarrow> bool" where
  "right [] = True"
| "right (Decl k D # \<Gamma>) = right \<Gamma>"
| "right (Defn p F # \<Gamma>) \<longleftrightarrow> right \<Gamma> \<and> (p = Theorem_Name Always \<longrightarrow> closed F)"
| "right (Fact r v t b F # \<Gamma>) \<longleftrightarrow> right \<Gamma> \<and> (b \<longrightarrow> (\<exists>p \<Gamma>'. \<Gamma> = Defn p F # \<Gamma>')) \<and>
     (case r of
        Proved \<Rightarrow> \<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> F \<rho> \<and> (t = Always \<longrightarrow> (\<forall>n. F (Later n \<rho>)))
      | Assumption \<Rightarrow> \<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> F \<rho> \<longrightarrow> t = Always \<longrightarrow> (\<forall>n. F (Later n \<rho>))
      | Module_Axiom \<Rightarrow> rigid F)"

text \<open>If the marks are right, all facts hold as soon as the assumptions and the axioms do.\<close>

theorem every_fact_holds:
  assumes "right \<Gamma>" and "sat given \<Gamma> \<rho>"
  shows "sat every \<Gamma> \<rho>"
  using assms
proof (induction \<Gamma> arbitrary: \<rho>)
  case (Cons h \<Gamma>)
  show ?case
  proof (cases h)
    case (Decl k D)
    with Cons show ?thesis by (auto split: list.splits)
  next
    case (Defn p F)
    with Cons show ?thesis by auto
  next
    case (Fact r v t b F)
    with Cons show ?thesis
      by (cases r) (auto dest!: rigid_closed simp: closed_def)
  qed
qed simp


subsection \<open>Accepted obligations\<close>

text \<open>
  An obligation is a context and a goal.  \<open>accepted \<Gamma> G\<close> is the weakest property that a backend must
  guarantee: \<^emph>\<open>if the marks and times of \<open>\<Gamma>\<close> are right\<close>, the goal holds whenever the assumptions and the
  axioms do.  The theorems below show it for the ways in which tlapm accepts an obligation.
\<close>

definition accepted :: "('k, 'd) ctx \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> bool"
  where "accepted \<Gamma> G \<longleftrightarrow> (right \<Gamma> \<longrightarrow> (\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> G \<rho>))"

text \<open>
  \<^bold>\<open>An ordinary prover\<close> (SMT, Zenon, Isabelle, \dots): the usable facts imply the goal.  Hidden facts are
  not available to it, and it does not see the marks.
\<close>

fun usable :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "usable (Decl k (Some (v, F))) \<rho> = (v \<longrightarrow> F \<rho>)"
| "usable (Fact r v t b F) \<rho> = (v \<longrightarrow> F \<rho>)"
| "usable h \<rho> = True"

theorem prover_accepts:
  assumes "\<And>\<rho>. sat usable \<Gamma> \<rho> \<Longrightarrow> G \<rho>"
  shows "accepted \<Gamma> G"
  unfolding accepted_def
proof (intro impI allI)
  fix \<rho> assume "right \<Gamma>" "sat given \<Gamma> \<rho>"
  then have "sat every \<Gamma> \<rho>" by (rule every_fact_holds)
  then have "sat usable \<Gamma> \<rho>"
  proof (rule sat_mono)
    fix h :: "('k, 'd) hyp" and \<rho>' show "every h \<rho>' \<Longrightarrow> usable h \<rho>'"
      by (cases "(h, \<rho>')" rule: usable.cases) auto
  qed
  then show "G \<rho>" by (rule assms)
qed

text \<open>
  \<^bold>\<open>The PTL backend\<close> puts \<open>\<box>\<close> before each usable fact whose time is \<open>Always\<close>
  (\<open>Pltl.box_assumptions\<close>), also before an assumption.  The domain \<open>c \<in> S\<close> gets the box if it is closed.
\<close>

fun boxed :: "('k, 'd) hyp \<Rightarrow> 'd list \<Rightarrow> bool" where
  "boxed (Decl k (Some (v, F))) \<rho> = (v \<longrightarrow> F \<rho> \<and> (closed F \<longrightarrow> (\<forall>n. F (Later n \<rho>))))"
| "boxed (Fact r v t b F) \<rho> = (v \<longrightarrow> F \<rho> \<and> (t = Always \<longrightarrow> (\<forall>n. F (Later n \<rho>))))"
| "boxed h \<rho> = True"

theorem PTL_accepts:
  assumes "\<And>\<rho>. sat boxed \<Gamma> \<rho> \<Longrightarrow> G \<rho>"
  shows "accepted \<Gamma> G"
  unfolding accepted_def
proof (intro impI allI)
  fix \<rho> assume "right \<Gamma>" "sat given \<Gamma> \<rho>"
  then have "sat every \<Gamma> \<rho>" by (rule every_fact_holds)
  then have "sat boxed \<Gamma> \<rho>"
  proof (rule sat_mono)
    fix h :: "('k, 'd) hyp" and \<rho>' show "every h \<rho>' \<Longrightarrow> boxed h \<rho>'"
      by (cases "(h, \<rho>')" rule: boxed.cases) (auto simp: closed_def)
  qed
  then show "G \<rho>" by (rule assms)
qed

text \<open>
  \<^bold>\<open>The rule checker.\<close>  This is the form of \<open>checker_sound\<close>: the constants and the parameters are fixed, and
  the goal is shown under the hypothesis that the marked facts, axioms included, are true for \<^emph>\<open>all\<close>
  values of the variables that satisfy the assumptions.  The axioms have this property
  because they are constant; the proved facts, because the marks are right.
\<close>

theorem checker_accepts:
  assumes checked: "\<And>\<rho>. (\<And>\<rho>'. Rigid_eq \<rho> \<rho>' \<Longrightarrow> sat assumed \<Gamma> \<rho>' \<Longrightarrow> sat marked \<Gamma> \<rho>') \<Longrightarrow>
      sat assumed \<Gamma> \<rho> \<Longrightarrow> G \<rho>"
  shows "accepted \<Gamma> G"
  unfolding accepted_def
proof (intro impI allI)
  fix \<rho> assume r: "right \<Gamma>" and g: "sat given \<Gamma> \<rho>"
  have ax: "sat axiom \<Gamma> \<rho>'" if "Rigid_eq \<rho> \<rho>'" "sat axiom \<Gamma> \<rho>" "sat assumed \<Gamma> \<rho>'" for \<rho>'
    using that r
  proof (induction \<Gamma> arbitrary: \<rho> \<rho>')
    case (Cons h \<Gamma>)
    show ?case
    proof (cases h)
      case (Decl k D)
      with Cons show ?thesis by (auto simp: Rigid_eq_def split: list.splits)
    next
      case (Defn p F)
      with Cons show ?thesis by auto
    next
      case (Fact r v t b F)
      with Cons show ?thesis
        by (cases r) (auto simp: rigid_def)
    qed
  qed simp
  show "G \<rho>"
  proof (rule checked)
    show "sat assumed \<Gamma> \<rho>" using g by (simp add: given_iff)
  next
    fix \<rho>' assume \<rho>': "Rigid_eq \<rho> \<rho>'" "sat assumed \<Gamma> \<rho>'"
    then have "sat given \<Gamma> \<rho>'" using g ax by (simp add: given_iff)
    then have "sat every \<Gamma> \<rho>'" using r every_fact_holds by blast
    then show "sat marked \<Gamma> \<rho>'"
    proof (rule sat_mono)
      fix h :: "('k, 'd) hyp" and \<rho>' show "every h \<rho>' \<Longrightarrow> marked h \<rho>'" by (cases h) auto
    qed
  qed
qed

end

end
