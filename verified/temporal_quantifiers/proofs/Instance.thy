(*  Title:   Instance.thy
    Content: the intended denotations; the link with the terms of the rule checker
*)

section \<open>The intended denotations, and the rule checker in a proof\<close>

theory Instance
  imports Enabled_Rules TLA_EE_Checker.Closed_Formulas
begin

subsection \<open>Denotations\<close>

text \<open>
  A constant (or a constant operator) denotes any object \<open>'c\<close>, a variable a sequence of values, and a
  \<open>STATE\<close>, \<open>ACTION\<close> or \<open>TEMPORAL\<close> parameter any object \<open>'p\<close>: think of a function of behaviors.
  With time, only the sequences move.  The kind of a declaration gives the objects that it allows.
\<close>

datatype ('c, 'v, 'p) denotation = Constant 'c | Variable "nat \<Rightarrow> 'v" | Parameter 'p
datatype ('c, 'p) kind = CONSTANT "'c set" | VARIABLE | PARAMETER "'p set"

fun allowed :: "('c, 'p) kind \<Rightarrow> ('c, 'v, 'p) denotation set" where
  "allowed (CONSTANT C) = Constant ` C"
| "allowed VARIABLE = range Variable"
| "allowed (PARAMETER P) = Parameter ` P"

fun shifted :: "nat \<Rightarrow> ('c, 'v, 'p) denotation \<Rightarrow> ('c, 'v, 'p) denotation" where
  "shifted n (Variable w) = Variable (w\<^bsup>+n\<^esup>)"
| "shifted n d = d"

fun same_rigid :: "('c, 'v, 'p) denotation \<Rightarrow> ('c, 'v, 'p) denotation \<Rightarrow> bool" where
  "same_rigid (Variable w) (Variable w') = True"
| "same_rigid d e = (d = e)"

fun same_now :: "('c, 'v, 'p) denotation \<Rightarrow> ('c, 'v, 'p) denotation \<Rightarrow> bool" where
  "same_now (Variable w) (Variable w') = (w 0 = w' 0)"
| "same_now d e = (d = e)"

interpretation TLA: denotations_now
  "allowed :: ('c, 'p) kind \<Rightarrow> ('c, 'v, 'p) denotation set" shifted same_rigid same_now
proof
  fix d e :: "('c, 'v, 'p) denotation" and k :: "('c, 'p) kind" and n
  show "shifted n d \<in> allowed k" if "d \<in> allowed k" using that by (cases k) auto
  show "same_rigid d (shifted n d)" by (cases d) auto
  show "same_rigid d e" if "same_now d e" using that by (cases "(d, e)" rule: same_now.cases) auto
  show "e \<in> allowed k" if "same_now d e" "d \<in> allowed k"
    using that by (cases k; cases "(d, e)" rule: same_now.cases) auto
qed

text \<open>So \<open>TLA.module_sound\<close>, \<open>TLA.proof_sound\<close> and \<open>TLA.ENABLEDrules\<close> hold for these denotations.\<close>


subsection \<open>The behavior in an environment\<close>

text \<open>
  The variables of an environment, the newest first, are numbered as in the terms of the checker.  The
  variables beyond the last one get an arbitrary value.
\<close>

fun variables :: "('c, 'v, 'p) denotation list \<Rightarrow> (nat \<Rightarrow> 'v) list" where
  "variables [] = []"
| "variables (Variable w # \<rho>) = w # variables \<rho>"
| "variables (d # \<rho>) = variables \<rho>"

definition behavior_of :: "('c, 'v, 'p) denotation list \<Rightarrow> (nat, 'v) behavior"
  where "behavior_of \<rho> = (\<lambda>n i. if i < length (variables \<rho>) then (variables \<rho> ! i) n else undefined)"

definition agree :: "nat \<Rightarrow> (nat, 'v) behavior \<Rightarrow> (nat, 'v) behavior \<Rightarrow> bool"
  where "agree m \<beta> \<beta>' \<longleftrightarrow> (\<forall>n. \<forall>i < m. \<beta> n i = \<beta>' n i)"

text \<open>Every behavior is the behavior of some environment with the same constants and parameters.\<close>

lemma replace_variables:
  assumes "TLA.sat R \<Gamma> \<rho>" and "length ws = length (variables \<rho>)"
  shows "\<exists>\<rho>'. TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>' \<and> TLA.Rigid_eq \<rho> \<rho>' \<and> variables \<rho>' = ws"
  using assms
proof (induction \<Gamma> arbitrary: \<rho> ws)
  case Nil then show ?case by (simp add: TLA.Rigid_eq_def)
next
  case (Cons h \<Gamma>)
  show ?case
  proof (cases h)
    case (Decl k D)
    then obtain d \<rho>1 where \<rho>: "\<rho> = d # \<rho>1" "d \<in> allowed k" "TLA.sat R \<Gamma> \<rho>1"
      using Cons.prems(1) by (auto split: list.splits)
    show ?thesis
    proof (cases d)
      case (Variable w)
      then obtain w' ws' where ws: "ws = w' # ws'" "length ws' = length (variables \<rho>1)"
        using Cons.prems(2) \<rho>(1) by (cases ws) auto
      obtain \<rho>' where "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>'" "TLA.Rigid_eq \<rho>1 \<rho>'" "variables \<rho>' = ws'"
        using Cons.IH[OF \<rho>(3) ws(2)] by blast
      moreover have "Variable w' \<in> allowed k" using \<rho>(2) Variable by (cases k) auto
      ultimately show ?thesis
        by (intro exI[of _ "Variable w' # \<rho>'"]) (simp add: Decl \<rho>(1) Variable ws(1) TLA.Rigid_eq_def)
    next
      case (Constant c)
      then obtain \<rho>' where "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>'" "TLA.Rigid_eq \<rho>1 \<rho>'" "variables \<rho>' = ws"
        using Cons.IH[OF \<rho>(3), of ws] Cons.prems(2) \<rho>(1) by auto
      then show ?thesis using \<rho>(2)
        by (intro exI[of _ "d # \<rho>'"]) (simp add: Decl \<rho>(1) Constant TLA.Rigid_eq_def)
    next
      case (Parameter p)
      then obtain \<rho>' where "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>'" "TLA.Rigid_eq \<rho>1 \<rho>'" "variables \<rho>' = ws"
        using Cons.IH[OF \<rho>(3), of ws] Cons.prems(2) \<rho>(1) by auto
      then show ?thesis using \<rho>(2)
        by (intro exI[of _ "d # \<rho>'"]) (simp add: Decl \<rho>(1) Parameter TLA.Rigid_eq_def)
    qed
  qed (use Cons in auto)
qed

corollary every_behavior:
  assumes "TLA.sat R \<Gamma> \<rho>"
  obtains \<rho>' where "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>'" "TLA.Rigid_eq \<rho> \<rho>'"
    "length (variables \<rho>') = length (variables \<rho>)" "agree (length (variables \<rho>)) \<beta> (behavior_of \<rho>')"
proof -
  let ?ws = "map (\<lambda>i n. \<beta> n i) [0 ..< length (variables \<rho>)]"
  obtain \<rho>' where "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>'" "TLA.Rigid_eq \<rho> \<rho>'" "variables \<rho>' = ?ws"
    using replace_variables[OF assms, of ?ws] by auto
  then show thesis by (intro that[of \<rho>']) (simp_all add: agree_def behavior_of_def)
qed


subsection \<open>An obligation of the rule checker\<close>

text \<open>
  An obligation \<open>(\<Gamma>, G)\<close> of the model is translated to an obligation \<open>(\<Gamma>\<^sub>c, g)\<close> of the checker.  The theorem
  says what a \<^emph>\<open>faithful\<close> translation is.  \<open>\<xi> \<rho>\<close> are the values of the rigid identifiers in \<open>\<rho>\<close>.

  \<^item> \<open>rigid\<close>: these values are those of constants;
  \<^item> \<open>assumptions\<close>: the assumptions of the two obligations are together true or false.  In particular
    \<^emph>\<open>every\<close> assumption is sent, usable or hidden, with the domains of the declarations;
  \<^item> \<open>derived\<close>: a fact sent as \<open>Derived\<close> follows from the facts that are marked \<open>derived\<close> in \<open>\<Gamma>\<close>;
  \<^item> \<open>goal\<close>: the goal \<open>g\<close> implies \<open>G\<close>;
  \<^item> \<open>scope\<close>: the terms contain only declared variables.
\<close>

context standard_interpretation
begin

definition only_variables :: "nat \<Rightarrow> Checker.hyp list \<Rightarrow> bool" where
  "only_variables m \<Gamma> \<longleftrightarrow> (\<forall>\<xi> \<beta> \<beta>'. agree m \<beta> \<beta>' \<longrightarrow>
     satisfies_assumptions \<xi> \<Gamma> \<beta> = satisfies_assumptions \<xi> \<Gamma> \<beta>' \<and>
     (\<forall>ps k hs c. Derived ps k hs c \<in> set \<Gamma> \<longrightarrow> fact_holds \<xi> ps k hs c \<beta> = fact_holds \<xi> ps k hs c \<beta>'))"

theorem checker_obligation_accepted:
  fixes \<Gamma> :: "(('c, 'p) kind, ('c, 'v, 'p) denotation) ctx"
  assumes check: "check r (Obligation \<Gamma>\<^sub>c g)"
    and rigid: "\<And>\<rho> \<rho>'. TLA.Rigid_eq \<rho> \<rho>' \<Longrightarrow> \<xi> \<rho> = \<xi> \<rho>'"
    and assumptions: "\<And>\<rho>. TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho> \<Longrightarrow>
        TLA.sat TLA.assumed \<Gamma> \<rho> \<longleftrightarrow> satisfies_assumptions (\<xi> \<rho>) \<Gamma>\<^sub>c (behavior_of \<rho>)"
    and derived: "\<And>\<rho> ps k hs c. TLA.sat TLA.marked \<Gamma> \<rho> \<Longrightarrow> Derived ps k hs c \<in> set \<Gamma>\<^sub>c \<Longrightarrow>
        fact_holds (\<xi> \<rho>) ps k hs c (behavior_of \<rho>)"
    and goal: "\<And>\<rho>. TLA.sat TLA.assumed \<Gamma> \<rho> \<Longrightarrow> holds (\<xi> \<rho>) g (behavior_of \<rho>) \<Longrightarrow> G \<rho>"
    and scope: "\<And>\<rho>. TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho> \<Longrightarrow> only_variables (length (variables \<rho>)) \<Gamma>\<^sub>c"
  shows "TLA.accepted \<Gamma> G"
proof (rule TLA.checker_accepts)
  fix \<rho> assume marked: "\<And>\<rho>'. TLA.Rigid_eq \<rho> \<rho>' \<Longrightarrow> TLA.sat TLA.assumed \<Gamma> \<rho>' \<Longrightarrow> TLA.sat TLA.marked \<Gamma> \<rho>'"
    and \<rho>: "TLA.sat TLA.assumed \<Gamma> \<rho>"
  have fits: "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>" using \<rho> by (rule TLA.sat_mono) simp
  have "derived_facts_ok (\<xi> \<rho>) \<Gamma>\<^sub>c"
    unfolding derived_facts_ok_def
  proof (intro allI impI)
    fix ps k hs c \<beta>
    assume D: "Derived ps k hs c \<in> set \<Gamma>\<^sub>c" and \<beta>: "satisfies_assumptions (\<xi> \<rho>) \<Gamma>\<^sub>c \<beta>"
    obtain \<rho>' where \<rho>': "TLA.sat (\<lambda>_ _. True) \<Gamma> \<rho>'" "TLA.Rigid_eq \<rho> \<rho>'"
        "agree (length (variables \<rho>)) \<beta> (behavior_of \<rho>')"
      using every_behavior[OF fits] by metis
    note \<xi> = rigid[OF \<rho>'(2)] and same = scope[OF fits, unfolded only_variables_def, rule_format, OF \<rho>'(3)]
    have "TLA.sat TLA.assumed \<Gamma> \<rho>'"
      using \<beta> same assumptions[OF \<rho>'(1)] by (simp add: \<xi>)
    then have "TLA.sat TLA.marked \<Gamma> \<rho>'" by (rule marked[OF \<rho>'(2)])
    from derived[OF this D] show "fact_holds (\<xi> \<rho>) ps k hs c \<beta>" using same D by (simp add: \<xi>)
  qed
  then have "valid_obligation (\<xi> \<rho>) (Obligation \<Gamma>\<^sub>c g)"
    using checker_sound[OF check] by simp
  then have "holds (\<xi> \<rho>) g (behavior_of \<rho>)" using assumptions[OF fits] \<rho> by simp
  then show "G \<rho>" using goal \<rho> by blast
qed

end

end
