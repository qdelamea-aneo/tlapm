(*  Title:   Proof_Trees.thy
    Content: the proofs of TLA+, the obligations that tlapm generates for them, and the proof that
             these obligations are enough and that the marks of the facts are right
*)

section \<open>Structured proofs and their obligations\<close>

theory Proof_Trees
  imports Contexts
begin

subsection \<open>Proofs\<close>

text \<open>
  An assertion \<open>ASSUME \<dots> PROVE C\<close> is a list of declarations and assumptions, the newest first, and a
  formula in their scope.  An assumption comes with its time, computed by \<open>compute_time\<close>.
\<close>

datatype ('k, 'd) entry = New 'k "('d list \<Rightarrow> bool) option" | Assume time "'d list \<Rightarrow> bool"

datatype ('k, 'd) assertion = Assertion "('k, 'd) entry list" "'d list \<Rightarrow> bool"

text \<open>A cited fact is an expression, or the name of the hypothesis number \<open>n\<close>, the newest being 0.\<close>

datatype 'd citation = Expression "'d list \<Rightarrow> bool" | Name nat

text \<open>
  A proof is a sequence of steps that ends with \<open>OBVIOUS\<close> or \<open>OMITTED\<close>.  Each constructor for a step takes the
  rest of the proof, up to and including \<open>QED\<close>, as its last argument.  These are the proofs that \<open>P_gen\<close> receives.
  The other steps of the language are translated to them before, see \<open>Proof_Steps\<close>.

  \<^item> \<open>Assert u A p rest\<close>: the step \<open>A\<close> with its proof \<open>p\<close>.  \<open>u\<close> says that the step has no name; its
    assertion is then usable without being cited.
  \<^item> \<open>Suffices u A p rest\<close>.
  \<^item> \<open>Pick bs t F p rest\<close>: \<open>PICK bs : F\<close>.  \<open>t\<close> is the time of \<open>F\<close>.
  \<^item> \<open>Use c rest\<close>: \<open>USE\<close> with one fact.
  \<^item> \<open>Show_Hide f rest\<close>: any change of what is usable: \<open>HIDE\<close>, \<open>USE DEF\<close>, \<open>BY ONLY\<close>.
  \<^item> \<open>Define F rest\<close>: \<open>DEFINE\<close> with one definition.
\<close>

datatype ('k, 'd) proof_tree =
    Obvious
  | Omitted
  | Assert bool "('k, 'd) assertion" "('k, 'd) proof_tree" "('k, 'd) proof_tree"
  | Suffices bool "('k, 'd) assertion" "('k, 'd) proof_tree" "('k, 'd) proof_tree"
  | Pick "('k \<times> ('d list \<Rightarrow> bool) option) list" time "'d list \<Rightarrow> bool" "('k, 'd) proof_tree" "('k, 'd) proof_tree"
  | Use "'d citation" "('k, 'd) proof_tree"
  | Show_Hide "nat \<Rightarrow> bool \<Rightarrow> bool" "('k, 'd) proof_tree"
  | Define "'d list \<Rightarrow> bool" "('k, 'd) proof_tree"

type_synonym ('k, 'd) obligation = "('k, 'd) ctx \<times> ('d list \<Rightarrow> bool)"


context denotations
begin

subsection \<open>The formulas that assertions denote\<close>

text \<open>\<open>Sequent \<Delta> C\<close> is the sequent \<open>ASSUME \<Delta> PROVE C\<close> as a formula; \<open>Exist bs F\<close> is \<open>\<exists>bs : F\<close>.\<close>

fun Sequent :: "('k, 'd) entry list \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> 'd list \<Rightarrow> bool" where
  "Sequent [] C = C"
| "Sequent (New k D # \<Delta>) C =
     Sequent \<Delta> (\<lambda>\<rho>. \<forall>d \<in> den k. (case D of None \<Rightarrow> True | Some S \<Rightarrow> S (d # \<rho>)) \<longrightarrow> C (d # \<rho>))"
| "Sequent (Assume t F # \<Delta>) C = Sequent \<Delta> (\<lambda>\<rho>. F \<rho> \<longrightarrow> C \<rho>)"

fun Exist :: "('k \<times> ('d list \<Rightarrow> bool) option) list \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> 'd list \<Rightarrow> bool" where
  "Exist [] F = F"
| "Exist ((k, D) # bs) F =
     Exist bs (\<lambda>\<rho>. \<exists>d \<in> den k. (case D of None \<Rightarrow> True | Some S \<Rightarrow> S (d # \<rho>)) \<and> F (d # \<rho>))"

fun formula :: "('k, 'd) assertion \<Rightarrow> 'd list \<Rightarrow> bool" where
  "formula (Assertion \<Delta> C) = Sequent \<Delta> C"

text \<open>The conjunction of the assumptions in \<open>\<Delta>\<close> (\<open>P_gen.assumed_facts\<close>).\<close>

fun assumptions :: "('k, 'd) entry list \<Rightarrow> 'd list \<Rightarrow> bool" where
  "assumptions [] \<rho> = True"
| "assumptions (New k D # \<Delta>) \<rho> = assumptions \<Delta> (tl \<rho>)"
| "assumptions (Assume t F # \<Delta>) \<rho> = (F \<rho> \<and> assumptions \<Delta> \<rho>)"


subsection \<open>The contexts that tlapm builds\<close>

definition hyps_of :: "bool \<Rightarrow> ('k, 'd) entry list \<Rightarrow> ('k, 'd) ctx" where
  "hyps_of vis = map (\<lambda>e. case e of New k D \<Rightarrow> Decl k (map_option (Pair True) D)
                         | Assume t F \<Rightarrow> Fact Assumption vis t False F)"

text \<open>\<open>Expr.Temporal_props.check_time_change\<close>: the time of a scope in which \<open>hs\<close> are added.\<close>

fun keeps_always :: "('k, 'd) hyp \<Rightarrow> bool" where
  "keeps_always (Fact r v t b F) = (t = Always)"
| "keeps_always (Decl k D) = (D = None)"
| "keeps_always (Defn p F) = True"

definition check_time_change :: "('k, 'd) ctx \<Rightarrow> time \<Rightarrow> time"
  where "check_time_change hs t = (if t = Always \<and> (\<forall>h \<in> set hs. keeps_always h) then Always else Now)"

text \<open>
  \<open>P_gen.prove_assertion\<close>: the scope in which \<open>A\<close> is shown.  That is the proof of the step \<open>A\<close>, or, after
  \<open>SUFFICES A\<close>, the rest of the proof.  The fact \<open>TRUE\<close> has no other role than to keep a place.
\<close>

fun prove_assertion ::
    "bool \<Rightarrow> ('k, 'd) ctx \<Rightarrow> ('k, 'd) assertion \<Rightarrow> time \<Rightarrow> ('k, 'd) ctx \<times> ('d list \<Rightarrow> bool) \<times> time" where
  "prove_assertion u \<Gamma> (Assertion \<Delta> C) t =
     (let t' = check_time_change (hyps_of u \<Delta>) t
      in (Fact Assumption False t' True (assumptions \<Delta>) #
          Defn Step_Assumptions (assumptions \<Delta>) #
          Fact Assumption False t False (\<lambda>_. True) #
          hyps_of u \<Delta> @ \<Gamma>, C, t'))"

text \<open>
  \<open>P_gen.use_assertion\<close>: the scope in which \<open>A\<close> can be used.  That is the rest of the proof
  after the step \<open>A\<close>, or the proof of the step \<open>SUFFICES A\<close>.  Here the fact \<open>A\<close> is marked \<open>derived\<close>.
\<close>

definition use_assertion :: "bool \<Rightarrow> ('k, 'd) ctx \<Rightarrow> ('k, 'd) assertion \<Rightarrow> time \<Rightarrow> ('k, 'd) ctx" where
  "use_assertion vis \<Gamma> A t = Fact Proved vis t True (formula A) # Defn Step_Name (formula A) # \<Gamma>"

text \<open>The formula that a citation denotes, and its time (\<open>P_gen.cited_time\<close>).\<close>

fun named :: "('k, 'd) ctx \<Rightarrow> nat \<Rightarrow> 'd list \<Rightarrow> bool" where
  "named [] n \<rho> = False"
| "named (Decl k D # \<Gamma>) 0 \<rho> = False"
| "named (Fact r v t b F # \<Gamma>) 0 \<rho> = F \<rho>"
| "named (Defn p F # \<Gamma>) 0 \<rho> = F \<rho>"
| "named (Decl k D # \<Gamma>) (Suc n) \<rho> = named \<Gamma> n (tl \<rho>)"
| "named (Fact r v t b F # \<Gamma>) (Suc n) \<rho> = named \<Gamma> n \<rho>"
| "named (Defn p F # \<Gamma>) (Suc n) \<rho> = named \<Gamma> n \<rho>"

definition defined_time :: "purpose \<Rightarrow> time \<Rightarrow> time" where
  "defined_time p t = (case (t, p) of (Now, Theorem_Name t') \<Rightarrow> t' | _ \<Rightarrow> t)"

fun time_of_name :: "('k, 'd) hyp \<Rightarrow> ('k, 'd) ctx \<Rightarrow> time option" where
  "time_of_name (Fact r v t True F) (Defn p F' # \<Gamma>) = Some t"
| "time_of_name h \<Gamma> = None"

fun name_time :: "('k, 'd) ctx \<Rightarrow> nat \<Rightarrow> time \<Rightarrow> time" where
  "name_time [] n t' = t'"
| "name_time (h # \<Gamma>) 0 t' =
     (case h of Fact r v t b F \<Rightarrow> t | Defn p F \<Rightarrow> defined_time p t' | Decl k D \<Rightarrow> t')"
| "name_time (h # \<Gamma>) (Suc n) t' =
     (case (n, time_of_name h \<Gamma>) of (0, Some t) \<Rightarrow> t | _ \<Rightarrow> name_time \<Gamma> n t')"

fun cited :: "('k, 'd) ctx \<Rightarrow> 'd citation \<Rightarrow> 'd list \<Rightarrow> bool" where
  "cited \<Gamma> (Expression F) = F"
| "cited \<Gamma> (Name n) = named \<Gamma> n"

fun cited_time :: "('k, 'd) ctx \<Rightarrow> 'd citation \<Rightarrow> time \<Rightarrow> time" where
  "cited_time \<Gamma> (Expression F) t = t"
| "cited_time \<Gamma> (Name n) t = name_time \<Gamma> n t"

text \<open>
  \<open>USE c\<close>.  The cited fact is marked \<open>derived\<close>, except if it is the name of the current step, which
  stands for the assumptions of that step.
\<close>

fun is_alias :: "('k, 'd) ctx \<Rightarrow> 'd citation \<Rightarrow> bool" where
  "is_alias (h # \<Gamma>) (Name 0) = (\<exists>F. h = Defn Step_Assumptions F)"
| "is_alias (h # \<Gamma>) (Name (Suc n)) = is_alias \<Gamma> (Name n)"
| "is_alias \<Gamma> c = False"

fun names_last :: "('k, 'd) ctx \<Rightarrow> 'd citation \<Rightarrow> bool" where
  "names_last (Defn p F # \<Gamma>) (Name 0) = True"
| "names_last \<Gamma> c = False"

definition use_fact :: "('k, 'd) ctx \<Rightarrow> 'd citation \<Rightarrow> time \<Rightarrow> ('k, 'd) ctx" where
  "use_fact \<Gamma> c t = Fact (if is_alias \<Gamma> c then Assumption else Proved) True
     (cited_time \<Gamma> c t) (names_last \<Gamma> c) (cited \<Gamma> c) # \<Gamma>"

fun set_usable :: "bool \<Rightarrow> ('k, 'd) hyp \<Rightarrow> ('k, 'd) hyp" where
  "set_usable v (Decl k D) = Decl k (map_option (\<lambda>(_, F). (v, F)) D)"
| "set_usable v (Fact r _ t b F) = Fact r v t b F"
| "set_usable v (Defn p F) = Defn p F"

fun is_usable :: "('k, 'd) hyp \<Rightarrow> bool" where
  "is_usable (Decl k (Some (v, F))) = v"
| "is_usable (Fact r v t b F) = v"
| "is_usable h = True"

fun change_usable :: "(nat \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> ('k, 'd) ctx \<Rightarrow> ('k, 'd) ctx" where
  "change_usable f [] = []"
| "change_usable f (h # \<Gamma>) = set_usable (f 0 (is_usable h)) h # change_usable (f \<circ> Suc) \<Gamma>"

text \<open>The assertions of \<open>PICK bs : F\<close>: first \<open>\<exists>bs : F\<close>, then \<open>SUFFICES ASSUME NEW bs, F PROVE G\<close>.\<close>

definition pick_entries ::
    "('k \<times> ('d list \<Rightarrow> bool) option) list \<Rightarrow> time \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> ('k, 'd) entry list"
  where "pick_entries bs t F = Assume t F # map (\<lambda>(k, D). New k D) bs"


subsection \<open>The obligations\<close>

text \<open>
  \<open>P_gen.generate\<close> and \<open>P_gen.gen_step\<close>.  An \<open>OMITTED\<close> proof gives an obligation too: tlapm does not
  send it to a prover, and the user is responsible for it.  The second step of \<open>PICK\<close> has a proof
  \<open>Omitted (Elsewhere _)\<close>: tlapm neither checks its obligation nor reports it.  So it does not appear here, and
  the theorem below must do without it.
\<close>

primrec obligations ::
    "('k, 'd) ctx \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> time \<Rightarrow> ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) obligation set" where
  "obligations \<Gamma> G t Obvious = {(\<Gamma>, G)}"
| "obligations \<Gamma> G t Omitted = {(\<Gamma>, G)}"
| "obligations \<Gamma> G t (Assert u A p rest) =
     (case prove_assertion u \<Gamma> A t of (\<Gamma>', C, t') \<Rightarrow> obligations \<Gamma>' C t' p) \<union>
     obligations (use_assertion u \<Gamma> A t) G t rest"
| "obligations \<Gamma> G t (Suffices u A p rest) =
     obligations (use_assertion True \<Gamma> A t) G t p \<union>
     (case prove_assertion u \<Gamma> A t of (\<Gamma>', C, t') \<Rightarrow> obligations \<Gamma>' C t' rest)"
| "obligations \<Gamma> G t (Pick bs s F p rest) =
     (let A = Assertion [] (Exist bs F); \<Gamma>\<^sub>1 = use_assertion False \<Gamma> A t
      in (case prove_assertion False \<Gamma> A t of (\<Gamma>', C, t') \<Rightarrow> obligations \<Gamma>' C t' p) \<union>
         (case prove_assertion False \<Gamma>\<^sub>1 (Assertion (pick_entries bs s F) (G \<circ> drop (length bs))) t
          of (\<Gamma>', C, t') \<Rightarrow> obligations \<Gamma>' C t' rest))"
| "obligations \<Gamma> G t (Use c rest) =
     {(\<Gamma>, cited \<Gamma> c)} \<union> obligations (use_fact \<Gamma> c t) G t rest"
| "obligations \<Gamma> G t (Show_Hide f rest) = obligations (change_usable f \<Gamma>) G t rest"
| "obligations \<Gamma> G t (Define F rest) = obligations (Defn User F # \<Gamma>) G t rest"

text \<open>The only condition on the proof: \<open>compute_time\<close> answers \<open>Always\<close> for closed formulas only.\<close>

definition timed :: "time \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> bool" where "timed t F \<longleftrightarrow> (t = Always \<longrightarrow> closed F)"

fun entry_timed :: "('k, 'd) entry \<Rightarrow> bool" where
  "entry_timed (Assume t F) = timed t F"
| "entry_timed (New k D) = True"

fun assertion_timed :: "('k, 'd) assertion \<Rightarrow> bool" where
  "assertion_timed (Assertion \<Delta> C) = (\<forall>e \<in> set \<Delta>. entry_timed e)"

primrec well_timed :: "('k, 'd) proof_tree \<Rightarrow> bool" where
  "well_timed Obvious = True"
| "well_timed Omitted = True"
| "well_timed (Assert u A p rest) \<longleftrightarrow> assertion_timed A \<and> well_timed p \<and> well_timed rest"
| "well_timed (Suffices u A p rest) \<longleftrightarrow> assertion_timed A \<and> well_timed p \<and> well_timed rest"
| "well_timed (Pick bs s F p rest) \<longleftrightarrow> timed s F \<and> well_timed p \<and> well_timed rest"
| "well_timed (Use c rest) = well_timed rest"
| "well_timed (Show_Hide f rest) = well_timed rest"
| "well_timed (Define F rest) = well_timed rest"


subsection \<open>Lemmas on contexts\<close>

lemma domain_New [simp]:
  "domain (Decl k (map_option (Pair v) D)) \<rho> = (case D of None \<Rightarrow> True | Some S \<Rightarrow> S \<rho>)"
  by (cases D) simp_all

lemma Sequent_iff:
  "(\<forall>\<rho>. sat given (hyps_of u \<Delta> @ \<Gamma>) \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow> (\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> Sequent \<Delta> C \<rho>)"
proof (induction \<Delta> arbitrary: C)
  case Nil show ?case by (simp add: hyps_of_def)
next
  case (Cons e \<Delta>)
  show ?case
  proof (cases e)
    case (Assume t F)
    have "(\<forall>\<rho>. sat given (hyps_of u (e # \<Delta>) @ \<Gamma>) \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow>
        (\<forall>\<rho>. sat given (hyps_of u \<Delta> @ \<Gamma>) \<rho> \<longrightarrow> F \<rho> \<longrightarrow> C \<rho>)"
      by (auto simp: Assume hyps_of_def)
    then show ?thesis using Cons.IH by (simp add: Assume)
  next
    case (New k D)
    have "(\<forall>\<rho>. sat given (hyps_of u (e # \<Delta>) @ \<Gamma>) \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow>
        (\<forall>\<rho>. sat given (hyps_of u \<Delta> @ \<Gamma>) \<rho> \<longrightarrow>
          (\<forall>d \<in> den k. (case D of None \<Rightarrow> True | Some S \<Rightarrow> S (d # \<rho>)) \<longrightarrow> C (d # \<rho>)))"
      by (auto simp: New hyps_of_def split: list.splits option.splits)
    then show ?thesis using Cons.IH by (simp add: New)
  qed
qed

lemma sat_append_assumptions:
  "sat given (hyps_of u \<Delta> @ \<Gamma>) \<rho> \<Longrightarrow> assumptions \<Delta> \<rho>"
proof (induction \<Delta> arbitrary: \<rho>)
  case (Cons e \<Delta>)
  then show ?case by (cases e) (auto simp: hyps_of_def split: list.splits)
qed simp

lemma right_hyps_of:
  "right \<Gamma> \<Longrightarrow> \<forall>e \<in> set \<Delta>. entry_timed e \<Longrightarrow> right (hyps_of u \<Delta> @ \<Gamma>)"
proof (induction \<Delta>)
  case (Cons e \<Delta>)
  then show ?case by (cases e) (auto simp: hyps_of_def timed_def closed_def)
qed (simp add: hyps_of_def)

lemma closed_tl: "closed F \<Longrightarrow> closed (\<lambda>\<rho>. F (tl \<rho>))"
  by (simp add: closed_def flip: map_tl)

lemma assumptions_closed:
  assumes "\<forall>e \<in> set \<Delta>. entry_timed e" and "\<forall>h \<in> set (hyps_of u \<Delta>). keeps_always h"
  shows "closed (assumptions \<Delta>)"
  using assms
proof (induction \<Delta>)
  case Nil show ?case by (simp add: closed_def)
next
  case (Cons e \<Delta>)
  then have IH: "closed (assumptions \<Delta>)" by (simp add: hyps_of_def)
  show ?case
  proof (cases e)
    case (New k D)
    show ?thesis using closed_tl[OF IH] by (simp add: New closed_def)
  next
    case (Assume t F)
    with Cons.prems have "closed F" by (simp add: hyps_of_def timed_def)
    then show ?thesis using IH by (simp add: Assume closed_def)
  qed
qed

text \<open>
  In a scope of time \<open>Always\<close>, the assumptions stay true.  This justifies the necessitation:
  what is proved in such a scope holds at all later times.
\<close>

definition scope :: "('k, 'd) ctx \<Rightarrow> time \<Rightarrow> bool" where
  "scope \<Gamma> t \<longleftrightarrow> (t = Always \<longrightarrow> (\<forall>\<rho> n. sat given \<Gamma> \<rho> \<longrightarrow> sat given \<Gamma> (Later n \<rho>)))"

lemma scope_necessitation:
  assumes "scope \<Gamma> t" and "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> F \<rho>"
  shows "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> F \<rho> \<and> (t = Always \<longrightarrow> (\<forall>n. F (Later n \<rho>)))"
  using assms by (auto simp: scope_def)

lemma scope_append:
  assumes "scope \<Gamma> t" and "right (hs @ \<Gamma>)"
  shows "scope (hs @ \<Gamma>) (check_time_change hs t)"
proof -
  have "sat given (hs @ \<Gamma>) (Later n \<rho>)"
    if "sat given (hs @ \<Gamma>) \<rho>" "\<forall>h \<in> set hs. keeps_always h" "right (hs @ \<Gamma>)"
      and "\<And>\<rho> n. sat given \<Gamma> \<rho> \<Longrightarrow> sat given \<Gamma> (Later n \<rho>)" for \<rho> n
    using that
  proof (induction hs arbitrary: \<rho>)
    case (Cons h hs)
    show ?case
    proof (cases h)
      case (Decl k D)
      with Cons show ?thesis by (auto simp: later_den split: list.splits)
    next
      case (Defn p F)
      with Cons show ?thesis by auto
    next
      case (Fact r v t b F)
      with Cons show ?thesis
        by (cases r) (auto simp: closed_def dest!: rigid_closed)
    qed
  qed simp
  then show ?thesis using assms by (auto simp: scope_def check_time_change_def split: if_splits)
qed

lemma check_time_change_le: "check_time_change hs t = Always \<Longrightarrow> t = Always"
  by (simp add: check_time_change_def split: if_splits)

lemma use_assertion_ok:
  assumes \<Gamma>: "right \<Gamma>" "scope \<Gamma> t" and A: "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>"
  shows "right (use_assertion v \<Gamma> A t)" and "scope (use_assertion v \<Gamma> A t) t"
    and "sat given (use_assertion v \<Gamma> A t) \<rho> = sat given \<Gamma> \<rho>"
  using \<Gamma> scope_necessitation[OF \<Gamma>(2) A]
  by (simp_all add: use_assertion_def scope_def)

lemma prove_assertion_ok:
  assumes \<Gamma>: "right \<Gamma>" "scope \<Gamma> t" and A: "assertion_timed A"
    and p: "prove_assertion u \<Gamma> A t = (\<Gamma>', C, t')"
  shows "right \<Gamma>'" and "scope \<Gamma>' t'"
    and "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow> (\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>)"
proof -
  obtain \<Delta> C' where A': "A = Assertion \<Delta> C'" by (cases A)
  let ?H = "hyps_of u \<Delta>"
  have p': "C = C'" "t' = check_time_change ?H t"
      "\<Gamma>' = Fact Assumption False t' True (assumptions \<Delta>) # Defn Step_Assumptions (assumptions \<Delta>) #
          Fact Assumption False t False (\<lambda>_. True) # ?H @ \<Gamma>"
    using p by (auto simp: A' Let_def)
  have H: "right (?H @ \<Gamma>)" using \<Gamma>(1) A by (simp add: right_hyps_of A')
  have cl: "t' = Always \<longrightarrow> closed (assumptions \<Delta>)"
    using assumptions_closed A by (auto simp: p' A' check_time_change_def split: if_splits)
  show "right \<Gamma>'" using H cl by (simp add: p'(3) closed_def)
  have sat: "sat given \<Gamma>' \<rho> = sat given (?H @ \<Gamma>) \<rho>" for \<rho>
    using sat_append_assumptions by (auto simp: p'(3))
  show "scope \<Gamma>' t'" using scope_append[OF \<Gamma>(2) H] by (simp add: scope_def sat p'(2))
  show "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<longleftrightarrow> (\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>)"
    by (simp add: sat p'(1) A' Sequent_iff)
qed

text \<open>A cited fact gets a right time.\<close>

lemma named_always:
  assumes "right \<Gamma>" "scope \<Gamma> t" "sat given \<Gamma> \<rho>" "name_time \<Gamma> n t = Always"
    and proved: "\<And>\<rho>. sat given \<Gamma> \<rho> \<Longrightarrow> G \<rho>" and G: "G = named \<Gamma> n"
  shows "G (Later m \<rho>)"
proof (cases "t = Always")
  case True
  then show ?thesis using assms(2,3) proved by (simp add: scope_def)
next
  case False
  then have t: "t = Now" by (cases t) auto
  have "named \<Gamma> n (Later m \<rho>)" if "right \<Gamma>" "sat given \<Gamma> \<rho>" "name_time \<Gamma> n Now = Always" "named \<Gamma> n \<rho>"
    using that
  proof (induction \<Gamma> arbitrary: n \<rho>)
    case (Cons h \<Gamma>)
    have every: "sat every (h # \<Gamma>) \<rho>" using every_fact_holds Cons.prems by blast
    have r: "right \<Gamma>" using Cons.prems(1) by (cases h) auto
    show ?case
    proof (cases n)
      case 0
      show ?thesis
      proof (cases h)
        case (Defn p F)
        then show ?thesis using 0 Cons.prems by (cases p) (auto simp: defined_time_def closed_def)
      qed (use 0 Cons.prems every in auto)
    next
      case (Suc n')
      show ?thesis
      proof (cases "n' = 0 \<and> time_of_name h \<Gamma> \<noteq> None")
        case True
        then obtain r v F p F' \<Gamma>' where h: "h = Fact r v Always True F" and \<Gamma>: "\<Gamma> = Defn p F' # \<Gamma>'"
          using Suc Cons.prems(3) by (cases "(h, \<Gamma>)" rule: time_of_name.cases) auto
        have "F = F'" using Cons.prems(1) by (simp add: h \<Gamma>)
        then show ?thesis using True Suc every by (simp add: h \<Gamma>)
      next
        case False
        then have t: "name_time \<Gamma> n' Now = Always"
          using Suc Cons.prems(3) by (auto split: nat.splits option.splits)
        show ?thesis
        proof (cases h)
          case (Decl k D)
          then show ?thesis using Suc Cons.prems Cons.IH[OF r _ t] by (cases \<rho>) auto
        qed (use Suc Cons.prems Cons.IH[OF r _ t] in auto)
      qed
    qed
  qed simp
  then show ?thesis using assms proved t by blast
qed

lemma cited_always:
  assumes "right \<Gamma>" "scope \<Gamma> t" "sat given \<Gamma> \<rho>" "cited_time \<Gamma> c t = Always"
    and proved: "\<And>\<rho>. sat given \<Gamma> \<rho> \<Longrightarrow> cited \<Gamma> c \<rho>"
  shows "cited \<Gamma> c (Later m \<rho>)"
proof (cases c)
  case (Expression F)
  then show ?thesis using assms by (simp add: scope_def)
next
  case (Name n)
  then show ?thesis using assms named_always[OF assms(1-3), of n "named \<Gamma> n"] by simp
qed

lemma use_fact_ok:
  assumes \<Gamma>: "right \<Gamma>" "scope \<Gamma> t" and c: "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> cited \<Gamma> c \<rho>"
  shows "right (use_fact \<Gamma> c t)" and "scope (use_fact \<Gamma> c t) t"
    and "sat given (use_fact \<Gamma> c t) \<rho> = sat given \<Gamma> \<rho>"
proof -
  have name: "names_last \<Gamma> c \<Longrightarrow> \<exists>p \<Gamma>'. \<Gamma> = Defn p (cited \<Gamma> c) # \<Gamma>'"
    by (cases "(\<Gamma>, c)" rule: names_last.cases) (auto simp: fun_eq_iff)
  have always: "cited \<Gamma> c (Later n \<rho>)" if "sat given \<Gamma> \<rho>" "cited_time \<Gamma> c t = Always" for \<rho> n
    using cited_always \<Gamma> that c by blast
  show "right (use_fact \<Gamma> c t)"
    using \<Gamma>(1) c name always by (auto simp: use_fact_def)
  show sat: "sat given (use_fact \<Gamma> c t) \<rho> = sat given \<Gamma> \<rho>" for \<rho>
    using c by (auto simp: use_fact_def)
  show "scope (use_fact \<Gamma> c t) t" using \<Gamma>(2) unfolding scope_def sat .
qed

text \<open>
  The time and the mark are right also if \<open>is_alias\<close> is ignored: a copy of the assumptions is
  proved from the assumptions.  The exception for the name of the current step is a precaution.
\<close>

lemma mark_of_alias_is_free:
  assumes "right \<Gamma>" "scope \<Gamma> t" "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> cited \<Gamma> c \<rho>" "r \<noteq> Module_Axiom"
  shows "right (Fact r True (cited_time \<Gamma> c t) False (cited \<Gamma> c) # \<Gamma>)"
  using assms cited_always[OF assms(1,2)] by (cases r) auto

lemma domain_set_usable [simp]:
  "domain (Decl k (map_option (\<lambda>(_, F). (v, F)) D)) \<rho> = domain (Decl k D) \<rho>"
  by (cases D) auto

lemma set_usable_given: "given (set_usable v h) = given h"
  by (cases "(v, h)" rule: set_usable.cases) (auto simp: fun_eq_iff split: option.splits)

lemma change_usable_sat: "sat given (change_usable f \<Gamma>) = sat given \<Gamma>"
proof (induction \<Gamma> arbitrary: f)
  case (Cons h \<Gamma>)
  then show ?case
    by (cases "(f 0 (is_usable h), h)" rule: set_usable.cases)
      (auto simp: fun_eq_iff split: list.splits option.splits)
qed simp

lemma change_usable_ok:
  assumes "right \<Gamma>" shows "right (change_usable f \<Gamma>)"
  using assms
proof (induction \<Gamma> arbitrary: f)
  case (Cons h \<Gamma>)
  show ?case
  proof (cases h)
    case (Fact r v t b F)
    have "\<exists>p \<Gamma>'. change_usable (f \<circ> Suc) \<Gamma> = Defn p F # \<Gamma>'" if b
      using that Cons.prems by (auto simp: Fact)
    then show ?thesis using Cons by (auto simp: Fact change_usable_sat split: origin.splits)
  qed (use Cons in auto)
qed simp

lemma pick_ok:
  "Sequent (map (\<lambda>(k, D). New k D) bs) (\<lambda>\<rho>. F \<rho> \<longrightarrow> G (drop (length bs) \<rho>)) \<rho> \<Longrightarrow> Exist bs F \<rho> \<Longrightarrow> G \<rho>"
proof (induction bs arbitrary: F)
  case (Cons b bs)
  obtain k D where b: "b = (k, D)" by (cases b)
  let ?F = "\<lambda>\<rho>. \<exists>d \<in> den k. (case D of None \<Rightarrow> True | Some S \<Rightarrow> S (d # \<rho>)) \<and> F (d # \<rho>)"
  have "(\<lambda>\<rho>. \<forall>d \<in> den k. (case D of None \<Rightarrow> True | Some S \<Rightarrow> S (d # \<rho>)) \<longrightarrow> F (d # \<rho>) \<longrightarrow> G (drop (length bs) \<rho>)) =
      (\<lambda>\<rho>. ?F \<rho> \<longrightarrow> G (drop (length bs) \<rho>))"
    by (auto simp: fun_eq_iff)
  then show ?case using Cons by (simp add: b)
qed simp


subsection \<open>The generated obligations are enough\<close>

lemma obligations_enough:
  assumes "right \<Gamma>" "scope \<Gamma> t" "well_timed p"
    and "\<And>\<Delta> H. (\<Delta>, H) \<in> obligations \<Gamma> G t p \<Longrightarrow> accepted \<Delta> H"
  shows "(\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> G \<rho>) \<and> (\<forall>(\<Delta>, H) \<in> obligations \<Gamma> G t p. right \<Delta>)"
  using assms
proof (induction p arbitrary: \<Gamma> G t)
  case Obvious
  then show ?case by (auto simp: accepted_def)
next
  case Omitted
  then show ?case by (auto simp: accepted_def)
next
  case (Assert u A p rest)
  obtain \<Gamma>' C t' where pa: "prove_assertion u \<Gamma> A t = (\<Gamma>', C, t')" by (cases "prove_assertion u \<Gamma> A t")
  note ok = prove_assertion_ok[OF Assert.prems(1,2) _ pa]
  have A: "assertion_timed A" "well_timed p" "well_timed rest" using Assert.prems(3) by auto
  have p: "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<and> (\<forall>(\<Delta>, H) \<in> obligations \<Gamma>' C t' p. right \<Delta>)"
    by (rule Assert.IH(1)[OF ok(1)[OF A(1)] ok(2)[OF A(1)] A(2)]) (use Assert.prems(4) pa in auto)
  then have "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>" using ok(3)[OF A(1)] by blast
  note use = use_assertion_ok[OF Assert.prems(1,2) this, where v = u]
  have "(\<forall>\<rho>. sat given (use_assertion u \<Gamma> A t) \<rho> \<longrightarrow> G \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> obligations (use_assertion u \<Gamma> A t) G t rest. right \<Delta>)"
    by (rule Assert.IH(2)[OF use(1,2) A(3)]) (use Assert.prems(4) in auto)
  then show ?case using p use(3) by (auto simp: pa)
next
  case (Suffices u A p rest)
  obtain \<Gamma>' C t' where pa: "prove_assertion u \<Gamma> A t = (\<Gamma>', C, t')" by (cases "prove_assertion u \<Gamma> A t")
  note ok = prove_assertion_ok[OF Suffices.prems(1,2) _ pa]
  have A: "assertion_timed A" "well_timed p" "well_timed rest" using Suffices.prems(3) by auto
  \<comment> \<open>First the steps after \<open>SUFFICES A\<close>: they prove \<open>A\<close>.  Then its proof, where \<open>A\<close> is marked \<open>derived\<close>.\<close>
  have rest: "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<and> (\<forall>(\<Delta>, H) \<in> obligations \<Gamma>' C t' rest. right \<Delta>)"
    by (rule Suffices.IH(2)[OF ok(1)[OF A(1)] ok(2)[OF A(1)] A(3)]) (use Suffices.prems(4) pa in auto)
  then have "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula A \<rho>" using ok(3)[OF A(1)] by blast
  note use = use_assertion_ok[OF Suffices.prems(1,2) this, where v = True]
  have "(\<forall>\<rho>. sat given (use_assertion True \<Gamma> A t) \<rho> \<longrightarrow> G \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> obligations (use_assertion True \<Gamma> A t) G t p. right \<Delta>)"
    by (rule Suffices.IH(1)[OF use(1,2) A(2)]) (use Suffices.prems(4) in auto)
  then show ?case using rest use(3) by (auto simp: pa)
next
  case (Pick bs s F p rest)
  let ?A = "Assertion [] (Exist bs F)" and ?\<Gamma> = "use_assertion False \<Gamma> (Assertion [] (Exist bs F)) t"
    and ?S = "Assertion (pick_entries bs s F) (G \<circ> drop (length bs))"
  obtain \<Gamma>' C t' where pa: "prove_assertion False \<Gamma> ?A t = (\<Gamma>', C, t')"
    by (cases "prove_assertion False \<Gamma> ?A t")
  obtain \<Gamma>'' C'' t'' where pa': "prove_assertion False ?\<Gamma> ?S t = (\<Gamma>'', C'', t'')"
    by (cases "prove_assertion False ?\<Gamma> ?S t")
  have obl: "obligations \<Gamma> G t (Pick bs s F p rest) = obligations \<Gamma>' C t' p \<union> obligations \<Gamma>'' C'' t'' rest"
    unfolding obligations.simps Let_def pa pa' by simp
  have S: "assertion_timed ?S" using Pick.prems(3) by (auto simp: pick_entries_def)
  have wt: "well_timed p" "well_timed rest" using Pick.prems(3) by auto
  have A: "assertion_timed ?A" by simp
  note ok = prove_assertion_ok[OF Pick.prems(1,2) A pa]
  have p: "(\<forall>\<rho>. sat given \<Gamma>' \<rho> \<longrightarrow> C \<rho>) \<and> (\<forall>(\<Delta>, H) \<in> obligations \<Gamma>' C t' p. right \<Delta>)"
    by (rule Pick.IH(1)[OF ok(1) ok(2) wt(1)]) (rule Pick.prems(4), simp only: obl Un_iff simp_thms)
  then have ex: "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> formula ?A \<rho>" using ok(3) by simp
  note use = use_assertion_ok[OF Pick.prems(1,2) this, where v = False]
  note ok' = prove_assertion_ok[OF use(1,2) S pa']
  have rest: "(\<forall>\<rho>. sat given \<Gamma>'' \<rho> \<longrightarrow> C'' \<rho>) \<and> (\<forall>(\<Delta>, H) \<in> obligations \<Gamma>'' C'' t'' rest. right \<Delta>)"
    by (rule Pick.IH(2)[OF ok'(1,2) wt(2)]) (rule Pick.prems(4), simp only: obl Un_iff simp_thms)
  \<comment> \<open>The obligation that is not generated: \<open>\<exists>bs : F\<close> and the \<open>SUFFICES\<close> give the goal.\<close>
  have "G \<rho>" if \<rho>: "sat given \<Gamma> \<rho>" for \<rho>
  proof (rule pick_ok)
    show "Exist bs F \<rho>" using ex \<rho> by simp
    have "formula ?S \<rho>" using rest ok'(3) use(3) \<rho> by blast
    then show "Sequent (map (\<lambda>(k, D). New k D) bs) (\<lambda>\<rho>. F \<rho> \<longrightarrow> G (drop (length bs) \<rho>)) \<rho>"
      by (simp add: pick_entries_def comp_def)
  qed
  then show ?case using p rest obl by auto
next
  case (Use c rest)
  have c: "\<forall>\<rho>. sat given \<Gamma> \<rho> \<longrightarrow> cited \<Gamma> c \<rho>"
    using Use.prems(1) Use.prems(4)[of \<Gamma> "cited \<Gamma> c"] by (auto simp: accepted_def)
  note ok = use_fact_ok[OF Use.prems(1,2) c]
  have "(\<forall>\<rho>. sat given (use_fact \<Gamma> c t) \<rho> \<longrightarrow> G \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> obligations (use_fact \<Gamma> c t) G t rest. right \<Delta>)"
    by (rule Use.IH[OF ok(1,2)]) (use Use.prems in auto)
  then show ?case using Use.prems(1) ok(3) by auto
next
  case (Show_Hide f rest)
  have "scope (change_usable f \<Gamma>) t" using Show_Hide.prems(2) by (simp add: scope_def change_usable_sat)
  then have "(\<forall>\<rho>. sat given (change_usable f \<Gamma>) \<rho> \<longrightarrow> G \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> obligations (change_usable f \<Gamma>) G t rest. right \<Delta>)"
    by (rule Show_Hide.IH[OF change_usable_ok[OF Show_Hide.prems(1)]]) (use Show_Hide.prems in auto)
  then show ?case by (simp add: change_usable_sat)
next
  case (Define F rest)
  have "right (Defn User F # \<Gamma>)" "scope (Defn User F # \<Gamma>) t"
    using Define.prems by (simp_all add: scope_def)
  then have "(\<forall>\<rho>. sat given (Defn User F # \<Gamma>) \<rho> \<longrightarrow> G \<rho>) \<and>
      (\<forall>(\<Delta>, H) \<in> obligations (Defn User F # \<Gamma>) G t rest. right \<Delta>)"
    by (rule Define.IH) (use Define.prems in auto)
  then show ?case by simp
qed

text \<open>
  \<^bold>\<open>The theorem on proofs.\<close>  Let \<open>p\<close> be a proof of \<open>G\<close> in a context \<open>\<Gamma>\<close> whose marks are right.  If every
  generated obligation is accepted, then \<open>G\<close> holds whenever the assumptions of \<open>\<Gamma>\<close> do, and in every
  generated obligation the marks are right.
\<close>

theorem proof_sound:
  assumes "right \<Gamma>" "scope \<Gamma> t" "well_timed p"
    and "\<forall>(\<Delta>, H) \<in> obligations \<Gamma> G t p. accepted \<Delta> H"
  shows "sat given \<Gamma> \<rho> \<Longrightarrow> G \<rho>" and "(\<Delta>, H) \<in> obligations \<Gamma> G t p \<Longrightarrow> right \<Delta>"
  using obligations_enough[OF assms(1-3), of G] assms(4) by blast+

end

end
