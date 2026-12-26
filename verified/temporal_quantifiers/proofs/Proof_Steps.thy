(*  Title:   Proof_Steps.thy
    Content: the steps CASE, HAVE, TAKE, WITNESS and the proof BY, in terms of the steps of Proof_Trees
*)

section \<open>The other steps\<close>

theory Proof_Steps
  imports Proof_Trees
begin

text \<open>
  \<open>P_simplify\<close> replaces these steps by an assertion or by \<open>SUFFICES\<close>.  So the theorem \<open>proof_sound\<close> holds for
  them as well.  The lemmas give the meaning of the assertion that each step introduces.
\<close>

context denotations
begin

text \<open>\<open>BY c\<^sub>1, \<dots>, c\<^sub>n\<close>.  The function \<open>f\<close> makes the definitions after \<open>DEF\<close> usable.\<close>

definition By :: "'d citation list \<Rightarrow> (nat \<Rightarrow> bool \<Rightarrow> bool) \<Rightarrow> ('k, 'd) proof_tree"
  where "By cs f = foldr Use cs (Show_Hide f Obvious)"

text \<open>\<open>BY ONLY\<close> hides the earlier facts first.\<close>

definition By_Only :: "'d citation list \<Rightarrow> ('k, 'd) proof_tree"
  where "By_Only cs = Show_Hide (\<lambda>_ _. False) (By cs (\<lambda>_ v. v))"

text \<open>
  \<open>CASE F\<close> is \<open>ASSUME F PROVE G\<close>, where \<open>G\<close> is the current goal.  \<open>HAVE F\<close> is \<open>SUFFICES ASSUME F PROVE G'\<close>, where the
  goal is \<open>F' \<Rightarrow> G'\<close>.  \<open>TAKE c \<in> S\<close> is \<open>SUFFICES ASSUME NEW c \<in> S PROVE G'\<close>, where the goal is \<open>\<forall>c \<in> S' : G'\<close>.
  \<open>WITNESS e\<close> is \<open>SUFFICES G'\<close>, where \<open>G'\<close> is the body of the goal for the witness \<open>e\<close>.  The justification
  of \<open>HAVE\<close> and \<open>TAKE\<close> cites the new assertion only: it is the hypothesis number 1.
\<close>

definition Case :: "bool \<Rightarrow> time \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow>
    ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) proof_tree"
  where "Case u t F G p rest = Assert u (Assertion [Assume t F] G) p rest"

definition Have :: "bool \<Rightarrow> time \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow>
    ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) proof_tree"
  where "Have u t F G' rest = Suffices u (Assertion [Assume t F] G') (By_Only [Name 1]) rest"

definition Take :: "bool \<Rightarrow> 'k \<Rightarrow> ('d list \<Rightarrow> bool) option \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow>
    ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) proof_tree"
  where "Take u k D G' rest = Suffices u (Assertion [New k D] G') (By_Only [Name 1]) rest"

definition Witness :: "bool \<Rightarrow> ('d list \<Rightarrow> bool) \<Rightarrow>
    ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) proof_tree \<Rightarrow> ('k, 'd) proof_tree"
  where "Witness u G' p rest = Suffices u (Assertion [] G') p rest"

lemma assertions_of_steps:
  "formula (Assertion [Assume t F] G) \<rho> \<longleftrightarrow> (F \<rho> \<longrightarrow> G \<rho>)"
  "formula (Assertion [New k None] G) \<rho> \<longleftrightarrow> (\<forall>d \<in> den k. G (d # \<rho>))"
  "formula (Assertion [New k (Some S)] G) \<rho> \<longleftrightarrow> (\<forall>d \<in> den k. S (d # \<rho>) \<longrightarrow> G (d # \<rho>))"
  "formula (Assertion [] G) = G"
  by simp_all

text \<open>
  \<open>HAVE F\<close> for the goal \<open>F \<Rightarrow> G'\<close>, and \<open>TAKE\<close> with the domain of the goal: the obligations of the
  justification hold.  In the other cases the provers have something to show, or they fail.
\<close>

lemma By_Only_assertion:
  assumes "\<And>\<rho>. formula A \<rho> \<Longrightarrow> G \<rho>"
    and "(\<Gamma>', G') \<in> obligations (use_assertion v \<Gamma> A t) G t (By_Only [Name 1])"
  shows "accepted \<Gamma>' G'"
proof -
  have "\<Gamma>' = change_usable (\<lambda>_ _. False) (use_assertion v \<Gamma> A t) \<and> G' = formula A \<or>
        (\<exists>r s b \<Delta>. \<Gamma>' = Fact r True s b (formula A) # \<Delta> \<and> G' = G)"
    using assms(2)
    by (auto simp: By_Only_def By_def use_assertion_def use_fact_def fun_eq_iff)
  then show ?thesis
  proof
    assume \<Gamma>': "\<Gamma>' = change_usable (\<lambda>_ _. False) (use_assertion v \<Gamma> A t) \<and> G' = formula A"
    have "accepted \<Gamma>' (formula A)"
      unfolding accepted_def
    proof (intro impI allI)
      fix \<rho> assume "right \<Gamma>'" "sat given \<Gamma>' \<rho>"
      then have "sat every \<Gamma>' \<rho>" by (rule every_fact_holds)
      then show "formula A \<rho>" using \<Gamma>' by (simp add: use_assertion_def)
    qed
    then show ?thesis using \<Gamma>' by simp
  next
    assume "\<exists>r s b \<Delta>. \<Gamma>' = Fact r True s b (formula A) # \<Delta> \<and> G' = G"
    then obtain r s b \<Delta> where \<Gamma>': "\<Gamma>' = Fact r True s b (formula A) # \<Delta>" "G' = G" by blast
    show ?thesis unfolding \<Gamma>'
      by (rule prover_accepts) (use assms(1) in simp)
  qed
qed

end

end
