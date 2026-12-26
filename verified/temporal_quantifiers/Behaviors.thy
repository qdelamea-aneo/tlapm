(*  Title:   Behaviors.thy
    Content: states, behaviors, stuttering equivalence

    The operator \<natural> and the lemmas about it play the role of the theory TLA.Sequence of the
    Archive of Formal Proofs (G. Grov, S. Merz, "A Definitional Encoding of TLA in
    Isabelle/HOL"); the pairs of slowdowns play the role of the stuttering samplers of
    Stuttering_Equivalence (S. Merz).  The definitions and proofs below are new and shorter.
*)

section \<open>States, behaviors and stuttering\<close>

theory Behaviors
  imports Main
begin

text \<open>
  How to read this file without knowing Isabelle.  \<open>'x\<close> and \<open>'v\<close> are type parameters: the
  names of variables and the values.  \<open>\<sigma> n\<close> is the application that TLA+ writes \<open>\<sigma>[n]\<close>.
  \<open>\<lambda>n. e\<close> is \<open>[n \<in> Nat \<mapsto> e]\<close>, \<open>Suc n\<close> is \<open>n+1\<close>, and \<open>\<sigma> \<circ> f\<close> is \<open>[n \<in> Nat \<mapsto> \<sigma>[f[n]]]\<close>.
  The keywords \<open>have\<close>, \<open>show\<close>, \<open>obtain\<close> and \<open>qed\<close> correspond to an assertion, a \<open>QED\<close> step, a
  \<open>PICK\<close> and the end of a proof.
\<close>

subsection \<open>Definitions\<close>

text \<open>
  A state assigns a value to every variable; a behavior is an infinite sequence of states.
  This is the definition of TLA+.  States are concrete functions, so that ``equal except for the
  value of \<open>x\<close>'' can be written.
\<close>

type_synonym ('x, 'v) state = "'x \<Rightarrow> 'v"
type_synonym ('x, 'v) behavior = "nat \<Rightarrow> ('x, 'v) state"

text \<open>The behavior without its first \<open>n\<close> states, written \<open>\<sigma>\<^sup>+\<^sup>n\<close> in \<^emph>\<open>Specifying Systems\<close>.\<close>

definition suffix :: "(nat \<Rightarrow> 's) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 's)" (\<open>_\<^bsup>+_\<^esup>\<close> [1000, 0] 1000)
  where "\<sigma>\<^bsup>+n\<^esup> = (\<lambda>i. \<sigma> (n + i))"

text \<open>
  \<open>changes \<sigma> n\<close> is the number of steps before state \<open>n\<close> that are not stuttering steps, that is,
  that change the state.  It is the function \<open>f\<close> in the definition of \<open>\<natural>\<close> of
  \<^emph>\<open>Specifying Systems\<close>, page 316.
\<close>

fun changes :: "(nat \<Rightarrow> 's) \<Rightarrow> nat \<Rightarrow> nat" where
  "changes \<sigma> 0 = 0"
| "changes \<sigma> (Suc n) = (if \<sigma> (Suc n) = \<sigma> n then changes \<sigma> n else Suc (changes \<sigma> n))"

text \<open>
  \<open>\<natural>\<sigma>\<close> is \<open>\<sigma>\<close> without its stuttering steps: \<open>\<natural>\<sigma> n\<close> is the state that is reached after \<open>n\<close> changes.
  If \<open>\<sigma>\<close> has fewer than \<open>n\<close> changes, it stops changing, and \<open>\<natural>\<sigma> n\<close> is its last state.
  (\<^emph>\<open>Specifying Systems\<close> makes \<open>\<natural>\<sigma>\<close> a finite sequence in that case; repeating the last state for
  ever, as in \<^emph>\<open>The Temporal Logic of Actions\<close>, avoids a second kind of sequence.)
\<close>

definition stops_at :: "(nat \<Rightarrow> 's) \<Rightarrow> 's \<Rightarrow> bool"
  where "stops_at \<sigma> s \<longleftrightarrow> (\<exists>n. \<forall>i\<ge>n. \<sigma> i = s)"

definition collapse :: "(nat \<Rightarrow> 's) \<Rightarrow> (nat \<Rightarrow> 's)" (\<open>\<natural>_\<close> [1000] 1000)
  where "\<natural>\<sigma> n = (if \<exists>i. changes \<sigma> i = n
                 then \<sigma> (SOME i. changes \<sigma> i = n)
                 else (SOME s. stops_at \<sigma> s))"

text \<open>Two behaviors are stuttering equivalent if they are equal once stuttering is removed.\<close>

definition stut_eq :: "(nat \<Rightarrow> 's) \<Rightarrow> (nat \<Rightarrow> 's) \<Rightarrow> bool" (infix \<open>\<approx>\<close> 50)
  where "\<sigma> \<approx> \<tau> \<longleftrightarrow> \<natural>\<sigma> = \<natural>\<tau>"

text \<open>Hence it is an equivalence relation.\<close>

theorem stut_refl [simp]: "\<sigma> \<approx> \<sigma>"
  and stut_sym: "\<sigma> \<approx> \<tau> \<Longrightarrow> \<tau> \<approx> \<sigma>"
  and stut_trans [trans]: "\<rho> \<approx> \<sigma> \<Longrightarrow> \<sigma> \<approx> \<tau> \<Longrightarrow> \<rho> \<approx> \<tau>"
  by (simp_all add: stut_eq_def)

text \<open>
  The second characterisation.  A \<^emph>\<open>slowdown\<close> is a function \<open>f\<close> from \<open>Nat\<close> onto \<open>Nat\<close> that never
  decreases: \<open>\<sigma> \<circ> f\<close> goes through the states of \<open>\<sigma>\<close> in the same order, and repeats some of them a
  finite number of times.  We prove below that \<open>\<sigma> \<approx> \<tau>\<close> holds if and only if \<open>\<sigma>\<close> and \<open>\<tau>\<close> can be
  slowed down to the same behavior.  All later proofs use this form.
\<close>

definition slowdown :: "(nat \<Rightarrow> nat) \<Rightarrow> bool"
  where "slowdown f \<longleftrightarrow> mono f \<and> surj f"


subsection \<open>Slowdowns\<close>

lemma slowdown_id [simp]: "slowdown (\<lambda>n. n)"
  by (simp add: slowdown_def mono_def)

lemma slowdown_comp: "slowdown f \<Longrightarrow> slowdown g \<Longrightarrow> slowdown (f \<circ> g)"
  unfolding slowdown_def using comp_surj[of g f] by (simp add: mono_def)

text \<open>Equivalently, \<open>f\<close> starts at 0, moves by 0 or 1 at each step, and is not bounded.\<close>

lemma slowdownI:
  assumes zero: "f 0 = 0"
    and step: "\<And>n. f (Suc n) = f n \<or> f (Suc n) = Suc (f n)"
    and unbounded: "\<And>m. \<exists>n. m \<le> f n"
  shows "slowdown f"
proof -
  have "mono f"
  proof (rule mono_iff_le_Suc[THEN iffD2], intro allI)
    fix n show "f n \<le> f (Suc n)" using step[of n] by auto
  qed
  moreover have "\<exists>n. f n = m" for m
  proof -
    have reached: "m \<le> f n \<Longrightarrow> \<exists>i. f i = m" for n
    proof (induction n)
      case 0
      then show ?case using zero by auto
    next
      case (Suc n)
      then show ?case using step[of n] by (cases "m \<le> f n") (auto simp: le_Suc_eq)
    qed
    show ?thesis using unbounded reached by blast
  qed
  ultimately show ?thesis
    by (auto simp: slowdown_def surj_def) metis
qed

lemma slowdown_reaches: "slowdown f \<Longrightarrow> \<exists>n. f n = m"
  by (metis slowdown_def surjD)

lemma slowdown_mono: "slowdown f \<Longrightarrow> i \<le> j \<Longrightarrow> f i \<le> f j"
  by (simp add: slowdown_def monoD)

lemma slowdown_0: "slowdown f \<Longrightarrow> f 0 = 0"
  by (metis slowdown_reaches slowdown_mono le_zero_eq zero_le)

lemma slowdown_step:
  assumes f: "slowdown f"
  shows "f (Suc n) = f n \<or> f (Suc n) = Suc (f n)"
proof (rule ccontr)
  assume "\<not> ?thesis"
  moreover have "f n \<le> f (Suc n)" using f by (simp add: slowdown_mono)
  ultimately have jump: "f n < Suc (f n)" "Suc (f n) < f (Suc n)" by auto
  obtain i where i: "f i = Suc (f n)" using slowdown_reaches[OF f] by blast
  show False
  proof (cases "i \<le> n")
    case True
    then have "f i \<le> f n" using f by (simp add: slowdown_mono)
    with i show False by simp
  next
    case False
    then have "f (Suc n) \<le> f i" using f by (simp add: slowdown_mono)
    with i jump show False by simp
  qed
qed

lemma slowdown_crosses:
  assumes f: "slowdown f"
  obtains n where "f n = m" and "f (Suc n) = Suc m"
proof -
  define j where "j = (LEAST j. f j = Suc m)"
  have j: "f j = Suc m" unfolding j_def using slowdown_reaches[OF f] by (rule LeastI_ex)
  then obtain n where n: "j = Suc n" using slowdown_0[OF f] by (cases j) auto
  then have "f n \<noteq> Suc m" using not_less_Least[of n "\<lambda>j. f j = Suc m"] by (simp add: j_def)
  then have "f n = m" using slowdown_step[OF f, of n] j n by auto
  then show thesis using that j n by blast
qed

text \<open>The suffix of a slowed down behavior is a slowed down suffix.\<close>

lemma slowdown_suffix:
  assumes f: "slowdown f"
  shows "slowdown (\<lambda>i. f (n + i) - f n)" and "(\<sigma> \<circ> f)\<^bsup>+n\<^esup> = \<sigma>\<^bsup>+f n\<^esup> \<circ> (\<lambda>i. f (n + i) - f n)"
proof -
  have le: "f n \<le> f (n + i)" for i using f by (simp add: slowdown_mono)
  show "slowdown (\<lambda>i. f (n + i) - f n)"
  proof (rule slowdownI)
    fix i
    show "f (n + Suc i) - f n = f (n + i) - f n \<or> f (n + Suc i) - f n = Suc (f (n + i) - f n)"
      using slowdown_step[OF f, of "n + i"] le[of i] by auto
  next
    fix m
    obtain j where j: "f j = f n + Suc m" using slowdown_reaches[OF f] by blast
    have "n \<le> j"
    proof (rule ccontr)
      assume "\<not> n \<le> j"
      then have "f j \<le> f n" using f by (simp add: slowdown_mono)
      with j show False by simp
    qed
    then show "\<exists>i. m \<le> f (n + i) - f n" using j by (intro exI[of _ "j - n"]) simp
  qed simp
  show "(\<sigma> \<circ> f)\<^bsup>+n\<^esup> = \<sigma>\<^bsup>+f n\<^esup> \<circ> (\<lambda>i. f (n + i) - f n)"
    using le by (auto simp: suffix_def)
qed

text \<open>
  Two slowdowns can be slowed down further to the same slowdown.  The pair \<open>(i, j)\<close> of positions
  moves on the side that stays in the same block, and on both sides when both blocks end.
\<close>

context
  fixes f g :: "nat \<Rightarrow> nat"
begin

fun meet :: "nat \<Rightarrow> nat \<times> nat" where
  "meet 0 = (0, 0)"
| "meet (Suc n) = (let (i, j) = meet n in
      if f (Suc i) = f i then (Suc i, j)
      else if g (Suc j) = g j then (i, Suc j)
      else (Suc i, Suc j))"

end

lemma common_slowdown:
  assumes f: "slowdown f" and g: "slowdown g"
  obtains p q where "slowdown p" "slowdown q" "f \<circ> p = g \<circ> q"
proof
  define p where "p n = fst (meet f g n)" for n
  define q where "q n = snd (meet f g n)" for n
  have p0: "p 0 = 0" and q0: "q 0 = 0" by (simp_all add: p_def q_def)
  have step:
    "p (Suc n) = Suc (p n) \<and> q (Suc n) = q n \<and> f (Suc (p n)) = f (p n) \<or>
     p (Suc n) = p n \<and> q (Suc n) = Suc (q n) \<and> g (Suc (q n)) = g (q n) \<or>
     p (Suc n) = Suc (p n) \<and> q (Suc n) = Suc (q n) \<and>
       f (Suc (p n)) \<noteq> f (p n) \<and> g (Suc (q n)) \<noteq> g (q n)" for n
    by (simp add: p_def q_def Let_def split: prod.split)
  have equal: "f (p n) = g (q n)" for n
  proof (induction n)
    case 0
    show ?case using f g by (simp add: p0 q0 slowdown_0)
  next
    case (Suc n)
    then show ?case
      using step[of n] slowdown_step[OF f, of "p n"] slowdown_step[OF g, of "q n"] by auto
  qed
  have sum: "n \<le> p n + q n" for n
  proof (induction n)
    case (Suc n)
    then show ?case using step[of n] by auto
  qed simp
  text \<open>If one position is bounded by \<open>m\<close>, the common value is bounded, so the other one is too.\<close>
  have bounded: "\<exists>n. m \<le> h n"
    if h: "slowdown h'" and k: "slowdown k'"
      and eq: "\<And>n. h' (h n) = k' (k n)" and sum': "\<And>n. n \<le> h n + k n"
    for h k h' k' :: "nat \<Rightarrow> nat" and m
  proof (rule ccontr)
    assume "\<not> ?thesis"
    then have small: "h n \<le> m" for n by (meson linorder_not_le nat_le_linear)
    obtain j where j: "k' j = Suc (h' m)" using slowdown_reaches[OF k] by blast
    have "j \<le> k (m + j)" using sum'[of "m + j"] small[of "m + j"] by simp
    then have "Suc (h' m) \<le> k' (k (m + j))" using slowdown_mono[OF k] j by metis
    also have "\<dots> \<le> h' m" using slowdown_mono[OF h small] by (simp flip: eq)
    finally show False by simp
  qed
  show "slowdown p"
    using p0 step bounded[OF f g equal sum] by (intro slowdownI) (blast+)
  show "slowdown q"
    using q0 step bounded[OF g f equal[symmetric]] sum
    by (intro slowdownI) (blast, blast, simp add: add.commute)
  show "f \<circ> p = g \<circ> q" using equal by auto
qed


subsection \<open>Stuttering equivalence by slowdowns\<close>

lemma changes_mono: "i \<le> j \<Longrightarrow> changes \<sigma> i \<le> changes \<sigma> j"
  by (rule lift_Suc_mono_le) auto

text \<open>The number of changes determines the state.\<close>

lemma changes_state: "changes \<sigma> i = changes \<sigma> j \<Longrightarrow> \<sigma> i = \<sigma> j"
proof (induction i j rule: linorder_wlog)
  case (le i j)
  then show ?case
  proof (induction j rule: dec_induct)
    case (step n)
    have "changes \<sigma> i \<le> changes \<sigma> n" using step.hyps by (simp add: changes_mono)
    with step.prems have "\<sigma> (Suc n) = \<sigma> n" by (auto split: if_splits)
    with step.prems step.IH show ?case by simp
  qed simp
qed simp

lemma collapse_changes: "\<natural>\<sigma> (changes \<sigma> i) = \<sigma> i"
proof -
  have "changes \<sigma> (SOME j. changes \<sigma> j = changes \<sigma> i) = changes \<sigma> i" by (rule someI) simp
  then show ?thesis by (auto simp: collapse_def intro: changes_state)
qed

lemma collapse_beyond:
  assumes "\<nexists>i. changes \<sigma> i = n" and "stops_at \<sigma> s"
  shows "\<natural>\<sigma> n = s"
proof -
  have unique: "s' = s" if "stops_at \<sigma> s'" for s'
  proof -
    obtain a where "\<forall>i\<ge>a. \<sigma> i = s'" using \<open>stops_at \<sigma> s'\<close> stops_at_def by metis
    moreover obtain b where "\<forall>i\<ge>b. \<sigma> i = s" using assms(2) stops_at_def by metis
    ultimately have "s' = \<sigma> (max a b)" and "\<sigma> (max a b) = s"
      by (metis max.cobounded1, metis max.cobounded2)
    then show ?thesis by (rule trans)
  qed
  have "(SOME s. stops_at \<sigma> s) = s" using assms(2) unique by (rule some_equality)
  then show ?thesis using assms(1) unfolding collapse_def by (simp only: if_False)
qed

text \<open>If the number of changes does not reach \<open>n\<close>, then \<open>\<sigma>\<close> stops.\<close>

lemma changes_bounded_stops:
  assumes n: "\<nexists>i. changes \<sigma> i = n"
  obtains N where "\<And>i. N \<le> i \<Longrightarrow> changes \<sigma> i = changes \<sigma> N" and "\<And>i. N \<le> i \<Longrightarrow> \<sigma> i = \<sigma> N"
    and "changes \<sigma> N < n"
proof -
  have other: "changes \<sigma> i \<noteq> n" for i using n by blast
  have below: "changes \<sigma> i < n" for i
  proof (induction i)
    case 0
    show ?case using other[of 0] by simp
  next
    case (Suc i)
    then show ?case using other[of "Suc i"] by (auto split: if_splits)
  qed
  obtain N where N: "\<And>i. changes \<sigma> i \<le> changes \<sigma> N"
    using ex_has_greatest_nat[of "\<lambda>_. True" 0 "changes \<sigma>" n] below by metis
  have const: "changes \<sigma> i = changes \<sigma> N" if "N \<le> i" for i
    using N changes_mono[OF that] by (rule antisym)
  have state: "\<sigma> i = \<sigma> N" if "N \<le> i" for i
    using const[OF that] by (rule changes_state)
  from const state below[of N] show thesis by (rule that)
qed

text \<open>Every behavior is a slowdown of its collapsed form.\<close>

lemma collapse_slowdown: obtains h where "slowdown h" and "\<sigma> = \<natural>\<sigma> \<circ> h"
proof (cases "\<forall>n. \<exists>i. changes \<sigma> i = n")
  case True
  have "slowdown (changes \<sigma>)"
  proof (rule slowdownI)
    show "\<exists>i. m \<le> changes \<sigma> i" for m using True by (metis order_refl)
  qed simp_all
  moreover have "\<sigma> = \<natural>\<sigma> \<circ> changes \<sigma>" by (rule ext) (simp add: collapse_changes)
  ultimately show thesis by (rule that)
next
  case False
  then obtain n where "\<nexists>i. changes \<sigma> i = n" by blast
  then obtain N where const: "\<And>i. N \<le> i \<Longrightarrow> changes \<sigma> i = changes \<sigma> N" "\<And>i. N \<le> i \<Longrightarrow> \<sigma> i = \<sigma> N"
    using changes_bounded_stops by metis
  text \<open>After the last change we go on counting: the collapsed form does not change there.\<close>
  define h where "h i = (if i \<le> N then changes \<sigma> i else changes \<sigma> N + (i - N))" for i
  have "slowdown h"
  proof (rule slowdownI)
    show "h (Suc i) = h i \<or> h (Suc i) = Suc (h i)" for i
    proof (cases "i < N")
      case True
      then show ?thesis by (simp add: h_def)
    next
      case False
      then show ?thesis by (simp add: h_def Suc_diff_le)
    qed
    show "\<exists>i. m \<le> h i" for m by (rule exI[of _ "Suc (N + m)"]) (simp add: h_def)
  qed (simp add: h_def)
  moreover have "\<natural>\<sigma> (h i) = \<sigma> i" for i
  proof (cases "i \<le> N")
    case True
    then show ?thesis by (simp add: h_def collapse_changes)
  next
    case False
    have le: "changes \<sigma> j \<le> changes \<sigma> N" for j
      using const(1)[of j] changes_mono[of j N \<sigma>] by (cases "N \<le> j") auto
    have "changes \<sigma> j < h i" for j using le[of j] False by (simp add: h_def)
    then have "\<nexists>j. changes \<sigma> j = h i" by (metis less_irrefl)
    moreover have "stops_at \<sigma> (\<sigma> N)" unfolding stops_at_def using const(2) by blast
    ultimately have "\<natural>\<sigma> (h i) = \<sigma> N" by (rule collapse_beyond)
    also have "\<dots> = \<sigma> i" using const(2)[of i, symmetric] False by simp
    finally show ?thesis .
  qed
  then have "\<sigma> = \<natural>\<sigma> \<circ> h" by (intro ext) simp
  ultimately show thesis by (rule that)
qed

text \<open>Slowing down does not change the collapsed form.\<close>

lemma changes_slowdown:
  assumes f: "slowdown f"
  shows "changes (\<sigma> \<circ> f) i = changes \<sigma> (f i)"
proof (induction i)
  case 0
  show ?case using f by (simp add: slowdown_0)
next
  case (Suc i)
  then show ?case using slowdown_step[OF f, of i] by auto
qed

lemma collapse_of_slowdown:
  assumes f: "slowdown f"
  shows "\<natural>(\<sigma> \<circ> f) = \<natural>\<sigma>"
proof
  fix n
  show "\<natural>(\<sigma> \<circ> f) n = \<natural>\<sigma> n"
  proof (cases "\<exists>i. changes \<sigma> i = n")
    case True
    then obtain j where j: "changes \<sigma> (f j) = n" using slowdown_reaches[OF f] by metis
    have "\<natural>(\<sigma> \<circ> f) n = \<sigma> (f j)"
      using collapse_changes[of "\<sigma> \<circ> f" j] j by (simp add: changes_slowdown[OF f])
    also have "\<dots> = \<natural>\<sigma> n" using collapse_changes[of \<sigma> "f j"] j by simp
    finally show ?thesis .
  next
    case False
    then obtain N where N: "\<And>i. N \<le> i \<Longrightarrow> \<sigma> i = \<sigma> N" using changes_bounded_stops by metis
    then have "stops_at \<sigma> (\<sigma> N)" unfolding stops_at_def by blast
    moreover have "stops_at (\<sigma> \<circ> f) (\<sigma> N)"
    proof -
      obtain M where M: "f M = N" using slowdown_reaches[OF f] by blast
      have "\<sigma> (f i) = \<sigma> N" if "M \<le> i" for i using N[of "f i"] slowdown_mono[OF f that] M by simp
      then show ?thesis unfolding stops_at_def comp_def by blast
    qed
    moreover have "\<nexists>i. changes (\<sigma> \<circ> f) i = n" using False by (simp add: changes_slowdown[OF f])
    ultimately show ?thesis using False by (metis collapse_beyond)
  qed
qed

corollary stut_slowdown: "slowdown f \<Longrightarrow> \<sigma> \<circ> f \<approx> \<sigma>"
  by (simp add: stut_eq_def collapse_of_slowdown)

text \<open>The two characterisations agree.\<close>

theorem stut_eq_iff_slowdown:
  "\<sigma> \<approx> \<tau> \<longleftrightarrow> (\<exists>f g. slowdown f \<and> slowdown g \<and> \<sigma> \<circ> f = \<tau> \<circ> g)"
proof
  assume eq: "\<sigma> \<approx> \<tau>"
  obtain h where h: "slowdown h" "\<sigma> = \<natural>\<sigma> \<circ> h" by (rule collapse_slowdown)
  obtain k where k: "slowdown k" "\<tau> = \<natural>\<sigma> \<circ> k"
    using eq collapse_slowdown[of \<tau>] by (metis stut_eq_def)
  obtain p q where pq: "slowdown p" "slowdown q" "h \<circ> p = k \<circ> q"
    using common_slowdown h(1) k(1) by metis
  have "\<sigma> \<circ> p = \<natural>\<sigma> \<circ> (h \<circ> p)" using h(2) by (metis comp_assoc)
  also have "\<dots> = \<natural>\<sigma> \<circ> (k \<circ> q)" by (simp add: pq(3))
  also have "\<dots> = \<tau> \<circ> q" using k(2) by (metis comp_assoc)
  finally show "\<exists>f g. slowdown f \<and> slowdown g \<and> \<sigma> \<circ> f = \<tau> \<circ> g" using pq by blast
next
  assume "\<exists>f g. slowdown f \<and> slowdown g \<and> \<sigma> \<circ> f = \<tau> \<circ> g"
  then obtain f g where "slowdown f" "slowdown g" "\<sigma> \<circ> f = \<tau> \<circ> g" by blast
  then show "\<sigma> \<approx> \<tau>" by (metis stut_eq_def collapse_of_slowdown)
qed

text \<open>Stuttering equivalent behaviors have stuttering equivalent suffixes and the same first state.\<close>

lemma stut_first: "\<sigma> \<approx> \<tau> \<Longrightarrow> \<sigma> 0 = \<tau> 0"
  using collapse_changes[of \<sigma> 0] collapse_changes[of \<tau> 0] by (simp add: stut_eq_def)

lemma stut_suffix:
  assumes "\<sigma> \<approx> \<tau>"
  obtains m where "\<sigma>\<^bsup>+n\<^esup> \<approx> \<tau>\<^bsup>+m\<^esup>"
proof -
  obtain f g where f: "slowdown f" and g: "slowdown g" and eq: "\<sigma> \<circ> f = \<tau> \<circ> g"
    using assms stut_eq_iff_slowdown by metis
  obtain i where i: "f i = n" using slowdown_reaches[OF f] by blast
  have shift: "\<rho>\<^bsup>+h i\<^esup> \<approx> (\<rho> \<circ> h)\<^bsup>+i\<^esup>" if h: "slowdown h" for \<rho> :: "nat \<Rightarrow> 'a" and h
    unfolding slowdown_suffix(2)[OF h] using slowdown_suffix(1)[OF h] by (metis stut_slowdown stut_sym)
  have "\<sigma>\<^bsup>+n\<^esup> \<approx> (\<sigma> \<circ> f)\<^bsup>+i\<^esup>" using shift[OF f, of \<sigma>] i by simp
  also have "(\<sigma> \<circ> f)\<^bsup>+i\<^esup> \<approx> \<tau>\<^bsup>+g i\<^esup>" unfolding eq by (rule stut_sym[OF shift[OF g]])
  finally show thesis by (rule that)
qed


subsection \<open>Check of the definition of \<open>\<natural>\<close>\<close>

text \<open>
  \<^emph>\<open>The Temporal Logic of Actions\<close> defines \<open>\<natural>\<close> by a recursive equation.  The equation holds for the
  definition above.  \<open>s \<cdot> \<sigma>\<close> puts \<open>s\<close> in front of \<open>\<sigma>\<close>.
\<close>

definition cons :: "'s \<Rightarrow> (nat \<Rightarrow> 's) \<Rightarrow> (nat \<Rightarrow> 's)" (infixr \<open>\<cdot>\<close> 65)
  where "s \<cdot> \<sigma> = (\<lambda>n. case n of 0 \<Rightarrow> s | Suc m \<Rightarrow> \<sigma> m)"

lemma changes_tail:
  "changes \<sigma> (Suc n) = (if \<sigma> 1 = \<sigma> 0 then 0 else 1) + changes (\<sigma>\<^bsup>+1\<^esup>) n"
  by (induction n) (auto simp: suffix_def)

lemma collapse_constant:
  assumes const: "\<forall>n. \<sigma> n = \<sigma> 0"
  shows "\<natural>\<sigma> = \<sigma>"
proof
  fix n
  obtain h where h: "slowdown h" "\<sigma> = \<natural>\<sigma> \<circ> h" by (rule collapse_slowdown)
  obtain i where i: "h i = n" using slowdown_reaches[OF h(1)] by blast
  have "\<natural>\<sigma> n = \<sigma> i" using h(2) i by (metis comp_apply)
  then show "\<natural>\<sigma> n = \<sigma> n" using const by metis
qed

theorem collapse_equation:
  "\<natural>\<sigma> = (if \<forall>n. \<sigma> n = \<sigma> 0 then \<sigma>
         else if \<sigma> 1 = \<sigma> 0 then \<natural>(\<sigma>\<^bsup>+1\<^esup>)
         else \<sigma> 0 \<cdot> \<natural>(\<sigma>\<^bsup>+1\<^esup>))"
proof -
  consider (const) "\<forall>n. \<sigma> n = \<sigma> 0" | (stutter) "\<sigma> 1 = \<sigma> 0" | (change) "\<sigma> 1 \<noteq> \<sigma> 0" by blast
  then show ?thesis
  proof cases
    case const
    then have "\<natural>\<sigma> = \<sigma>" by (rule collapse_constant)
    then show ?thesis by (simp only: if_P[OF const])
  next
    case stutter
    have f: "slowdown (\<lambda>n. n - 1)" by (rule slowdownI) (auto intro: exI[of _ "Suc _"])
    have "\<sigma> n = (\<sigma>\<^bsup>+1\<^esup> \<circ> (\<lambda>n. n - 1)) n" for n using stutter by (cases n) (simp_all add: suffix_def)
    then have "\<sigma> = \<sigma>\<^bsup>+1\<^esup> \<circ> (\<lambda>n. n - 1)" by (rule ext)
    then have eq: "\<natural>\<sigma> = \<natural>(\<sigma>\<^bsup>+1\<^esup>)" using collapse_of_slowdown[OF f] by metis
    show ?thesis
    proof (cases "\<forall>n. \<sigma> n = \<sigma> 0")
      case True
      then have "\<natural>\<sigma> = \<sigma>" by (rule collapse_constant)
      then show ?thesis by (simp only: if_P[OF True])
    next
      case False
      with stutter eq show ?thesis by (simp only: if_True if_False refl)
    qed
  next
    case change
    have "\<natural>\<sigma> n = (\<sigma> 0 \<cdot> \<natural>(\<sigma>\<^bsup>+1\<^esup>)) n" for n
    proof (cases n)
      case 0
      then show ?thesis using collapse_changes[of \<sigma> 0] by (simp add: cons_def)
    next
      case (Suc m)
      show ?thesis
      proof (cases "\<exists>i. changes (\<sigma>\<^bsup>+1\<^esup>) i = m")
        case True
        then obtain i where i: "changes (\<sigma>\<^bsup>+1\<^esup>) i = m" by blast
        then have "changes \<sigma> (Suc i) = n" using change Suc by (simp add: changes_tail del: changes.simps)
        then have "\<natural>\<sigma> n = \<sigma> (Suc i)" using collapse_changes by metis
        moreover have "\<natural>(\<sigma>\<^bsup>+1\<^esup>) m = \<sigma> (Suc i)"
          using collapse_changes[of "\<sigma>\<^bsup>+1\<^esup>" i] i by (simp add: suffix_def)
        ultimately show ?thesis using Suc by (simp add: cons_def)
      next
        case False
        then obtain N where N: "\<And>i. N \<le> i \<Longrightarrow> \<sigma>\<^bsup>+1\<^esup> i = \<sigma>\<^bsup>+1\<^esup> N"
          using changes_bounded_stops by metis
        then have "stops_at (\<sigma>\<^bsup>+1\<^esup>) (\<sigma>\<^bsup>+1\<^esup> N)" unfolding stops_at_def by blast
        then have s1: "stops_at (\<sigma>\<^bsup>+1\<^esup>) (\<sigma> (Suc N))" by (simp add: suffix_def)
        have "\<sigma> i = \<sigma> (Suc N)" if "Suc N \<le> i" for i
          using N[of "i - 1"] that by (simp add: suffix_def)
        then have s2: "stops_at \<sigma> (\<sigma> (Suc N))" unfolding stops_at_def by blast
        have "\<nexists>i. changes \<sigma> i = n"
        proof
          assume "\<exists>i. changes \<sigma> i = n"
          then obtain i where i: "changes \<sigma> i = n" by blast
          then obtain j where "i = Suc j" using Suc by (cases i) auto
          with i change Suc False show False by (auto simp: changes_tail simp del: changes.simps)
        qed
        then show ?thesis using collapse_beyond s1 s2 False Suc by (metis cons_def nat.case(2))
      qed
    qed
    then show ?thesis using change by auto
  qed
qed

end
