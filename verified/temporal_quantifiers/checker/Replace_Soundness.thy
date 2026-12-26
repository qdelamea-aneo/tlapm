(*  Title:   Replace_Soundness.thy
    Content: replacing a variable by a state function in the text computes the substitution;
             the comparison of terms
*)

section \<open>Soundness of the substitution\<close>

theory Replace_Soundness
  imports Syntax_Soundness
begin

context tla_interpretation
begin

subsection \<open>A variable that does not occur, or occurs without prime\<close>

lemma Equal_Ins:
  "\<sigma> \<simeq>\<^bsub>{c}\<^esub> \<tau> \<Longrightarrow> Ins 0 u (\<sigma> \<circ> f) \<simeq>\<^bsub>{Suc c}\<^esub> Ins 0 u (\<tau> \<circ> f)"
  by (auto simp: Equal_except_def equal_except_def Ins_def ins_def)

lemma Equal_two: "s =\<^bsub>{c}\<^esub> s' \<Longrightarrow> t =\<^bsub>{c}\<^esub> t' \<Longrightarrow> two s t \<simeq>\<^bsub>{c}\<^esub> two s' t'"
  by (simp add: Equal_except_def two_def)

lemma outer_Equal: "c < k \<Longrightarrow> \<sigma> \<simeq>\<^bsub>{c}\<^esub> \<tau> \<Longrightarrow> outer k (seen l \<sigma>) = outer k (seen l \<tau>)"
  by (cases l) (auto simp: outer_def two_def Equal_except_def equal_except_def fun_eq_iff)

text \<open>If \<open>absent c e\<close>, then \<open>e\<close> has the same value in two behaviors that are equal except on \<open>c\<close>.\<close>

theorem absent_sound: "absent c e \<Longrightarrow> \<sigma> \<simeq>\<^bsub>{c}\<^esub> \<tau> \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>"
proof (induction e arbitrary: c \<xi> \<sigma> \<tau>)
  case (TVar i) then show ?case by (simp add: Equal_except_def equal_except_def)
next
  case (TParam l k p) then show ?case using outer_Equal[of c k \<sigma> \<tau> l] by simp
next
  case (TOp s es)
  have "\<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>" if "e \<in> set es" for e
    by (rule TOp.IH[OF that _ TOp.prems(2)]) (use TOp.prems(1) that in simp)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<tau>) es" by (intro map_cong refl)
  then show ?case by (simp only: eval.simps)
next
  case (TBind s n ds e)
  have "\<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>" if "e \<in> set ds" for e
    by (rule TBind.IH(1)[OF that _ TBind.prems(2)]) (use TBind.prems(1) that in simp)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<tau>) ds" by (intro map_cong refl)
  moreover have "\<lbrakk>e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e\<rbrakk> \<xi>' \<tau>" for \<xi>'
    by (rule TBind.IH(2)[OF _ TBind.prems(2)]) (use TBind.prems(1) in simp)
  ultimately show ?case by (simp only: eval.simps)
next
  case (TEq a b)
  then have "\<lbrakk>a\<rbrakk> \<xi> \<sigma> = \<lbrakk>a\<rbrakk> \<xi> \<tau>" "\<lbrakk>b\<rbrakk> \<xi> \<sigma> = \<lbrakk>b\<rbrakk> \<xi> \<tau>" unfolding absent.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TNot F)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" unfolding absent.simps by blast
  then show ?case by (simp only: eval.simps)
next
  case (TAnd F G)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" unfolding absent.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TOr F G)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" unfolding absent.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TImp F G)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" unfolding absent.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TPrime e)
  have "\<lbrakk>e\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>e\<rbrakk> \<xi> (\<tau>\<^bsup>+1\<^esup>)"
    using TPrime.IH TPrime.prems Equal_except_suffix unfolding absent.simps by blast
  then show ?case by (simp only: eval.simps)
next
  case (TEnabled A)
  have "\<sigma> 0 =\<^bsub>{c}\<^esub> \<tau> 0" using TEnabled.prems by (simp add: Equal_except_def)
  then have "\<lbrakk>A\<rbrakk> \<xi> (two (\<sigma> 0) t) = \<lbrakk>A\<rbrakk> \<xi> (two (\<tau> 0) t)" for t
    using TEnabled.prems(1) by (intro TEnabled.IH[OF _ Equal_two[OF _ equal_except_refl]]) simp_all
  then show ?case by (simp only: eval.simps)
next
  case (TSquare A v)
  have "\<lbrakk>A\<rbrakk> \<xi> \<sigma> = \<lbrakk>A\<rbrakk> \<xi> \<tau>" "\<lbrakk>v\<rbrakk> \<xi> \<sigma> = \<lbrakk>v\<rbrakk> \<xi> \<tau>" "\<lbrakk>v\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>v\<rbrakk> \<xi> (\<tau>\<^bsup>+1\<^esup>)"
    using TSquare Equal_except_suffix unfolding absent.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TBox F)
  have "\<lbrakk>F\<rbrakk> \<xi> (\<sigma>\<^bsup>+n\<^esup>) = \<lbrakk>F\<rbrakk> \<xi> (\<tau>\<^bsup>+n\<^esup>)" for n
    using TBox.IH TBox.prems Equal_except_suffix unfolding absent.simps by blast
  then show ?case by (simp only: eval.simps)
next
  case (TEE F)
  then have F: "si F" "absent (Suc c) F" by simp_all
  have "\<lbrakk>F\<rbrakk> \<xi> (Ins 0 u (\<sigma> \<circ> f)) = \<lbrakk>F\<rbrakk> \<xi> (Ins 0 u (\<tau> \<circ> f))" for u f
    using TEE.IH[OF F(2)] Equal_Ins[OF TEE.prems(2)] by blast
  then have "holds \<xi> (TEE F) \<sigma> = holds \<xi> (TEE F) \<tau>"
    unfolding holds_EE_slowdown[OF F(1)] by (simp only: holds_def)
  then show ?case by (simp only: holds_def eval.simps istrue_\<V>)
qed (simp_all only: eval.simps)

text \<open>If \<open>unprimed c e\<close>, then only the first state of the two behaviors must agree on \<open>c\<close>.\<close>

theorem unprimed_sound:
  "unprimed c e \<Longrightarrow> \<sigma> 0 = \<tau> 0 \<Longrightarrow> \<sigma> \<simeq>\<^bsub>{c}\<^esub> \<tau> \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>"
proof (induction e arbitrary: \<xi>)
  case (TParam l k p)
  show ?case
  proof (cases "c < k")
    case True then show ?thesis using outer_Equal[of c k \<sigma> \<tau> l] TParam.prems by simp
  next
    case False then show ?thesis using TParam.prems by simp
  qed
next
  case (TOp s es)
  have "\<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>" if "e \<in> set es" for e
    by (rule TOp.IH[OF that _ TOp.prems(2,3)]) (use TOp.prems(1) that in simp)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<tau>) es" by (intro map_cong refl)
  then show ?case by (simp only: eval.simps)
next
  case (TBind s n ds e)
  have "\<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<tau>" if "e \<in> set ds" for e
    by (rule TBind.IH(1)[OF that _ TBind.prems(2,3)]) (use TBind.prems(1) that in simp)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<tau>) ds" by (intro map_cong refl)
  moreover have "\<lbrakk>e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e\<rbrakk> \<xi>' \<tau>" for \<xi>'
    by (rule TBind.IH(2)[OF _ TBind.prems(2,3)]) (use TBind.prems(1) in simp)
  ultimately show ?case by (simp only: eval.simps)
next
  case (TEq a b)
  then have "\<lbrakk>a\<rbrakk> \<xi> \<sigma> = \<lbrakk>a\<rbrakk> \<xi> \<tau>" "\<lbrakk>b\<rbrakk> \<xi> \<sigma> = \<lbrakk>b\<rbrakk> \<xi> \<tau>" unfolding unprimed.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TNot F)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" unfolding unprimed.simps by blast
  then show ?case by (simp only: eval.simps)
next
  case (TAnd F G)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" unfolding unprimed.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TOr F G)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" unfolding unprimed.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TImp F G)
  then have "\<lbrakk>F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<tau>" unfolding unprimed.simps by blast+
  then show ?case by (simp only: eval.simps)
next
  case (TPrime e)
  then have "\<lbrakk>e\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>e\<rbrakk> \<xi> (\<tau>\<^bsup>+1\<^esup>)"
    using absent_sound Equal_except_suffix unfolding unprimed.simps by blast
  then show ?case by (simp only: eval.simps)
next
  case (TSquare A v)
  have "\<lbrakk>A\<rbrakk> \<xi> \<sigma> = \<lbrakk>A\<rbrakk> \<xi> \<tau>" using TSquare unfolding unprimed.simps by blast
  moreover have "\<lbrakk>v\<rbrakk> \<xi> \<sigma> = \<lbrakk>v\<rbrakk> \<xi> \<tau>" "\<lbrakk>v\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>v\<rbrakk> \<xi> (\<tau>\<^bsup>+1\<^esup>)"
    using TSquare.prems absent_sound Equal_except_suffix unfolding unprimed.simps by blast+
  ultimately show ?case by (simp only: eval.simps)
next
  case (TBox F)
  then have "\<lbrakk>F\<rbrakk> \<xi> (\<sigma>\<^bsup>+n\<^esup>) = \<lbrakk>F\<rbrakk> \<xi> (\<tau>\<^bsup>+n\<^esup>)" for n
    using absent_sound Equal_except_suffix unfolding unprimed.simps by blast
  then show ?case by (simp only: eval.simps)
next
  case (TEE F)
  then have "absent c (TEE F)" by simp
  then show ?case using TEE.prems(3) by (rule absent_sound)
qed (simp_all only: eval.simps)


subsection \<open>\<open>replace\<close>\<close>

text \<open>
  \<open>give c \<xi> e s\<close> is the state \<open>s\<close> with the additional variable \<open>c\<close>, whose value is that of the state
  function \<open>e\<close>.  Applied to every state of \<open>\<sigma>\<close>, it gives the behavior in which \<open>x\<close> always
  equals \<open>e\<close>: this is \<open>assign\<close> of the theory \<open>Substitution\<close>.
\<close>

definition give :: "nat \<Rightarrow> (nat \<Rightarrow> 'v) \<Rightarrow> tm \<Rightarrow> (nat, 'v) state \<Rightarrow> (nat, 'v) state"
  where "give c \<xi> e s = ins c (state_of \<xi> e s) s"

lemma suffix_comp: "(g \<circ> \<sigma>)\<^bsup>+n\<^esup> = g \<circ> \<sigma>\<^bsup>+n\<^esup>"
  and two_comp: "g \<circ> two s t = two (g s) (g t)"
  by (auto simp: suffix_def two_def)

lemma state_of_lift: "level e \<le> 1 \<Longrightarrow> state_of \<xi> (lift 0 e) (ins 0 x s) = state_of \<xi> e s"
  using lift_sound[OF level_wf, of e \<xi> "\<lambda>_. x" "\<lambda>_. s"] by (simp add: state_of_def Ins_def)

lemma state_of_rlift: "state_of (bind n v \<xi>) (rlift 0 n e) s = state_of \<xi> e s"
  unfolding state_of_def by (rule rlift_sound) (simp_all add: bind_def)

lemma give_lift:
  assumes "level e \<le> 1"
  shows "give (Suc c) \<xi> (lift 0 e) \<circ> Ins 0 u \<rho> = Ins 0 u (give c \<xi> e \<circ> \<rho>)"
proof
  fix n
  have "give (Suc c) \<xi> (lift 0 e) (ins 0 x s) = ins 0 x (give c \<xi> e s)" for x s
    unfolding give_def state_of_lift[OF assms] by (auto simp: ins_def fun_eq_iff)
  then show "(give (Suc c) \<xi> (lift 0 e) \<circ> Ins 0 u \<rho>) n = Ins 0 u (give c \<xi> e \<circ> \<rho>) n"
    by (simp only: o_apply Ins_def)
qed

text \<open>
  The case of \<open>ENABLED\<close>.  For every next state \<open>t'\<close>, in which \<open>x\<close> has any value, there must be
  one in which \<open>x\<close> has the value of \<open>e\<close> and that is not distinguished by \<open>A\<close>.
\<close>

lemma enabled_witness:
  assumes "unprimed c A \<or> fresh_witness c e A"
  obtains t where "\<lbrakk>A\<rbrakk> \<xi> (two s (give c \<xi> e t)) = \<lbrakk>A\<rbrakk> \<xi> (two s t')"
  using assms
proof
  assume A: "unprimed c A"
  have "give c \<xi> e (del c t') =\<^bsub>{c}\<^esub> t'"
    by (auto simp: give_def equal_except_def ins_def del_def)
  then have "\<lbrakk>A\<rbrakk> \<xi> (two s (give c \<xi> e (del c t'))) = \<lbrakk>A\<rbrakk> \<xi> (two s t')"
    by (intro unprimed_sound[OF A] Equal_two) simp_all
  then show thesis by (rule that)
next
  assume "fresh_witness c e A"
  then obtain y where e: "e = TVar y" and A: "unprimed (if y < c then y else Suc y) A"
    by (cases e) auto
  define t where "t = (del c t')(y := t' c)"
  have "state_of \<xi> e t = t' c" by (simp add: state_of_def e t_def)
  then have "give c \<xi> e t =\<^bsub>{if y < c then y else Suc y}\<^esub> t'"
    by (auto simp: give_def equal_except_def ins_def del_def t_def)
  then have "\<lbrakk>A\<rbrakk> \<xi> (two s (give c \<xi> e t)) = \<lbrakk>A\<rbrakk> \<xi> (two s t')"
    by (intro unprimed_sound[OF A] Equal_two) simp_all
  then show thesis by (rule that)
qed

lemma outer_give: "c < k \<Longrightarrow> outer k (seen l (give c \<xi> e \<circ> \<sigma>)) = outer (k - 1) (seen l \<sigma>)"
  by (cases l) (auto simp: outer_def two_def give_def ins_def fun_eq_iff)

theorem replace_sound:
  "replaceable c e F \<Longrightarrow> level e \<le> 1 \<Longrightarrow> \<lbrakk>replace c e F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)"
proof (induction F arbitrary: c e \<xi> \<sigma>)
  case (TVar i) then show ?case by (auto simp: give_def ins_def eval_state[of e])
next
  case (TParam l k p) then show ?case by (simp only: replace.simps eval.simps replaceable.simps outer_give)
next
  case (TOp s es)
  have "\<lbrakk>replace c e a\<rbrakk> \<xi> \<sigma> = \<lbrakk>a\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" if "a \<in> set es" for a
    by (rule TOp.IH[OF that _ TOp.prems(2)]) (use TOp.prems(1) that in simp)
  then have "map (\<lambda>a. \<lbrakk>a\<rbrakk> \<xi> \<sigma>) (map (replace c e) es) = map (\<lambda>a. \<lbrakk>a\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)) es"
    unfolding map_map by (intro map_cong refl) (simp only: o_apply)
  then show ?case by (simp only: eval.simps replace.simps)
next
  case (TBind s n ds b)
  have "\<lbrakk>replace c e a\<rbrakk> \<xi> \<sigma> = \<lbrakk>a\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" if "a \<in> set ds" for a
    by (rule TBind.IH(1)[OF that _ TBind.prems(2)]) (use TBind.prems(1) that in simp)
  then have "map (\<lambda>a. \<lbrakk>a\<rbrakk> \<xi> \<sigma>) (map (replace c e) ds) = map (\<lambda>a. \<lbrakk>a\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)) ds"
    unfolding map_map by (intro map_cong refl) (simp only: o_apply)
  moreover have "\<lbrakk>replace c (rlift 0 n e) b\<rbrakk> (bind n v \<xi>) \<sigma> = \<lbrakk>b\<rbrakk> (bind n v \<xi>) (give c \<xi> e \<circ> \<sigma>)" for v
  proof -
    have "give c (bind n v \<xi>) (rlift 0 n e) = give c \<xi> e"
      by (rule ext) (simp add: give_def state_of_rlift)
    moreover have "\<lbrakk>replace c (rlift 0 n e) b\<rbrakk> (bind n v \<xi>) \<sigma> =
        \<lbrakk>b\<rbrakk> (bind n v \<xi>) (give c (bind n v \<xi>) (rlift 0 n e) \<circ> \<sigma>)"
      by (rule TBind.IH(2)) (use TBind.prems in simp_all)
    ultimately show ?thesis by simp
  qed
  ultimately show ?case by (simp only: eval.simps replace.simps)
next
  case (TEq a b)
  then have "\<lbrakk>replace c e a\<rbrakk> \<xi> \<sigma> = \<lbrakk>a\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" "\<lbrakk>replace c e b\<rbrakk> \<xi> \<sigma> = \<lbrakk>b\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)"
    unfolding replaceable.simps by blast+
  then show ?case by (simp only: eval.simps replace.simps)
next
  case (TNot F)
  then have "\<lbrakk>replace c e F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" unfolding replaceable.simps by blast
  then show ?case by (simp only: eval.simps replace.simps)
next
  case (TAnd F G)
  then have "\<lbrakk>replace c e F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" "\<lbrakk>replace c e G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)"
    unfolding replaceable.simps by blast+
  then show ?case by (simp only: eval.simps replace.simps)
next
  case (TOr F G)
  then have "\<lbrakk>replace c e F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" "\<lbrakk>replace c e G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)"
    unfolding replaceable.simps by blast+
  then show ?case by (simp only: eval.simps replace.simps)
next
  case (TImp F G)
  then have "\<lbrakk>replace c e F\<rbrakk> \<xi> \<sigma> = \<lbrakk>F\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" "\<lbrakk>replace c e G\<rbrakk> \<xi> \<sigma> = \<lbrakk>G\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)"
    unfolding replaceable.simps by blast+
  then show ?case by (simp only: eval.simps replace.simps)
next
  case (TPrime a)
  then have "\<lbrakk>replace c e a\<rbrakk> \<xi> (\<sigma>\<^bsup>+1\<^esup>) = \<lbrakk>a\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>\<^bsup>+1\<^esup>)" unfolding replaceable.simps by blast
  then show ?case by (simp only: eval.simps replace.simps suffix_comp)
next
  case (TEnabled A)
  then have A: "replaceable c e A" "unprimed c A \<or> fresh_witness c e A" by simp_all
  have step: "\<lbrakk>replace c e A\<rbrakk> \<xi> (two (\<sigma> 0) t) = \<lbrakk>A\<rbrakk> \<xi> (two (give c \<xi> e (\<sigma> 0)) (give c \<xi> e t))" for t
    using TEnabled.IH[OF A(1) TEnabled.prems(2)] by (simp only: two_comp)
  have "(\<exists>t. istrue (\<lbrakk>A\<rbrakk> \<xi> (two (give c \<xi> e (\<sigma> 0)) (give c \<xi> e t)))) \<longleftrightarrow>
        (\<exists>t'. istrue (\<lbrakk>A\<rbrakk> \<xi> (two (give c \<xi> e (\<sigma> 0)) t')))"
    using enabled_witness[OF A(2)] by metis
  then show ?case by (simp only: eval.simps replace.simps step o_apply)
next
  case (TSquare A v)
  then have "\<lbrakk>replace c e A\<rbrakk> \<xi> \<sigma> = \<lbrakk>A\<rbrakk> \<xi> (give c \<xi> e \<circ> \<sigma>)" "\<lbrakk>replace c e v\<rbrakk> \<xi> \<tau> = \<lbrakk>v\<rbrakk> \<xi> (give c \<xi> e \<circ> \<tau>)" for \<tau>
    unfolding replaceable.simps by blast+
  then show ?case by (simp only: eval.simps replace.simps suffix_comp)
next
  case (TBox F)
  then have "\<lbrakk>replace c e F\<rbrakk> \<xi> \<tau> = \<lbrakk>F\<rbrakk> \<xi> (give c \<xi> e \<circ> \<tau>)" for \<tau> unfolding replaceable.simps by blast
  then show ?case by (simp only: eval.simps replace.simps suffix_comp)
next
  case (TEE F)
  let ?g = "give c \<xi> e"
  have F: "si F" "replaceable (Suc c) (lift 0 e) F" using TEE.prems by simp_all
  have body: "holds \<xi> (replace (Suc c) (lift 0 e) F) (Ins 0 u \<rho>) = holds \<xi> F (Ins 0 u (?g \<circ> \<rho>))" for u \<rho>
    using TEE.IH[OF F(2)] TEE.prems(2) by (simp only: holds_def level_lift give_lift)
  have "holds \<xi> (TEE (replace (Suc c) (lift 0 e) F)) \<sigma> = holds \<xi> (TEE F) (?g \<circ> \<sigma>)"
  proof
    assume "holds \<xi> (TEE (replace (Suc c) (lift 0 e) F)) \<sigma>"
    then obtain \<rho> u where \<rho>: "\<sigma> \<approx> \<rho>" and u: "holds \<xi> F (Ins 0 u (?g \<circ> \<rho>))"
      by (auto simp only: holds_EE body)
    obtain f g where fg: "slowdown f" "slowdown g" "\<sigma> \<circ> f = \<rho> \<circ> g"
      using \<rho> stut_eq_iff_slowdown by blast
    have "?g \<circ> \<sigma> \<circ> f = ?g \<circ> \<rho> \<circ> g" using fg(3) by (metis comp_assoc)
    then have "?g \<circ> \<sigma> \<approx> ?g \<circ> \<rho>" using fg(1,2) stut_eq_iff_slowdown by blast
    then show "holds \<xi> (TEE F) (?g \<circ> \<sigma>)" using u unfolding holds_EE by blast
  next
    assume "holds \<xi> (TEE F) (?g \<circ> \<sigma>)"
    then obtain f u where f: "slowdown f" and u: "holds \<xi> F (Ins 0 u (?g \<circ> \<sigma> \<circ> f))"
      using holds_EE_slowdown[OF F(1)] by blast
    then have "holds \<xi> (replace (Suc c) (lift 0 e) F) (Ins 0 u (\<sigma> \<circ> f))" by (simp only: body comp_assoc)
    then show "holds \<xi> (TEE (replace (Suc c) (lift 0 e) F)) \<sigma>"
      unfolding holds_EE using stut_sym[OF stut_slowdown[OF f]] by blast
  qed
  then show ?case by (simp only: holds_def eval.simps replace.simps istrue_\<V>)
qed (simp_all only: eval.simps replace.simps)


subsection \<open>\<open>same\<close>\<close>

lemma list_match_iff: "list_match (map same es) fs \<longleftrightarrow> list_all2 same es fs"
proof (induction es arbitrary: fs)
  case (Cons e es) then show ?case by (cases fs) simp_all
qed simp

lemma list_same:
  assumes "\<And>e f. e \<in> set es \<Longrightarrow> same e f \<Longrightarrow> value e = value f" and "list_match (map same es) fs"
  shows "map value es = map value fs"
  using assms unfolding list_match_iff
  by (induction es arbitrary: fs) (auto simp: list_all2_Cons1)

theorem same_sound: "same e f \<Longrightarrow> \<lbrakk>e\<rbrakk> \<xi> \<sigma> = \<lbrakk>f\<rbrakk> \<xi> \<sigma>"
proof (induction e arbitrary: f \<xi> \<sigma>)
  case (TOp s es)
  then obtain fs where f: "f = TOp s fs" and fs: "list_match (map same es) fs" by (cases f) auto
  have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) fs" using TOp.IH fs by (rule list_same)
  then show ?case by (simp only: f eval.simps)
next
  case (TBind s n ds e)
  then obtain cs e' where f: "f = TBind s n cs e'" and cs: "list_match (map same ds) cs" and e': "same e e'"
    by (cases f) auto
  have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) cs" using TBind.IH(1) cs by (rule list_same)
  moreover have "\<lbrakk>e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e'\<rbrakk> \<xi>' \<sigma>" for \<xi>' using e' by (rule TBind.IH(2))
  ultimately show ?case by (simp only: f eval.simps)
next
  case (TEq a b)
  from TEq.prems obtain c d where f: "f = TEq c d" and "same a c \<and> same b d \<or> same a d \<and> same b c"
    by (cases f) auto
  then consider "\<lbrakk>a\<rbrakk> \<xi> \<sigma> = \<lbrakk>c\<rbrakk> \<xi> \<sigma>" "\<lbrakk>b\<rbrakk> \<xi> \<sigma> = \<lbrakk>d\<rbrakk> \<xi> \<sigma>" | "\<lbrakk>a\<rbrakk> \<xi> \<sigma> = \<lbrakk>d\<rbrakk> \<xi> \<sigma>" "\<lbrakk>b\<rbrakk> \<xi> \<sigma> = \<lbrakk>c\<rbrakk> \<xi> \<sigma>"
    using TEq.IH by blast
  then show ?case by cases (simp_all add: f eq_commute)
next
  case (TNot F)
  then obtain F' where f: "f = TNot F'" and "same F F'" by (cases f) auto
  then have "\<lbrakk>F\<rbrakk> \<xi> \<tau> = \<lbrakk>F'\<rbrakk> \<xi> \<tau>" for \<tau> using TNot.IH by blast
  then show ?case by (simp only: f eval.simps)
next
  case (TAnd F G)
  then obtain F' G' where f: "f = TAnd F' G'" and "same F F'" "same G G'" by (cases f) auto
  then have "\<lbrakk>F\<rbrakk> \<xi> \<tau> = \<lbrakk>F'\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<tau> = \<lbrakk>G'\<rbrakk> \<xi> \<tau>" for \<tau> using TAnd.IH by blast+
  then show ?case by (simp only: f eval.simps)
next
  case (TOr F G)
  then obtain F' G' where f: "f = TOr F' G'" and "same F F'" "same G G'" by (cases f) auto
  then have "\<lbrakk>F\<rbrakk> \<xi> \<tau> = \<lbrakk>F'\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<tau> = \<lbrakk>G'\<rbrakk> \<xi> \<tau>" for \<tau> using TOr.IH by blast+
  then show ?case by (simp only: f eval.simps)
next
  case (TImp F G)
  then obtain F' G' where f: "f = TImp F' G'" and "same F F'" "same G G'" by (cases f) auto
  then have "\<lbrakk>F\<rbrakk> \<xi> \<tau> = \<lbrakk>F'\<rbrakk> \<xi> \<tau>" "\<lbrakk>G\<rbrakk> \<xi> \<tau> = \<lbrakk>G'\<rbrakk> \<xi> \<tau>" for \<tau> using TImp.IH by blast+
  then show ?case by (simp only: f eval.simps)
next
  case (TPrime e)
  then obtain e' where f: "f = TPrime e'" and "same e e'" by (cases f) auto
  then have "\<lbrakk>e\<rbrakk> \<xi> \<tau> = \<lbrakk>e'\<rbrakk> \<xi> \<tau>" for \<tau> using TPrime.IH by blast
  then show ?case by (simp only: f eval.simps)
next
  case (TEnabled A)
  then obtain A' where f: "f = TEnabled A'" and "same A A'" by (cases f) auto
  then have "\<lbrakk>A\<rbrakk> \<xi> \<tau> = \<lbrakk>A'\<rbrakk> \<xi> \<tau>" for \<tau> using TEnabled.IH by blast
  then show ?case by (simp only: f eval.simps)
next
  case (TSquare A v)
  then obtain A' v' where f: "f = TSquare A' v'" and "same A A'" "same v v'" by (cases f) auto
  then have "\<lbrakk>A\<rbrakk> \<xi> \<tau> = \<lbrakk>A'\<rbrakk> \<xi> \<tau>" "\<lbrakk>v\<rbrakk> \<xi> \<tau> = \<lbrakk>v'\<rbrakk> \<xi> \<tau>" for \<tau> using TSquare.IH by blast+
  then show ?case by (simp only: f eval.simps)
next
  case (TBox F)
  then obtain F' where f: "f = TBox F'" and "same F F'" by (cases f) auto
  then have "\<lbrakk>F\<rbrakk> \<xi> \<tau> = \<lbrakk>F'\<rbrakk> \<xi> \<tau>" for \<tau> using TBox.IH by blast
  then show ?case by (simp only: f eval.simps)
next
  case (TEE F)
  then obtain F' where f: "f = TEE F'" and "same F F'" by (cases f) auto
  then have "\<lbrakk>F\<rbrakk> \<xi> \<tau> = \<lbrakk>F'\<rbrakk> \<xi> \<tau>" for \<tau> using TEE.IH by blast
  then show ?case by (simp only: f eval.simps)
next
  case (TVar i) then show ?case by (cases f) auto
next
  case (TRigid i) then show ?case by (cases f) auto
next
  case (TParam l k p) then show ?case by (cases f) auto
next
  case (TBool b) then show ?case by (cases f) auto
qed

corollary same_holds: "same F G \<Longrightarrow> holds \<xi> F \<sigma> = holds \<xi> G \<sigma>"
  unfolding holds_def by (simp add: same_sound)


subsection \<open>\<open>regroup\<close>\<close>

lemma eval_join_and: "\<lbrakk>join_and F G\<rbrakk> \<xi> \<sigma> = \<lbrakk>TAnd F G\<rbrakk> \<xi> \<sigma>"
  by (induction F G rule: join_and.induct) simp_all

lemma eval_join_or: "\<lbrakk>join_or F G\<rbrakk> \<xi> \<sigma> = \<lbrakk>TOr F G\<rbrakk> \<xi> \<sigma>"
  by (induction F G rule: join_or.induct) simp_all

theorem regroup_sound: "\<lbrakk>regroup e\<rbrakk> \<xi> \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<sigma>"
  by (induction e arbitrary: \<xi> \<sigma>) (simp_all add: eval_join_and eval_join_or comp_def cong: map_cong)

corollary regroup_holds: "holds \<xi> (regroup F) \<sigma> = holds \<xi> F \<sigma>"
  unfolding holds_def by (simp only: regroup_sound)

end

end
