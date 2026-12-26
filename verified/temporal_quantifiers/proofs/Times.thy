(*  Title:   Times.thy
    Content: Expr.Temporal_props.compute_time is right: a formula that gets the time Always
             stays true
*)

section \<open>The time \<open>Always\<close>\<close>

theory Times
  imports TLA_EE_Checker.Closed_Formulas
begin

subsection \<open>Prefixes\<close>

text \<open>\<open>prepend n \<sigma> \<rho>\<close>: the first \<open>n\<close> elements of \<open>\<sigma>\<close>, then \<open>\<rho>\<close>.\<close>

definition prepend :: "nat \<Rightarrow> (nat \<Rightarrow> 's) \<Rightarrow> (nat \<Rightarrow> 's) \<Rightarrow> (nat \<Rightarrow> 's)"
  where "prepend n \<sigma> \<rho> = (\<lambda>i. if i < n then \<sigma> i else \<rho> (i - n))"

lemma prepend_suffix [simp]: "(prepend n \<sigma> \<rho>)\<^bsup>+n\<^esup> = \<rho>"
  by (simp add: prepend_def suffix_def)

lemma slowdown_prepend:
  assumes f: "slowdown f"
  shows "slowdown (prepend n (\<lambda>i. i) (\<lambda>i. n + f i))"
proof (rule slowdownI)
  show "prepend n (\<lambda>i. i) (\<lambda>i. n + f i) 0 = 0"
    using slowdown_0[OF f] by (simp add: prepend_def)
  show "prepend n (\<lambda>i. i) (\<lambda>i. n + f i) (Suc i) = prepend n (\<lambda>i. i) (\<lambda>i. n + f i) i \<or>
        prepend n (\<lambda>i. i) (\<lambda>i. n + f i) (Suc i) = Suc (prepend n (\<lambda>i. i) (\<lambda>i. n + f i) i)" for i
  proof (cases "i < n")
    case True
    then show ?thesis using slowdown_0[OF f] by (cases "Suc i = n") (auto simp: prepend_def)
  next
    case False
    then show ?thesis using slowdown_step[OF f, of "i - n"] by (simp add: prepend_def Suc_diff_le)
  qed
  show "\<exists>i. m \<le> prepend n (\<lambda>i. i) (\<lambda>i. n + f i) i" for m
  proof -
    obtain i where "f i = m" using slowdown_reaches[OF f] by blast
    then show ?thesis by (intro exI[of _ "n + i"]) (simp add: prepend_def)
  qed
qed

lemma stut_prepend:
  assumes "\<sigma>\<^bsup>+n\<^esup> \<approx> \<rho>"
  shows "\<sigma> \<approx> prepend n \<sigma> \<rho>"
proof -
  obtain f g where f: "slowdown f" and g: "slowdown g" and eq: "\<sigma>\<^bsup>+n\<^esup> \<circ> f = \<rho> \<circ> g"
    using assms stut_eq_iff_slowdown by blast
  have "\<sigma> (n + f i) = \<rho> (g i)" for i using fun_cong[OF eq, of i] by (simp add: suffix_def add.commute)
  then have "\<sigma> \<circ> prepend n (\<lambda>i. i) (\<lambda>i. n + f i) =
      prepend n \<sigma> \<rho> \<circ> prepend n (\<lambda>i. i) (\<lambda>i. n + g i)"
    by (auto simp: prepend_def fun_eq_iff)
  then show ?thesis
    unfolding stut_eq_iff_slowdown using slowdown_prepend[OF f, of n] slowdown_prepend[OF g, of n] by blast
qed

lemma Ins_prepend: "Ins 0 (prepend n v w) (prepend n \<sigma> \<rho>) = prepend n (Ins 0 v \<sigma>) (Ins 0 w \<rho>)"
  by (auto simp: Ins_def prepend_def fun_eq_iff)


subsection \<open>The function\<close>

text \<open>
  \<open>always True F\<close> is what \<open>box_closure\<close> computes for \<open>F\<close>, and \<open>always False F\<close> what it computes for a
  negative position.  \<open>\<diamond>F\<close> is \<open>\<not>\<box>\<not>F\<close>, \<open>F \<equiv> G\<close> a conjunction of two implications, and
  \<open>\<forall>\<forall>x: F\<close> is \<open>\<not>\<exists>\<exists>x: \<not>F\<close>, so their rules are special cases.
\<close>

primrec always :: "bool \<Rightarrow> tm \<Rightarrow> bool" where
  "always p (TVar i) = False"
| "always p (TRigid i) = True"
| "always p (TParam l k q) = False"
| "always p (TBool b) = True"
| "always p (TOp s es) = (level (TOp s es) = 0)"
| "always p (TBind s n ds e) = (level (TBind s n ds e) = 0)"
| "always p (TEq a b) = (level (TEq a b) = 0)"
| "always p (TNot F) = always (\<not> p) F"
| "always p (TAnd F G) = (always p F \<and> always p G)"
| "always p (TOr F G) = (always p F \<and> always p G)"
| "always p (TImp F G) = (always (\<not> p) F \<and> always p G)"
| "always p (TPrime F) = always p F"
| "always p (TEnabled A) = False"
| "always p (TSquare A v) = False"
| "always p (TBox F) = (p \<or> always p F)"
| "always p (TEE F) = always p F"

lemma always_abbreviations:
  "always p (mk_dia F) = (\<not> p \<or> always p F)"
  "always p (mk_AA F) = always p F"
  by (simp_all add: mk_dia_def mk_AA_def)

context tla_interpretation
begin

text \<open>If the truth value is \<open>p\<close> now, it is \<open>p\<close> at all later times.\<close>

theorem always_sound:
  assumes "always p F" and "holds \<xi> F \<sigma> = p"
  shows "holds \<xi> F (\<sigma>\<^bsup>+n\<^esup>) = p"
  using assms
proof (induction F arbitrary: p \<xi> \<sigma> n)
  case (TOp s es)
  then show ?case
    using level_0[of "TOp s es" \<xi> "\<sigma>\<^bsup>+n\<^esup>" \<sigma>] by (simp only: always.simps holds_def)
next
  case (TBind s m ds e)
  then show ?case
    using level_0[of "TBind s m ds e" \<xi> "\<sigma>\<^bsup>+n\<^esup>" \<sigma>] by (simp only: always.simps holds_def)
next
  case (TEq a b)
  then show ?case
    using level_0[of "TEq a b" \<xi> "\<sigma>\<^bsup>+n\<^esup>" \<sigma>] by (simp only: always.simps holds_def)
next
  case (TNot F)
  then show ?case using TNot.IH[of "\<not> p" \<xi> \<sigma> n] by auto
next
  case (TAnd F G)
  show ?case
    using TAnd.prems TAnd.IH(1)[of p \<xi> \<sigma> n] TAnd.IH(2)[of p \<xi> \<sigma> n] by (cases p) auto
next
  case (TOr F G)
  show ?case
    using TOr.prems TOr.IH(1)[of p \<xi> \<sigma> n] TOr.IH(2)[of p \<xi> \<sigma> n] by (cases p) auto
next
  case (TImp F G)
  show ?case
    using TImp.prems TImp.IH(1)[of "\<not> p" \<xi> \<sigma> n] TImp.IH(2)[of p \<xi> \<sigma> n] by (cases p) auto
next
  case (TPrime F)
  have "holds \<xi> (TPrime F) \<tau> = holds \<xi> F (\<tau>\<^bsup>+1\<^esup>)" for \<tau> by (simp add: holds_def)
  then show ?case
    using TPrime.prems TPrime.IH[of p \<xi> "\<sigma>\<^bsup>+1\<^esup>" n] by (simp add: suffix_suffix add.commute)
next
  case (TBox F)
  have box: "holds \<xi> (TBox F) \<tau> \<longleftrightarrow> (\<forall>m. holds \<xi> F (\<tau>\<^bsup>+m\<^esup>))" for \<tau> by (simp add: holds_def)
  show ?case
  proof (cases p)
    case True
    then show ?thesis using TBox.prems(2) unfolding box by (simp add: suffix_suffix)
  next
    case False
    then have F: "always False F" using TBox.prems(1) by simp
    from False TBox.prems(2) obtain m where m: "holds \<xi> F (\<sigma>\<^bsup>+m\<^esup>) = False" unfolding box by blast
    have "holds \<xi> F ((\<sigma>\<^bsup>+m\<^esup>)\<^bsup>+n\<^esup>) = False" by (rule TBox.IH[OF F m])
    then have "holds \<xi> F ((\<sigma>\<^bsup>+n\<^esup>)\<^bsup>+m\<^esup>) = False" by (simp add: suffix_suffix add.commute)
    then show ?thesis using False unfolding box by blast
  qed
next
  case (TEE F)
  then have F: "always p F" by simp
  show ?case
  proof (cases p)
    case True
    with TEE.prems(2) obtain \<rho> u where \<rho>: "\<sigma> \<approx> \<rho>" and u: "holds \<xi> F (Ins 0 u \<rho>) = p"
      unfolding holds_EE by blast
    obtain m where m: "\<sigma>\<^bsup>+n\<^esup> \<approx> \<rho>\<^bsup>+m\<^esup>" using stut_suffix[OF \<rho>] by blast
    have "holds \<xi> F (Ins 0 (u\<^bsup>+m\<^esup>) (\<rho>\<^bsup>+m\<^esup>)) = p"
      unfolding Ins_suffix[symmetric] by (rule TEE.IH[OF F u])
    then show ?thesis using m True unfolding holds_EE by blast
  next
    case False
    have "holds \<xi> (TEE F) \<sigma>" if later: "holds \<xi> (TEE F) (\<sigma>\<^bsup>+n\<^esup>)"
    proof -
      from later obtain \<rho> u where \<rho>: "\<sigma>\<^bsup>+n\<^esup> \<approx> \<rho>" and u: "holds \<xi> F (Ins 0 u \<rho>)"
        unfolding holds_EE by blast
      let ?\<tau> = "Ins 0 (prepend n undefined u) (prepend n \<sigma> \<rho>)"
      have "?\<tau>\<^bsup>+n\<^esup> = Ins 0 u \<rho>" by (simp only: Ins_prepend prepend_suffix)
      then have "holds \<xi> F ?\<tau>" using TEE.IH[OF F, of \<xi> ?\<tau> n] u False by metis
      then show ?thesis unfolding holds_EE using stut_prepend[OF \<rho>] by blast
    qed
    then show ?thesis using TEE.prems(2) False by blast
  qed
qed (simp_all add: holds_def)

corollary always_box:
  assumes "always True F" shows "holds \<xi> (TBox F) \<sigma> = holds \<xi> F \<sigma>"
proof
  assume "holds \<xi> (TBox F) \<sigma>"
  then have "holds \<xi> F (\<sigma>\<^bsup>+0\<^esup>)" by (simp add: holds_def del: suffix_0)
  then show "holds \<xi> F \<sigma>" by simp
next
  assume "holds \<xi> F \<sigma>"
  then have "holds \<xi> F (\<sigma>\<^bsup>+n\<^esup>)" for n using always_sound[OF assms, of \<xi> \<sigma> n] by simp
  then show "holds \<xi> (TBox F) \<sigma>" by (simp add: holds_def)
qed

end

end
