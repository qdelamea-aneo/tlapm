(*  Title:   Syntax_Soundness.thy
    Content: the functions of the theory Syntax do what their names say
*)

section \<open>Soundness of the functions on the syntax\<close>

theory Syntax_Soundness
  imports Evaluation
begin

context tla_interpretation
begin

subsection \<open>\<open>si\<close>: insensitivity to stuttering\<close>

text \<open>
  \<open>\<sigma> \<circ> f\<close>, for a slowdown \<open>f\<close>, is \<open>\<sigma>\<close> with additional stuttering steps.  If \<open>si F\<close>, then \<open>F\<close> has
  the same value in both.
\<close>

theorem si_sound: "si F \<Longrightarrow> slowdown f \<Longrightarrow> \<lbrakk>F\<rbrakk> \<xi> (\<sigma> \<circ> f) = \<lbrakk>F\<rbrakk> \<xi> \<sigma>"
proof (induction F arbitrary: \<xi> \<sigma> f)
  case (TOp s es)
  have "\<lbrakk>e\<rbrakk> \<xi> (\<sigma> \<circ> f) = \<lbrakk>e\<rbrakk> \<xi> \<sigma>" if "e \<in> set es" for e
    by (rule TOp.IH[OF that]) (use TOp.prems that in simp_all)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> (\<sigma> \<circ> f)) es = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es" by (intro map_cong refl)
  then show ?case by (simp only: eval.simps)
next
  case (TBind s n ds e)
  have "\<lbrakk>e\<rbrakk> \<xi> (\<sigma> \<circ> f) = \<lbrakk>e\<rbrakk> \<xi> \<sigma>" if "e \<in> set ds" for e
    by (rule TBind.IH(1)[OF that]) (use TBind.prems that in simp_all)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> (\<sigma> \<circ> f)) ds = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds" by (intro map_cong refl)
  moreover have "\<lbrakk>e\<rbrakk> \<xi>' (\<sigma> \<circ> f) = \<lbrakk>e\<rbrakk> \<xi>' \<sigma>" for \<xi>'
    by (rule TBind.IH(2)) (use TBind.prems in simp_all)
  ultimately show ?case by (simp only: eval.simps)
next
  case (TPrime e)
  then have "level e = 0" by simp
  then show ?case unfolding eval.simps by (rule level_0)
next
  case (TBox F)
  have "insensitive (holds \<xi> (TBox F))"
  proof (cases "si F")
    case True
    then have "insensitive (holds \<xi> F)"
      unfolding insensitive_iff_slowdown holds_def by (metis TBox.IH)
    then show ?thesis unfolding denotes_connectives by (rule insensitive_Always)
  next
    case False
    then have "is_square F" using TBox.prems by simp
    then obtain A v where F: "F = TSquare A v" and l: "level A \<le> 2" "level v \<le> 1" by (cases F) auto
    show ?thesis unfolding F denotes_connectives denotes_square[OF l] by (rule insensitive_Box_Act)
  qed
  then have "holds \<xi> (TBox F) (\<sigma> \<circ> f) = holds \<xi> (TBox F) \<sigma>"
    using TBox.prems(2) by (rule insensitiveD)
  then show ?case by (simp only: holds_def eval.simps istrue_\<V>)
next
  case (TEE F)
  have "\<sigma> \<circ> f \<approx> \<rho> \<longleftrightarrow> \<sigma> \<approx> \<rho>" for \<rho>
    using stut_slowdown[OF TEE.prems(2), of \<sigma>] stut_sym stut_trans by metis
  then show ?case by (simp only: eval.simps)
qed (simp_all add: slowdown_0)

corollary si_insensitive: "si F \<Longrightarrow> insensitive (holds \<xi> F)"
  unfolding insensitive_iff_slowdown holds_def by (metis si_sound)

lemma si_stut: "si F \<Longrightarrow> \<sigma> \<approx> \<rho> \<Longrightarrow> holds \<xi> F \<sigma> = holds \<xi> F \<rho>"
  using si_insensitive[of F \<xi>] by (simp add: insensitive_def)

text \<open>For an insensitive body it is enough to add stuttering steps to \<open>\<sigma>\<close>.\<close>

lemma holds_EE_slowdown:
  assumes F: "si F"
  shows "holds \<xi> (TEE F) \<sigma> \<longleftrightarrow> (\<exists>f u. slowdown f \<and> holds \<xi> F (Ins 0 u (\<sigma> \<circ> f)))"
proof
  assume "holds \<xi> (TEE F) \<sigma>"
  then obtain \<rho> u where \<rho>: "\<sigma> \<approx> \<rho>" and u: "holds \<xi> F (Ins 0 u \<rho>)" by (auto simp: holds_EE)
  obtain f g where fg: "slowdown f" "slowdown g" "\<sigma> \<circ> f = \<rho> \<circ> g"
    using \<rho> stut_eq_iff_slowdown by blast
  have "holds \<xi> F (Ins 0 u \<rho> \<circ> g)" using u si_sound[OF F fg(2)] by (simp add: holds_def)
  then have "holds \<xi> F (Ins 0 (u \<circ> g) (\<sigma> \<circ> f))" by (simp only: Ins_comp fg(3))
  then show "\<exists>f u. slowdown f \<and> holds \<xi> F (Ins 0 u (\<sigma> \<circ> f))" using fg(1) by blast
next
  assume "\<exists>f u. slowdown f \<and> holds \<xi> F (Ins 0 u (\<sigma> \<circ> f))"
  then show "holds \<xi> (TEE F) \<sigma>" unfolding holds_EE using stut_slowdown stut_sym by blast
qed

text \<open>
  The quantifier of the syntax is the one of the semantic layer.  There the bound variable is an
  ordinary variable, which also has a value in \<open>\<sigma>\<close>; that value, \<open>w\<close>, is irrelevant.  This is
  where the condition that the body is insensitive is needed.
\<close>

theorem denotes_EE:
  assumes F: "si F"
  shows "holds \<xi> (TEE F) \<sigma> = (Ins 0 w \<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>0: holds \<xi> F))"
proof -
  have "Ins 0 w \<sigma> \<circ> f \<simeq>\<^bsub>{0}\<^esub> \<tau> \<longleftrightarrow> (\<exists>u. \<tau> = Ins 0 u (\<sigma> \<circ> f))" for f \<tau>
  proof
    assume eq: "Ins 0 w \<sigma> \<circ> f \<simeq>\<^bsub>{0}\<^esub> \<tau>"
    have "\<tau> n = ins 0 (\<tau> n 0) (\<sigma> (f n))" for n
      using eq by (auto simp: Equal_except_def equal_except_def Ins_def ins_def fun_eq_iff)
    then have "\<tau> = Ins 0 (\<lambda>n. \<tau> n 0) (\<sigma> \<circ> f)" unfolding Ins_def comp_def by (rule ext)
    then show "\<exists>u. \<tau> = Ins 0 u (\<sigma> \<circ> f)" by blast
  next
    assume "\<exists>u. \<tau> = Ins 0 u (\<sigma> \<circ> f)"
    then show "Ins 0 w \<sigma> \<circ> f \<simeq>\<^bsub>{0}\<^esub> \<tau>"
      by (auto simp: Equal_except_def equal_except_def Ins_def ins_def)
  qed
  then show ?thesis
    unfolding holds_EE_slowdown[OF F] EE_is_EE_set EE_set_iff_slowdown[OF si_insensitive[OF F]]
    by metis
qed


subsection \<open>\<open>lift\<close>: entering the scope of a variable\<close>

text \<open>A lifted term does not depend on the new variable; it has the value that it had outside.\<close>

lemma outer_Ins: "c \<le> k \<Longrightarrow> outer (Suc k) (seen l (Ins c w \<sigma>)) = outer k (seen l \<sigma>)"
  by (cases l) (auto simp: outer_def Ins_def ins_def two_def fun_eq_iff)

text \<open>If two behaviors are equivalent, they are also equivalent after a variable is removed from both.\<close>

lemma stut_Ins:
  assumes "Ins c w \<sigma> \<approx> \<rho>"
  obtains w' \<rho>' where "\<rho> = Ins c w' \<rho>'" and "\<sigma> \<approx> \<rho>'"
proof
  obtain f g where fg: "slowdown f" "slowdown g" "Ins c w \<sigma> \<circ> f = \<rho> \<circ> g"
    using assms stut_eq_iff_slowdown by blast
  define \<rho>' where "\<rho>' = (\<lambda>n. del c (\<rho> n))"
  show "\<rho> = Ins c (\<lambda>n. \<rho> n c) \<rho>'" by (simp add: \<rho>'_def Ins_def)
  have "\<sigma> \<circ> f = \<rho>' \<circ> g"
  proof
    fix n
    have "Ins c w \<sigma> (f n) = \<rho> (g n)" using fun_cong[OF fg(3), of n] by simp
    then have "del c (Ins c w \<sigma> (f n)) = del c (\<rho> (g n))" by simp
    then show "(\<sigma> \<circ> f) n = (\<rho>' \<circ> g) n" by (simp add: \<rho>'_def Ins_state)
  qed
  then show "\<sigma> \<approx> \<rho>'" using fg stut_eq_iff_slowdown by blast
qed

theorem lift_sound: "wf c e \<Longrightarrow> \<lbrakk>lift c e\<rbrakk> \<xi> (Ins c w \<sigma>) = \<lbrakk>e\<rbrakk> \<xi> \<sigma>"
proof (induction e arbitrary: c \<xi> w \<sigma>)
  case (TVar i) then show ?case by (simp add: Ins_def ins_def)
next
  case (TParam l k p) then show ?case by (simp add: outer_Ins)
next
  case (TOp s es)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> (Ins c w \<sigma>)) (map (lift c) es) = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es" by simp
  then show ?case by (simp only: eval.simps lift.simps)
next
  case (TBind s n ds e)
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> (Ins c w \<sigma>)) (map (lift c) ds) = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds" by simp
  moreover have "\<lbrakk>lift c e\<rbrakk> \<xi>' (Ins c w \<sigma>) = \<lbrakk>e\<rbrakk> \<xi>' \<sigma>" for \<xi>' using TBind by simp
  ultimately show ?case by (simp only: eval.simps lift.simps)
next
  case (TEnabled A)
  have "\<lbrakk>lift c A\<rbrakk> \<xi> (two (ins c (w 0) (\<sigma> 0)) t) = \<lbrakk>A\<rbrakk> \<xi> (two (\<sigma> 0) (del c t))" for t
  proof -
    have "two (ins c (w 0) (\<sigma> 0)) t = Ins c (two (w 0) (t c)) (two (\<sigma> 0) (del c t))"
      by (simp flip: two_ins)
    then show ?thesis using TEnabled by simp
  qed
  moreover have "(\<exists>t. istrue (\<lbrakk>A\<rbrakk> \<xi> (two (\<sigma> 0) (del c t)))) \<longleftrightarrow> (\<exists>t. istrue (\<lbrakk>A\<rbrakk> \<xi> (two (\<sigma> 0) t)))"
    using del_ins by metis
  ultimately show ?case by (simp add: Ins_state)
next
  case (TEE F)
  then have F: "si F" "wf (Suc c) F" by simp_all
  have lifted: "\<lbrakk>lift (Suc c) F\<rbrakk> \<xi> (Ins 0 u (Ins c w' \<sigma>')) = \<lbrakk>F\<rbrakk> \<xi> (Ins 0 u \<sigma>')" for u w' \<sigma>'
    using TEE.IH[OF F(2)] by (simp only: Ins_Ins)
  have "holds \<xi> (TEE (lift (Suc c) F)) (Ins c w \<sigma>) = holds \<xi> (TEE F) \<sigma>"
  proof
    assume "holds \<xi> (TEE (lift (Suc c) F)) (Ins c w \<sigma>)"
    then obtain \<rho> u where \<rho>: "Ins c w \<sigma> \<approx> \<rho>" and u: "holds \<xi> (lift (Suc c) F) (Ins 0 u \<rho>)"
      by (auto simp: holds_EE)
    from \<rho> obtain w' \<rho>' where "\<rho> = Ins c w' \<rho>'" and "\<sigma> \<approx> \<rho>'" by (rule stut_Ins)
    moreover from this(1) have "holds \<xi> F (Ins 0 u \<rho>')" using u lifted by (metis holds_def)
    ultimately show "holds \<xi> (TEE F) \<sigma>" unfolding holds_EE by blast
  next
    assume "holds \<xi> (TEE F) \<sigma>"
    then obtain f u where f: "slowdown f" and u: "holds \<xi> F (Ins 0 u (\<sigma> \<circ> f))"
      using holds_EE_slowdown[OF F(1)] by blast
    have "holds \<xi> (lift (Suc c) F) (Ins 0 u (Ins c w \<sigma> \<circ> f))"
      using u lifted by (simp add: Ins_comp holds_def)
    then show "holds \<xi> (TEE (lift (Suc c) F)) (Ins c w \<sigma>)"
      unfolding holds_EE using stut_sym[OF stut_slowdown[OF f]] by blast
  qed
  then show ?case by (simp add: holds_def)
qed (simp_all add: Ins_suffix)

lemma level_lift [simp]: "level (lift c e) = level e"
  by (induction e arbitrary: c) (simp_all add: comp_def cong: map_cong)

lemma level_rlift [simp]: "level (rlift c n e) = level e"
  by (induction e arbitrary: c) (simp_all add: comp_def cong: map_cong)

lemma is_square_lift [simp]: "is_square (lift c F) = is_square F"
  by (cases F) simp_all

lemma si_lift [simp]: "si (lift c e) = si e"
  by (induction e arbitrary: c) simp_all

lemma wf_lift: "wf d e \<Longrightarrow> wf d (lift c e)"
  by (induction e arbitrary: c d) simp_all

lemma level_wf: "level e \<le> 2 \<Longrightarrow> wf 0 e"
  by (induction e) (auto simp: prime_level_le split: if_splits)

text \<open>For rigid identifiers: \<open>\<xi>'\<close> is \<open>\<xi>\<close> with \<open>n\<close> more values, inserted at place \<open>c\<close>.\<close>

lemma rlift_sound:
  "(\<And>i. i < c \<Longrightarrow> \<xi>' i = \<xi> i) \<Longrightarrow> (\<And>i. c \<le> i \<Longrightarrow> \<xi>' (i + n) = \<xi> i) \<Longrightarrow>
   \<lbrakk>rlift c n e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<sigma>"
proof (induction e arbitrary: c \<xi> \<xi>' \<sigma>)
  case (TOp s es)
  have "\<lbrakk>rlift c n e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<sigma>" if "e \<in> set es" for e
    using TOp.IH[OF that] TOp.prems by blast
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi>' \<sigma>) (map (rlift c n) es) = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) es" by simp
  then show ?case by (simp only: eval.simps rlift.simps)
next
  case (TBind s m ds e)
  have "\<lbrakk>rlift c n e\<rbrakk> \<xi>' \<sigma> = \<lbrakk>e\<rbrakk> \<xi> \<sigma>" if "e \<in> set ds" for e
    using TBind.IH(1)[OF that] TBind.prems by blast
  then have "map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi>' \<sigma>) (map (rlift c n) ds) = map (\<lambda>e. \<lbrakk>e\<rbrakk> \<xi> \<sigma>) ds" by simp
  moreover have "\<lbrakk>rlift (c + m) n e\<rbrakk> (bind m v \<xi>') \<sigma> = \<lbrakk>e\<rbrakk> (bind m v \<xi>) \<sigma>" for v
  proof (rule TBind.IH(2))
    show "bind m v \<xi>' i = bind m v \<xi> i" if "i < c + m" for i
      using that TBind.prems(1)[of "i - m"] by (auto simp: bind_def)
    show "bind m v \<xi>' (i + n) = bind m v \<xi> i" if "c + m \<le> i" for i
      using that TBind.prems(2)[of "i - m"] by (auto simp: bind_def)
  qed
  ultimately show ?case by (simp only: eval.simps rlift.simps)
next
  case (TEq a b)
  have "\<lbrakk>rlift c n a\<rbrakk> \<xi>' \<sigma> = \<lbrakk>a\<rbrakk> \<xi> \<sigma>" "\<lbrakk>rlift c n b\<rbrakk> \<xi>' \<sigma> = \<lbrakk>b\<rbrakk> \<xi> \<sigma>" using TEq by blast+
  then show ?case by (simp only: eval.simps rlift.simps)
next
  case (TNot F)
  have "\<lbrakk>rlift c n F\<rbrakk> \<xi>' \<tau> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" for \<tau> using TNot by blast
  then show ?case by simp
next
  case (TAnd F G)
  have "\<lbrakk>rlift c n F\<rbrakk> \<xi>' \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<sigma>" "\<lbrakk>rlift c n G\<rbrakk> \<xi>' \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<sigma>" using TAnd by blast+
  then show ?case by (simp only: eval.simps rlift.simps)
next
  case (TOr F G)
  have "\<lbrakk>rlift c n F\<rbrakk> \<xi>' \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<sigma>" "\<lbrakk>rlift c n G\<rbrakk> \<xi>' \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<sigma>" using TOr by blast+
  then show ?case by (simp only: eval.simps rlift.simps)
next
  case (TImp F G)
  have "\<lbrakk>rlift c n F\<rbrakk> \<xi>' \<sigma> = \<lbrakk>F\<rbrakk> \<xi> \<sigma>" "\<lbrakk>rlift c n G\<rbrakk> \<xi>' \<sigma> = \<lbrakk>G\<rbrakk> \<xi> \<sigma>" using TImp by blast+
  then show ?case by (simp only: eval.simps rlift.simps)
next
  case (TPrime e)
  have "\<lbrakk>rlift c n e\<rbrakk> \<xi>' \<tau> = \<lbrakk>e\<rbrakk> \<xi> \<tau>" for \<tau> using TPrime by blast
  then show ?case by simp
next
  case (TEnabled A)
  have "\<lbrakk>rlift c n A\<rbrakk> \<xi>' \<tau> = \<lbrakk>A\<rbrakk> \<xi> \<tau>" for \<tau> using TEnabled by blast
  then show ?case by simp
next
  case (TSquare A v)
  have "\<lbrakk>rlift c n A\<rbrakk> \<xi>' \<tau> = \<lbrakk>A\<rbrakk> \<xi> \<tau>" "\<lbrakk>rlift c n v\<rbrakk> \<xi>' \<tau> = \<lbrakk>v\<rbrakk> \<xi> \<tau>" for \<tau> using TSquare by blast+
  then show ?case by simp
next
  case (TBox F)
  have "\<lbrakk>rlift c n F\<rbrakk> \<xi>' \<tau> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" for \<tau> using TBox by blast
  then show ?case by simp
next
  case (TEE F)
  have "\<lbrakk>rlift c n F\<rbrakk> \<xi>' \<tau> = \<lbrakk>F\<rbrakk> \<xi> \<tau>" for \<tau> using TEE by blast
  then show ?case by simp
qed simp_all

end

end
