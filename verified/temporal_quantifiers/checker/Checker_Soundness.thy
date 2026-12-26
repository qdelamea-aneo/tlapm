(*  Title:   Checker_Soundness.thy
    Content: an obligation that the checker accepts is valid
*)

section \<open>Soundness of the rule checker\<close>

theory Checker_Soundness
  imports Checker
begin

context tla_interpretation
begin

subsection \<open>The meaning of an obligation\<close>

text \<open>
  \<open>Inss [u\<^sub>1, \<dots>, u\<^sub>k] \<beta>\<close> is a \<^emph>\<open>variant\<close> of \<open>\<beta>\<close>: the same behavior, state by state, with \<open>k\<close>
  additional variables that take the values \<open>u\<^sub>1, \<dots>, u\<^sub>k\<close>.
\<close>

fun Inss :: "(nat \<Rightarrow> 'v) list \<Rightarrow> (nat, 'v) behavior \<Rightarrow> (nat, 'v) behavior" where
  "Inss [] \<beta> = \<beta>"
| "Inss (u # us) \<beta> = Inss us (Ins 0 u \<beta>)"

text \<open>\<open>\<beta>\<close> satisfies all the assumptions of \<open>\<Gamma>\<close>, hidden or not.\<close>

definition satisfies_assumptions :: "(nat \<Rightarrow> 'v) \<Rightarrow> hyp list \<Rightarrow> (nat, 'v) behavior \<Rightarrow> bool"
  where "satisfies_assumptions \<xi> \<Gamma> \<beta> \<longleftrightarrow> (\<forall>F \<in> set (assumptions \<Gamma>). holds \<xi> F \<beta>)"

text \<open>
  The fact \<open>ASSUME P\<^sub>1, \<dots>, NEW VARIABLE x\<^sub>1, \<dots>, x\<^sub>k, H\<^sub>1, \<dots> PROVE C\<close> is true of \<open>\<beta>\<close>: if the \<open>P\<^sub>i\<close> are, then
  every variant of \<open>\<beta>\<close> that satisfies the \<open>H\<^sub>i\<close> satisfies \<open>C\<close>.
\<close>

definition fact_holds ::
    "(nat \<Rightarrow> 'v) \<Rightarrow> tm list \<Rightarrow> nat \<Rightarrow> tm list \<Rightarrow> tm \<Rightarrow> (nat, 'v) behavior \<Rightarrow> bool" where
  "fact_holds \<xi> ps k hs c \<beta> \<longleftrightarrow> (\<forall>p \<in> set ps. holds \<xi> p \<beta>) \<longrightarrow>
     (\<forall>us. length us = k \<longrightarrow> (\<forall>h \<in> set hs. holds \<xi> h (Inss us \<beta>)) \<longrightarrow> holds \<xi> c (Inss us \<beta>))"

text \<open>
  \<^bold>\<open>What the theorem asks of the proof manager.\<close>  A fact may be marked \<open>Derived\<close> only if it is true of
  \<^emph>\<open>every\<close> behavior that satisfies the assumptions of the obligation, not only of the behavior that the proof
  is about.  A theorem of the module and a step proved in the same context have this property
  (\<open>proved_step_is_derived\<close> below).  An assumption, whatever its form, has not.
\<close>

definition derived_facts_ok :: "(nat \<Rightarrow> 'v) \<Rightarrow> hyp list \<Rightarrow> bool" where
  "derived_facts_ok \<xi> \<Gamma> \<longleftrightarrow> (\<forall>ps k hs c. Derived ps k hs c \<in> set \<Gamma> \<longrightarrow>
     (\<forall>\<beta>. satisfies_assumptions \<xi> \<Gamma> \<beta> \<longrightarrow> fact_holds \<xi> ps k hs c \<beta>))"

fun valid_obligation :: "(nat \<Rightarrow> 'v) \<Rightarrow> obligation \<Rightarrow> bool" where
  "valid_obligation \<xi> (Obligation \<Gamma> G) \<longleftrightarrow> (\<forall>\<sigma>. satisfies_assumptions \<xi> \<Gamma> \<sigma> \<longrightarrow> holds \<xi> G \<sigma>)"


subsection \<open>Facts\<close>

definition all_hold :: "(nat \<Rightarrow> 'v) \<Rightarrow> tm list \<Rightarrow> (nat, 'v) behavior \<Rightarrow> bool"
  where "all_hold \<xi> Fs \<sigma> \<longleftrightarrow> (\<forall>F \<in> set Fs. holds \<xi> F \<sigma>)"

lemma all_hold_simps [simp]:
  "all_hold \<xi> [] \<sigma>"
  "all_hold \<xi> (F # Fs) \<sigma> \<longleftrightarrow> holds \<xi> F \<sigma> \<and> all_hold \<xi> Fs \<sigma>"
  "all_hold \<xi> (Fs @ Gs) \<sigma> \<longleftrightarrow> all_hold \<xi> Fs \<sigma> \<and> all_hold \<xi> Gs \<sigma>"
  by (auto simp: all_hold_def)

lemma conjuncts_sound: "all_hold \<xi> (conjuncts F) \<sigma> \<longleftrightarrow> holds \<xi> F \<sigma>"
  by (induction F rule: conjuncts.induct) simp_all

lemma conjuncts_list: "all_hold \<xi> (concat (map conjuncts Fs)) \<sigma> \<longleftrightarrow> all_hold \<xi> Fs \<sigma>"
  by (induction Fs) (simp_all add: conjuncts_sound)

lemma readings_sound:
  "(as, g) \<in> set (readings F) \<Longrightarrow> holds \<xi> F \<sigma> \<longleftrightarrow> (all_hold \<xi> as \<sigma> \<longrightarrow> holds \<xi> g \<sigma>)"
  by (induction F arbitrary: as rule: readings.induct) (auto simp: conjuncts_sound)

lemma among_sound: "among F Fs \<Longrightarrow> all_hold \<xi> Fs \<sigma> \<Longrightarrow> holds \<xi> F \<sigma>"
  by (auto simp: among_def list_ex_iff all_hold_def dest: same_holds)

lemma among_all:
  "list_all (\<lambda>F. among F Fs) Gs \<Longrightarrow> all_hold \<xi> Fs \<sigma> \<Longrightarrow> all_hold \<xi> Gs \<sigma>"
  by (auto simp: list_all_iff all_hold_def intro: among_sound[unfolded all_hold_def])

lemma fire_sound:
  assumes av: "all_hold \<xi> av \<sigma>" and F: "holds \<xi> F \<sigma>"
  shows "all_hold \<xi> (fire av F) \<sigma>"
proof (cases "\<exists>A C. F = TImp A C")
  case False
  then have "fire av F = []" by (cases F) auto
  then show ?thesis by simp
next
  case True
  then obtain A C where F': "F = TImp A C" by blast
  show ?thesis
  proof (cases "list_all (\<lambda>a. among a av) (conjuncts A)")
    case True
    then have "holds \<xi> A \<sigma>" using among_all[OF _ av] conjuncts_sound by blast
    then have "all_hold \<xi> (conjuncts C) \<sigma>" using F by (simp add: F' conjuncts_sound)
    then show ?thesis by (auto simp: F' all_hold_def)
  next
    case False then show ?thesis by (simp add: F')
  qed
qed

lemma closure_sound: "all_hold \<xi> av \<sigma> \<Longrightarrow> all_hold \<xi> (closure n av) \<sigma>"
proof (induction n arbitrary: av)
  case (Suc n)
  have "all_hold \<xi> (concat (map (fire av) av)) \<sigma>"
    using fire_sound[OF Suc.prems] Suc.prems unfolding all_hold_def by fastforce
  then show ?case using Suc by (simp add: Let_def)
qed simp

lemma holds_foldr: "holds \<xi> (foldr TImp Hs c) \<sigma> \<longleftrightarrow> (all_hold \<xi> Hs \<sigma> \<longrightarrow> holds \<xi> c \<sigma>)"
  by (induction Hs) auto

text \<open>At every behavior that satisfies the assumptions and the antecedents, the available facts hold.\<close>

lemma available_sound:
  assumes D: "derived_facts_ok \<xi> \<Gamma>" and \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>" and as: "all_hold \<xi> as \<sigma>"
  shows "all_hold \<xi> (available \<Gamma> as) \<sigma>"
proof -
  have "all_hold \<xi> (plain_fact h) \<sigma>" if h: "h \<in> set \<Gamma>" for h
  proof (cases h)
    case (Assumed u F)
    then have "F \<in> set (assumptions \<Gamma>)" using h by (force simp: assumptions_def)
    then show ?thesis using \<sigma> by (simp add: Assumed satisfies_assumptions_def conjuncts_sound)
  next
    case (Derived ps k hs c)
    then have "fact_holds \<xi> ps k hs c \<sigma>" using D \<sigma> h unfolding derived_facts_ok_def by blast
    then have "k = 0 \<Longrightarrow> all_hold \<xi> (ps @ hs) \<sigma> \<Longrightarrow> holds \<xi> c \<sigma>"
      unfolding fact_holds_def all_hold_def by (metis Inss.simps(1) list.size(3) UnCI set_append)
    then show ?thesis by (simp add: Derived conjuncts_sound holds_foldr)
  qed
  then have "all_hold \<xi> (concat (map plain_fact \<Gamma>)) \<sigma>" unfolding all_hold_def by auto
  then show ?thesis unfolding available_def Let_def using as by (intro closure_sound) simp
qed

lemma sequents_sound:
  assumes D: "derived_facts_ok \<xi> \<Gamma>" and \<beta>: "satisfies_assumptions \<xi> \<Gamma> \<beta>"
    and s: "(ps, k, hs, c) \<in> set (sequents \<Gamma>)"
    and ps: "all_hold \<xi> ps \<beta>" and us: "length us = k" and hs: "all_hold \<xi> hs (Inss us \<beta>)"
  shows "holds \<xi> c (Inss us \<beta>)"
proof -
  from s obtain h where h: "h \<in> set \<Gamma>" "(ps, k, hs, c) \<in> set (sequent h)" by (auto simp: sequents_def)
  then obtain ps' hs' as c' where h': "h = Derived ps' k hs' c'"
    and ps': "ps = concat (map conjuncts ps')" and hs': "hs = concat (map conjuncts hs') @ as"
    and c': "(as, c) \<in> set (readings c')"
    by (cases h rule: hyp.exhaust) auto
  have "fact_holds \<xi> ps' k hs' c' \<beta>" using D \<beta> h(1) unfolding h' derived_facts_ok_def by blast
  moreover have "all_hold \<xi> ps' \<beta>" using ps by (simp only: ps' conjuncts_list)
  moreover have "all_hold \<xi> hs' (Inss us \<beta>)" and as: "all_hold \<xi> as (Inss us \<beta>)"
    using hs by (simp_all only: hs' conjuncts_list all_hold_simps)
  ultimately have "holds \<xi> c' (Inss us \<beta>)" using us unfolding fact_holds_def all_hold_def by blast
  then show ?thesis using readings_sound[OF c'] as by blast
qed


subsection \<open>Several bound variables\<close>

lemma Inss_append: "Inss (us @ [u]) \<beta> = Ins 0 u (Inss us \<beta>)"
  by (induction us arbitrary: \<beta>) simp_all

lemma lifts_wf: "wf 0 F \<Longrightarrow> wf 0 (lifts k F)"
  by (induction k) (simp_all add: wf_lift)

lemma lifts_sound: "wf 0 F \<Longrightarrow> length us = k \<Longrightarrow> \<lbrakk>lifts k F\<rbrakk> \<xi> (Inss us \<beta>) = \<lbrakk>F\<rbrakk> \<xi> \<beta>"
proof (induction k arbitrary: us)
  case (Suc k)
  then obtain us' u where us: "us = us' @ [u]" "length us' = k"
    by (metis length_Suc_conv_rev)
  have "\<lbrakk>lifts (Suc k) F\<rbrakk> \<xi> (Inss us \<beta>) = \<lbrakk>lifts k F\<rbrakk> \<xi> (Inss us' \<beta>)"
    unfolding us(1) Inss_append lifts.simps by (rule lift_sound[OF lifts_wf[OF Suc.prems(1)]])
  then show ?case using Suc.IH[OF Suc.prems(1) us(2)] by simp
qed simp

lemma ee_body_intro:
  "ee_body k G = Some F \<Longrightarrow> length us = k \<Longrightarrow> holds \<xi> F (Inss us \<sigma>) \<Longrightarrow> holds \<xi> G \<sigma>"
proof (induction k G arbitrary: us \<sigma> rule: ee_body.induct)
  case (2 k G)
  then obtain u us' where us: "us = u # us'" "length us' = k" by (cases us) auto
  have "holds \<xi> G (Ins 0 u \<sigma>)" by (rule "2.IH"[OF _ us(2)]) (use "2.prems" us in simp_all)
  then show ?case unfolding holds_EE using stut_refl by blast
qed simp_all

lemma ee_body_elim:
  "ee_body k G = Some F \<Longrightarrow> holds \<xi> G \<sigma> \<Longrightarrow>
     \<exists>\<rho> us. \<sigma> \<approx> \<rho> \<and> length us = k \<and> holds \<xi> F (Inss us \<rho>)"
proof (induction k G arbitrary: \<sigma> rule: ee_body.induct)
  case (1 G)
  then show ?case by (intro exI[of _ \<sigma>] exI[of _ "[]"]) simp
next
  case (2 k G)
  then obtain \<rho> u where \<rho>: "\<sigma> \<approx> \<rho>" "holds \<xi> G (Ins 0 u \<rho>)" unfolding holds_EE by blast
  then obtain \<rho>' and us :: "(nat \<Rightarrow> 'v) list" where \<rho>': "Ins 0 u \<rho> \<approx> \<rho>'" "length us = k" "holds \<xi> F (Inss us \<rho>')"
    using "2.IH" "2.prems"(1) by fastforce
  from \<rho>'(1) obtain u' \<rho>'' where "\<rho>' = Ins 0 u' \<rho>''" "\<rho> \<approx> \<rho>''" by (rule stut_Ins)
  then have "\<sigma> \<approx> \<rho>'' \<and> length (u' # us) = Suc k \<and> holds \<xi> F (Inss (u' # us) \<rho>'')"
    using \<rho> \<rho>' stut_trans by auto
  then show ?case by blast
qed simp_all

lemma aa_body_intro:
  "aa_body k G = Some F \<Longrightarrow>
     (\<And>\<rho> us. \<sigma> \<approx> \<rho> \<Longrightarrow> length us = k \<Longrightarrow> holds \<xi> F (Inss us \<rho>)) \<Longrightarrow> holds \<xi> G \<sigma>"
proof (induction k G arbitrary: \<sigma> rule: aa_body.induct)
  case (1 G)
  then show ?case using "1.prems"(2)[OF stut_refl, of "[]"] by simp
next
  case (2 k G)
  have "holds \<xi> G (Ins 0 u \<rho>)" if \<rho>: "\<sigma> \<approx> \<rho>" for \<rho> u
  proof (rule "2.IH")
    show "aa_body k G = Some F" using "2.prems"(1) by simp
    fix \<rho>' and us :: "(nat \<Rightarrow> 'v) list"
    assume "Ins 0 u \<rho> \<approx> \<rho>'" and us: "length us = k"
    then obtain u' \<rho>'' where \<rho>'': "\<rho>' = Ins 0 u' \<rho>''" "\<rho> \<approx> \<rho>''" by (elim stut_Ins)
    have "holds \<xi> F (Inss (u' # us) \<rho>'')"
      by (rule "2.prems"(2)) (use \<rho> \<rho>''(2) us stut_trans in auto)
    then show "holds \<xi> F (Inss us \<rho>')" by (simp add: \<rho>''(1))
  qed
  then show ?case using holds_AA[of \<xi> G \<sigma>] unfolding mk_AA_def by blast
qed simp_all

lemma allowed_sound:
  "allowed e F \<Longrightarrow> holds \<xi> (replace 0 e F) \<sigma> = holds \<xi> F (Ins 0 (state_of \<xi> e \<circ> \<sigma>) \<sigma>)"
  using replace_sound[of 0 e F \<xi> \<sigma>]
  by (simp add: allowed_def holds_def Ins_def give_def comp_def)

lemma ee_instance_sound: "ee_instance es G = Some F \<Longrightarrow> holds \<xi> F \<sigma> \<Longrightarrow> holds \<xi> G \<sigma>"
proof (induction es G rule: ee_instance.induct)
  case (2 e es G)
  then have e: "allowed e G" and "ee_instance es (replace 0 e G) = Some F" by (auto split: if_splits)
  then have "holds \<xi> (replace 0 e G) \<sigma>" using "2.IH" "2.prems"(2) by blast
  then have "holds \<xi> G (Ins 0 (state_of \<xi> e \<circ> \<sigma>) \<sigma>)" by (simp only: allowed_sound[OF e])
  then show ?case unfolding holds_EE using stut_refl by blast
qed simp_all

lemma aa_instance_sound: "aa_instance es G = Some F \<Longrightarrow> holds \<xi> G \<sigma> \<Longrightarrow> holds \<xi> F \<sigma>"
proof (induction es G rule: aa_instance.induct)
  case (2 e es G)
  then have e: "allowed e G" and F: "aa_instance es (replace 0 e G) = Some F"
    by (auto split: if_splits)
  have "holds \<xi> G (Ins 0 (state_of \<xi> e \<circ> \<sigma>) \<sigma>)"
    using "2.prems"(2) stut_refl[of \<sigma>] holds_AA[of \<xi> G \<sigma>] unfolding mk_AA_def by blast
  then have "holds \<xi> (replace 0 e G) \<sigma>" by (simp only: allowed_sound[OF e])
  then show ?case using "2.IH"[OF e F] by blast
qed simp_all


subsection \<open>The rules\<close>

lemma outside_sound:
  assumes "outside av k H" "all_hold \<xi> av \<beta>" "length us = k"
  shows "holds \<xi> H (Inss us \<beta>)"
proof -
  from assms(1) obtain F where F: "F \<in> set av" "same H (lifts k F)" "wf 0 F"
    by (auto simp: outside_def list_ex_iff)
  have "holds \<xi> F \<beta>" using F(1) assms(2) by (simp add: all_hold_def)
  then have "holds \<xi> (lifts k F) (Inss us \<beta>)" by (simp add: holds_def lifts_sound[OF F(3) assms(3)])
  then show ?thesis using same_holds[OF F(2)] by blast
qed

text \<open>If the assumptions and the antecedents are insensitive, they pass to equivalent behaviors.\<close>

lemma context_si_sound:
  assumes "context_si \<Gamma> as" "satisfies_assumptions \<xi> \<Gamma> \<sigma>" "all_hold \<xi> as \<sigma>" "\<sigma> \<approx> \<rho>"
  shows "satisfies_assumptions \<xi> \<Gamma> \<rho>" "all_hold \<xi> as \<rho>"
  using assms si_stut
  unfolding context_si_def satisfies_assumptions_def all_hold_def list_all_iff by auto

text \<open>Introduction with witnesses that are in the text: \<open>F[e/x]\<close> is available.\<close>

lemma EEIntro_sound:
  assumes chk: "check_reading (EEIntro es) \<Gamma> (as, g)"
    and D: "derived_facts_ok \<xi> \<Gamma>" and \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>" and as: "all_hold \<xi> as \<sigma>"
  shows "holds \<xi> g \<sigma>"
proof -
  from chk obtain F where F: "ee_instance es g = Some F"
    and av: "list_all (\<lambda>c. among c (map regroup (available \<Gamma> as))) (conjuncts (regroup F))"
    by (auto simp: Let_def split: option.splits)
  have "all_hold \<xi> (map regroup (available \<Gamma> as)) \<sigma>"
    using available_sound[OF D \<sigma> as] by (simp add: all_hold_def regroup_holds)
  then have "holds \<xi> (regroup F) \<sigma>" using among_all[OF av] by (simp only: conjuncts_sound)
  then have "holds \<xi> F \<sigma>" by (simp only: regroup_holds)
  with F show ?thesis by (rule ee_instance_sound)
qed

text \<open>
  Introduction from a sequent: the variant in which every \<open>x\<^sub>i\<close> has the value of \<open>e\<^sub>i\<close> in every state
  satisfies the hypotheses \<open>\<box>(x\<^sub>i = e\<^sub>i)\<close>.
\<close>

lemma Inss_suffix: "(Inss us \<beta>)\<^bsup>+n\<^esup> = Inss (map (\<lambda>u. u\<^bsup>+n\<^esup>) us) (\<beta>\<^bsup>+n\<^esup>)"
  by (induction us arbitrary: \<beta>) (simp_all add: Ins_suffix)

lemma Inss_value: "i < length us \<Longrightarrow> Inss us \<beta> n (length us - Suc i) = (us ! i) n"
proof (induction us rule: rev_induct)
  case (snoc u us)
  show ?case
  proof (cases "i = length us")
    case True then show ?thesis by (simp add: Inss_append Ins_def ins_def)
  next
    case False
    then have "i < length us" using snoc.prems by simp
    then show ?thesis using snoc.IH by (simp add: Inss_append Ins_def ins_def nth_append)
  qed
qed simp

lemma names_sound:
  assumes H: "names es H" and es: "list_all (\<lambda>e. level e \<le> 1) es"
  shows "holds \<xi> H (Inss (map (\<lambda>e. state_of \<xi> e \<circ> \<sigma>) es) \<sigma>)"
proof -
  let ?us = "map (\<lambda>e. state_of \<xi> e \<circ> \<sigma>) es"
  from H obtain i where i: "i < length es"
    and H: "same H (TBox (TEq (TVar (length es - Suc i)) (lifts (length es) (es ! i))))"
    by (auto simp: names_def list_ex_iff)
  have l: "level (es ! i) \<le> 1" using es i by (simp add: list_all_length)
  have "\<lbrakk>lifts (length es) (es ! i)\<rbrakk> \<xi> ((Inss ?us \<sigma>)\<^bsup>+n\<^esup>) = state_of \<xi> (es ! i) (\<sigma> n)" for n
  proof -
    have "wf 0 (es ! i)" using l by (intro level_wf) simp
    then have "\<lbrakk>lifts (length es) (es ! i)\<rbrakk> \<xi> ((Inss ?us \<sigma>)\<^bsup>+n\<^esup>) = \<lbrakk>es ! i\<rbrakk> \<xi> (\<sigma>\<^bsup>+n\<^esup>)"
      unfolding Inss_suffix by (rule lifts_sound) simp
    then show ?thesis using eval_state[OF l] by (simp add: suffix_def)
  qed
  moreover have "((Inss ?us \<sigma>)\<^bsup>+n\<^esup>) 0 (length es - Suc i) = state_of \<xi> (es ! i) (\<sigma> n)" for n
    using Inss_value[of i ?us \<sigma> n] i by (simp add: suffix_def)
  ultimately show ?thesis by (simp add: same_holds[OF H])
qed

lemma EEIntroFrom_sound:
  assumes chk: "check_reading (EEIntroFrom es) \<Gamma> (as, g)"
    and D: "derived_facts_ok \<xi> \<Gamma>" and \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>" and as: "all_hold \<xi> as \<sigma>"
  shows "holds \<xi> g \<sigma>"
proof -
  let ?av = "available \<Gamma> as"
  from chk obtain F fs f ps hs c where F: "ee_body (length es) g = Some F"
    and es: "list_all (\<lambda>e. level e \<le> 1) es"
    and f: "(fs, f) \<in> set (readings F)" and s: "(ps, length es, hs, c) \<in> set (sequents \<Gamma>)"
    and c: "same c f" and ps: "list_all (\<lambda>p. among p ?av) ps"
    and hs: "\<forall>h \<in> set hs. among h fs \<or> names es h \<or> outside ?av (length es) h"
    by (auto simp: Let_def list_ex_iff list_all_iff split: option.splits)
  have av: "all_hold \<xi> ?av \<sigma>" using D \<sigma> as by (rule available_sound)
  define us where "us = map (\<lambda>e. state_of \<xi> e \<circ> \<sigma>) es"
  have us: "length us = length es" by (simp add: us_def)
  have "holds \<xi> f (Inss us \<sigma>)" if fs: "all_hold \<xi> fs (Inss us \<sigma>)"
  proof -
    have "holds \<xi> h (Inss us \<sigma>)" if "h \<in> set hs" for h
      using hs that among_sound[OF _ fs] names_sound[OF _ es] outside_sound[OF _ av us]
      unfolding us_def by blast
    then have "all_hold \<xi> hs (Inss us \<sigma>)" by (simp add: all_hold_def)
    then have "holds \<xi> c (Inss us \<sigma>)" by (rule sequents_sound[OF D \<sigma> s among_all[OF ps av] us])
    then show ?thesis by (simp only: same_holds[OF c])
  qed
  then have "holds \<xi> F (Inss us \<sigma>)" using readings_sound[OF f] by blast
  with F us show ?thesis by (rule ee_body_intro)
qed

text \<open>
  Elimination.  \<open>\<exists>\<exists>x: F\<close> provides a behavior \<open>\<rho>\<close>, equivalent to \<open>\<sigma>\<close>, and a variant of \<open>\<rho>\<close> that
  satisfies \<open>F\<close>.  The assumptions are insensitive, so they hold of \<open>\<rho>\<close>; so do the derived facts.
  This gives \<open>G\<close> for the variant, hence for \<open>\<rho>\<close>, hence for \<open>\<sigma>\<close>.
\<close>

lemma EEElim_sound:
  assumes chk: "check_reading EEElim \<Gamma> (as, g)"
    and D: "derived_facts_ok \<xi> \<Gamma>" and \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>" and as: "all_hold \<xi> as \<sigma>"
  shows "holds \<xi> g \<sigma>"
proof -
  let ?av = "available \<Gamma> as"
  from chk obtain ps k hs c a F where g: "si g" "wf 0 g" and ctx: "context_si \<Gamma> as"
    and s: "(ps, k, hs, c) \<in> set (sequents \<Gamma>)" and c: "same c (lifts k g)"
    and ps: "list_all (\<lambda>p. among p ?av) ps" and a: "a \<in> set ?av" and F: "ee_body k a = Some F"
    and hs: "\<forall>h \<in> set hs. among h (conjuncts F) \<or> outside ?av k h"
    by (auto simp: Let_def list_ex_iff list_all_iff split: option.splits)
  have "holds \<xi> a \<sigma>" using available_sound[OF D \<sigma> as] a by (simp add: all_hold_def)
  then obtain \<rho> us where \<rho>: "\<sigma> \<approx> \<rho>" and us: "length us = k" and F': "holds \<xi> F (Inss us \<rho>)"
    using ee_body_elim[OF F] by blast
  have \<Gamma>: "satisfies_assumptions \<xi> \<Gamma> \<rho>" and "all_hold \<xi> as \<rho>"
    using context_si_sound[OF ctx \<sigma> as \<rho>] by blast+
  then have av: "all_hold \<xi> ?av \<rho>" by (intro available_sound[OF D])
  have "all_hold \<xi> (conjuncts F) (Inss us \<rho>)" using F' by (simp only: conjuncts_sound)
  then have "all_hold \<xi> hs (Inss us \<rho>)"
    using hs among_sound outside_sound[OF _ av us] unfolding all_hold_def[of _ hs] by blast
  then have "holds \<xi> c (Inss us \<rho>)" by (rule sequents_sound[OF D \<Gamma> s among_all[OF ps av] us])
  then have "holds \<xi> (lifts k g) (Inss us \<rho>)" by (simp only: same_holds[OF c])
  then have "holds \<xi> g \<rho>" by (simp add: holds_def lifts_sound[OF g(2) us])
  then show ?thesis using si_stut[OF g(1) \<rho>] by blast
qed

lemma AAIntro_sound:
  assumes chk: "check_reading AAIntro \<Gamma> (as, g)"
    and D: "derived_facts_ok \<xi> \<Gamma>" and \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>" and as: "all_hold \<xi> as \<sigma>"
  shows "holds \<xi> g \<sigma>"
proof -
  let ?av = "available \<Gamma> as"
  from chk obtain ps k hs c F fs f where ctx: "context_si \<Gamma> as"
    and s: "(ps, k, hs, c) \<in> set (sequents \<Gamma>)" and ps: "list_all (\<lambda>p. among p ?av) ps"
    and F: "aa_body k g = Some F" and f: "(fs, f) \<in> set (readings F)" and c: "same c f"
    and hs: "\<forall>h \<in> set hs. among h fs \<or> outside ?av k h"
    by (auto simp: Let_def list_ex_iff list_all_iff split: option.splits)
  show ?thesis
  proof (rule aa_body_intro[OF F])
    fix \<rho> and us :: "(nat \<Rightarrow> 'v) list"
    assume \<rho>: "\<sigma> \<approx> \<rho>" and us: "length us = k"
    have \<Gamma>: "satisfies_assumptions \<xi> \<Gamma> \<rho>" and "all_hold \<xi> as \<rho>"
      using context_si_sound[OF ctx \<sigma> as \<rho>] by blast+
    then have av: "all_hold \<xi> ?av \<rho>" by (intro available_sound[OF D])
    have "holds \<xi> f (Inss us \<rho>)" if fs: "all_hold \<xi> fs (Inss us \<rho>)"
    proof -
      have "all_hold \<xi> hs (Inss us \<rho>)"
        using hs among_sound[OF _ fs] outside_sound[OF _ av us] unfolding all_hold_def[of _ hs] by blast
      then have "holds \<xi> c (Inss us \<rho>)" by (rule sequents_sound[OF D \<Gamma> s among_all[OF ps av] us])
      then show ?thesis by (simp only: same_holds[OF c])
    qed
    then show "holds \<xi> F (Inss us \<rho>)" using readings_sound[OF f] by blast
  qed
qed

lemma AAElim_sound:
  assumes chk: "check_reading (AAElim es) \<Gamma> (as, g)"
    and D: "derived_facts_ok \<xi> \<Gamma>" and \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>" and as: "all_hold \<xi> as \<sigma>"
  shows "holds \<xi> g \<sigma>"
proof -
  from chk obtain a F where a: "a \<in> set (available \<Gamma> as)" and F: "aa_instance es a = Some F"
    "same (regroup F) (regroup g)"
    by (auto simp: list_ex_iff split: option.splits)
  have "holds \<xi> a \<sigma>" using available_sound[OF D \<sigma> as] a by (simp add: all_hold_def)
  with F(1) have "holds \<xi> F \<sigma>" by (rule aa_instance_sound)
  then show ?thesis using same_holds[OF F(2)] by (simp only: regroup_holds)
qed


subsection \<open>The main theorem\<close>

text \<open>
  The two closed formulas need an interpretation in which numbers are numbers; that they are
  valid is proved in the theory \<open>Closed_Formulas\<close>.  Here it is a hypothesis.
\<close>

theorem check_sound:
  assumes accepted: "check r (Obligation \<Gamma> G)"
    and derived: "derived_facts_ok \<xi> \<Gamma>"
    and closed: "\<And>\<sigma>. holds \<xi> trace_formula \<sigma>" "\<And>\<sigma>. holds \<xi> insert_formula \<sigma>"
  shows "valid_obligation \<xi> (Obligation \<Gamma> G)"
  unfolding valid_obligation.simps
proof (intro allI impI)
  fix \<sigma>
  assume \<sigma>: "satisfies_assumptions \<xi> \<Gamma> \<sigma>"
  from accepted obtain as g where g: "(as, g) \<in> set (readings G)" and chk: "check_reading r \<Gamma> (as, g)"
    by (auto simp: list_ex_iff)
  have "holds \<xi> g \<sigma>" if as: "all_hold \<xi> as \<sigma>"
  proof (cases r)
    case (EEIntro es) with chk derived \<sigma> as show ?thesis by (metis EEIntro_sound)
  next
    case (EEIntroFrom es) with chk derived \<sigma> as show ?thesis by (metis EEIntroFrom_sound)
  next
    case EEElim with chk derived \<sigma> as show ?thesis by (metis EEElim_sound)
  next
    case AAIntro with chk derived \<sigma> as show ?thesis by (metis AAIntro_sound)
  next
    case (AAElim es) with chk derived \<sigma> as show ?thesis by (metis AAElim_sound)
  next
    case TraceAxiom with chk closed(1) show ?thesis using same_holds by auto
  next
    case InsertAxiom with chk closed(2) show ?thesis using same_holds by auto
  qed
  then show "holds \<xi> G \<sigma>" using readings_sound[OF g] by blast
qed


subsection \<open>The hypothesis on derived facts, for a proved step\<close>

text \<open>
  A step \<open>ASSUME NEW VARIABLE x\<^sub>1, \<dots>, x\<^sub>k, H\<^sub>1, \<dots> PROVE C\<close> is proved in the context \<open>\<Gamma>\<close> extended with
  the \<open>x\<^sub>i\<close> and the \<open>H\<^sub>i\<close>: its obligation is the sequent \<open>valid\<close> below, in which the assumptions of \<open>\<Gamma>\<close> are
  seen from inside the scope of the new variables.  If that sequent is valid, the step is a derived fact, provided
  that the assumptions are well-formed.  This is why the checker asks for well-formed assumptions
  whenever it uses such a fact.
\<close>

theorem proved_step_is_derived:
  assumes valid: "\<And>\<beta>. \<forall>F \<in> set (assumptions \<Gamma>). holds \<xi> (lifts k F) \<beta> \<Longrightarrow>
      \<forall>h \<in> set hs. holds \<xi> h \<beta> \<Longrightarrow> holds \<xi> c \<beta>"
    and wf: "\<forall>F \<in> set (assumptions \<Gamma>). wf 0 F"
    and \<beta>: "satisfies_assumptions \<xi> \<Gamma> \<beta>"
  shows "fact_holds \<xi> [] k hs c \<beta>"
  unfolding fact_holds_def
proof (intro impI allI)
  fix us :: "(nat \<Rightarrow> 'v) list"
  assume us: "length us = k" and hs: "\<forall>h \<in> set hs. holds \<xi> h (Inss us \<beta>)"
  have "\<forall>F \<in> set (assumptions \<Gamma>). holds \<xi> (lifts k F) (Inss us \<beta>)"
    using \<beta> wf us by (simp add: satisfies_assumptions_def holds_def lifts_sound)
  then show "holds \<xi> c (Inss us \<beta>)" using hs by (rule valid)
qed

end

end
