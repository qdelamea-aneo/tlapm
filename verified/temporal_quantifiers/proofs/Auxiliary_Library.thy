(*  Title:   Auxiliary_Library.thy
    Content: sanity check: arrays of predictions, and stuttering before a step, proved from the semantics
*)

section \<open>Auxiliary variables: arrays of predictions, stuttering before a step\<close>

theory Auxiliary_Library
  imports TLA_EE.Auxiliary_Variables
begin

text \<open>
  As in \<open>Auxiliary_Variables\<close>, these are the statements of theorems that the TLA+ library derives from
  TRACE and INSERT.  Here they are proved from the definition of \<open>\<exists>\<exists>\<close>, independently of these axioms.
  \<open>v\<close> is any state function that does not contain the new variables.
\<close>

subsection \<open>Arrays of predictions\<close>

text \<open>
  \<open>Functions\<close> is the set \<open>[Index \<rightarrow> Values]\<close>.  Of the functions of TLA+ we use only that each choice of
  elements of \<open>Values\<close> for the elements of \<open>Index\<close> is one of them.  Theory \<open>TLA_Values\<close> shows that this is
  true of the sets of ZFC.
\<close>

locale tla_functions =
  fixes app :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (\<open>_\<lbrakk>_\<rbrakk>\<close> [1000, 0] 1000)
    and Index Values Functions :: "'v set"
  assumes function_exists:
    "(\<And>d. d \<in> Index \<Longrightarrow> f d \<in> Values) \<Longrightarrow> \<exists>p \<in> Functions. \<forall>d \<in> Index. p\<lbrakk>d\<rbrakk> = f d"
begin

text \<open>
\<^verbatim>\<open>
  Possible(v)    == /\ Values # {}
                    /\ [][\A d \in Index : Uses(d, v, v') => \E i \in Values : Good(d, i, v, v')]_v
  Prophecy(v, p) == /\ p \in [Index -> Values]
                    /\ [][/\ v' # v
                          /\ p' \in [Index -> Values]
                          /\ \A d \in Index : IF Uses(d, v, v') THEN Good(d, p[d], v, v')
                                                                ELSE p'[d] = p[d]]_<<p, v>>
\<close>
\<close>

definition Possible_Array where
  "Possible_Array Uses Good v = (Init (\<lambda>s. Values \<noteq> {}) \<^bold>\<and>
     \<box>[\<lambda>s s'. \<forall>d\<in>Index. Uses d (v s) (v s') \<longrightarrow> (\<exists>i\<in>Values. Good d i (v s) (v s'))]_v)"

definition Prophecy_Array where
  "Prophecy_Array Uses Good v p = (Init (\<lambda>s. s p \<in> Functions) \<^bold>\<and>
     \<box>[\<lambda>s s'. v s' \<noteq> v s \<and> s' p \<in> Functions \<and>
          (\<forall>d\<in>Index. if Uses d (v s) (v s') then Good d (s p)\<lbrakk>d\<rbrakk> (v s) (v s') else (s' p)\<lbrakk>d\<rbrakk> = (s p)\<lbrakk>d\<rbrakk>)
       ]_(\<lambda>s. (s p, v s)))"

theorem Prophecy_Array_exists:
  fixes v :: "('x, 'v, 'a) statefun"
  assumes v: "independent_sf {p} v"
  shows "\<turnstile> Possible_Array Uses Good v \<^bold>\<longrightarrow>
           (\<^bold>\<exists>\<^bold>\<exists>p: Prophecy_Array Uses Good v p)"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume possible: "\<sigma> \<Turnstile> Possible_Array Uses Good v"
  define u where "u n = v (\<sigma> n)" for n
  text \<open>\<open>use d n\<close>: step \<open>n\<close> uses the prediction for \<open>d\<close>.  \<open>next_use d n k\<close>: \<open>k\<close> is the first such step from \<open>n\<close> on.\<close>
  define "use" where "use d n \<longleftrightarrow> u (Suc n) \<noteq> u n \<and> Uses d (u n) (u (Suc n))" for d n
  define next_use where "next_use d n k \<longleftrightarrow> n \<le> k \<and> use d k \<and> (\<forall>j. n \<le> j \<and> j < k \<longrightarrow> \<not> use d j)" for d n k
  define good where "good d n i \<longleftrightarrow> i \<in> Values \<and> (\<forall>k. next_use d n k \<longrightarrow> Good d i (u k) (u (Suc k)))" for d n i
  have nonempty: "Values \<noteq> {}"
    and answer: "d \<in> Index \<Longrightarrow> use d k \<Longrightarrow> \<exists>i\<in>Values. Good d i (u k) (u (Suc k))" for d k
    using possible unfolding Possible_Array_def Conj_def sat_Always_Step square_def use_def u_def
    by (simp add: Init_def, blast)
  have ex_good: "\<exists>i. good d n i" if d: "d \<in> Index" for d n
  proof (cases "\<exists>k. next_use d n k")
    case True
    then obtain k where k: "next_use d n k" by blast
    then have unique: "next_use d n k' \<Longrightarrow> k' = k" for k'
      unfolding next_use_def by (meson linorder_neqE_nat)
    obtain i where "i \<in> Values" "Good d i (u k) (u (Suc k))"
      using answer[OF d] k next_use_def by blast
    then have "good d n i" unfolding good_def using unique by blast
    then show ?thesis by blast
  next
    case False
    then show ?thesis using nonempty unfolding good_def by blast
  qed
  define Q where "Q n = (\<lambda>d. SOME i. good d n i)" for n
  have good_Q: "good d n (Q n d)" if "d \<in> Index" for d n
    unfolding Q_def using ex_good[OF that] by (rule someI_ex)
  have used: "Good d (Q n d) (u n) (u (Suc n))" if "d \<in> Index" "use d n" for d n
  proof -
    have "next_use d n n" using that(2) by (auto simp: next_use_def)
    then show ?thesis using good_Q[OF that(1), of n] unfolding good_def by blast
  qed
  have kept: "Q (Suc n) d = Q n d" if "\<not> use d n" for d n
  proof -
    have "next_use d (Suc n) k \<longleftrightarrow> next_use d n k" for k
      using that unfolding next_use_def by (metis Suc_leD le_antisym not_less_eq_eq)
    then have "good d (Suc n) = good d n" by (simp add: good_def fun_eq_iff)
    then show ?thesis by (simp add: Q_def)
  qed
  define F where "F q = (SOME a. a \<in> Functions \<and> (\<forall>d\<in>Index. a\<lbrakk>d\<rbrakk> = q d))" for q
  have F: "F (Q n) \<in> Functions \<and> (\<forall>d\<in>Index. (F (Q n))\<lbrakk>d\<rbrakk> = Q n d)" for n
    unfolding F_def
  proof (rule someI_ex)
    show "\<exists>a. a \<in> Functions \<and> (\<forall>d\<in>Index. a\<lbrakk>d\<rbrakk> = Q n d)"
      using function_exists[of "Q n"] good_Q by (auto simp: good_def)
  qed
  have same: "F (Q (Suc n)) = F (Q n)" if "u (Suc n) = u n" for n
  proof -
    have "Q (Suc n) d = Q n d" for d by (rule kept) (simp add: use_def that)
    then have "Q (Suc n) = Q n" by (rule ext)
    then show ?thesis by simp
  qed
  define \<tau> where "\<tau> n = (\<sigma> n)(p := F (Q n))" for n
  have p [simp]: "\<tau> n p = F (Q n)" for n by (simp add: \<tau>_def)
  have v [simp]: "v (\<tau> n) = u n" for n
    unfolding u_def by (rule independent_sfD[OF v]) (simp add: \<tau>_def equal_except_def)
  have "\<tau> \<Turnstile> Prophecy_Array Uses Good v p"
    unfolding Prophecy_Array_def Conj_def sat_Always_Step square_def
  proof (intro conjI allI)
    show "\<tau> \<Turnstile> Init (\<lambda>s. s p \<in> Functions)" using F by (simp add: Init_def)
    fix n
    show "(v (\<tau> (Suc n)) \<noteq> v (\<tau> n) \<and> \<tau> (Suc n) p \<in> Functions \<and>
           (\<forall>d\<in>Index. if Uses d (v (\<tau> n)) (v (\<tau> (Suc n)))
              then Good d (\<tau> n p)\<lbrakk>d\<rbrakk> (v (\<tau> n)) (v (\<tau> (Suc n)))
              else (\<tau> (Suc n) p)\<lbrakk>d\<rbrakk> = (\<tau> n p)\<lbrakk>d\<rbrakk>)) \<or>
          (\<tau> (Suc n) p, v (\<tau> (Suc n))) = (\<tau> n p, v (\<tau> n))"
    proof (cases "u (Suc n) = u n")
      case True then show ?thesis using same by simp
    next
      case False
      have "if Uses d (u n) (u (Suc n)) then Good d (Q n d) (u n) (u (Suc n)) else Q (Suc n) d = Q n d"
        if "d \<in> Index" for d
        using used[OF that, of n] kept[of d n] False by (simp add: use_def)
      then show ?thesis using False F by simp
    qed
  qed
  moreover have "\<sigma> \<simeq>\<^bsub>{p}\<^esub> \<tau>" by (simp add: Equal_except_def equal_except_def \<tau>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>p: Prophecy_Array Uses Good v p)"
    unfolding EE_def using stut_refl by blast
qed

end


subsection \<open>Stuttering before a step\<close>

context tla_numbers
begin

text \<open>
\<^verbatim>\<open>
  BeforeInit(s, m)    == m \in Nat /\ s = m
  BeforeNext(x, s, m) == \/ s = 0 /\ x' # x /\ m = Count(x, x') /\ m' \in Nat /\ s' = m'
                         \/ s # 0 /\ x' = x /\ m' = m /\ s' = s - 1
  Before(x, s, m)     == /\ BeforeInit(s, m) /\ [][BeforeNext(x, s, m)]_<<s, m, x>> /\ []<>(s = 0)
\<close>
  The variable \<open>x\<close> of the module is the state function \<open>v\<close> here, and \<open>s\<close> is \<open>c\<close>.
\<close>

definition Before :: "('a \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> 'x \<Rightarrow> 'x \<Rightarrow> ('x, 'v) formula" where
  "Before Count v c m =
     (Init (\<lambda>s. s m \<in> Nat \<and> s c = s m) \<^bold>\<and>
      \<box>[\<lambda>s s'. s c = num 0 \<and> v s' \<noteq> v s \<and> s m = Count (v s) (v s') \<and> s' m \<in> Nat \<and> s' c = s' m \<or>
               s c \<noteq> num 0 \<and> v s' = v s \<and> s' m = s m \<and> s' c = s c \<ominus> num 1]_(\<lambda>s. (s c, s m, v s)) \<^bold>\<and>
      \<box>\<diamond>(Init (\<lambda>s. s c = num 0)))"

theorem StutterBefore:
  fixes v :: "('x, 'v, 'a) statefun"
  assumes v: "independent_sf {c, m} v" and cm: "c \<noteq> m"
  shows "\<turnstile> \<box>[\<lambda>s s'. Count (v s) (v s') \<in> Nat]_v \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>c: \<^bold>\<exists>\<^bold>\<exists>m: Before Count v c m)"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume nat: "\<sigma> \<Turnstile> \<box>[\<lambda>s s'. Count (v s) (v s') \<in> Nat]_v"
  define u where "u n = v (\<sigma> n)" for n
  define chg where "chg i \<longleftrightarrow> u (Suc i) \<noteq> u i" for i
  have "\<exists>k. chg i \<longrightarrow> Count (u i) (u (Suc i)) = num k" for i
    using nat unfolding sat_Always_Step square_def chg_def u_def by blast
  then obtain N where N: "chg i \<Longrightarrow> Count (u i) (u (Suc i)) = num (N i)" for i by metis
  text \<open>\<open>P i\<close>: the number of steps to insert before the next change of \<open>v\<close>, seen from state \<open>i\<close>;
    0 if there is none.  \<open>K i\<close>: the number of copies added after state \<open>i\<close>.\<close>
  define P where "P i = (if \<exists>k\<ge>i. chg k then N (LEAST k. i \<le> k \<and> chg k) else 0)" for i
  define K where "K i = (if chg i then N i else 0)" for i
  have P_chg: "P i = N i" if "chg i" for i
  proof -
    have "(LEAST k. i \<le> k \<and> chg k) = i" by (rule Least_equality) (use that in auto)
    then show ?thesis using that by (auto simp: P_def)
  qed
  have P_same: "P (Suc i) = P i" if "\<not> chg i" for i
  proof -
    have "Suc i \<le> k \<and> chg k \<longleftrightarrow> i \<le> k \<and> chg k" for k
      using that by (metis Suc_leD le_antisym not_less_eq_eq)
    then have eq: "(\<lambda>k. Suc i \<le> k \<and> chg k) = (\<lambda>k. i \<le> k \<and> chg k)" by (rule ext)
    show ?thesis by (simp only: P_def eq)
  qed
  have P_none: "P i = 0" if "\<not> (\<exists>k\<ge>i. chg k)" for i
    unfolding P_def by (rule if_not_P[OF that])
  define f where "f n = fst (copies K n)" for n
  define r where "r n = snd (copies K n)" for n
  have start: "f 0 = 0" "r 0 = K 0" by (simp_all add: f_def r_def)
  have jump: "r n = 0 \<Longrightarrow> f (Suc n) = Suc (f n) \<and> r (Suc n) = K (Suc (f n))" for n
    by (cases "copies K n") (simp add: f_def r_def)
  have down: "r n \<noteq> 0 \<Longrightarrow> f (Suc n) = f n \<and> r (Suc n) = r n - 1" for n
    by (cases "copies K n") (simp add: f_def r_def)
  have f: "slowdown f" using copies_slowdown[of K] by (simp add: f_def[abs_def])
  have r_chg: "r n \<noteq> 0 \<Longrightarrow> chg (f n)" for n
  proof (induction n)
    case 0 then show ?case by (simp add: start K_def split: if_splits)
  next
    case (Suc n) then show ?case
      using jump[of n] down[of n] by (cases "r n = 0") (auto simp: K_def split: if_splits)
  qed
  text \<open>The countdown takes place in the last state before the change; before, \<open>c\<close> is equal to \<open>m\<close>.\<close>
  define C where "C n = (if chg (f n) then r n else P (f n))" for n
  have C_new: "C n = P (f n)" if "r n = K (f n)" for n
    using that P_chg by (simp add: C_def K_def)
  define \<rho> where "\<rho> n = (\<sigma> (f n))(c := num (C n))" for n
  define \<tau> where "\<tau> n = (\<rho> n)(m := num (P (f n)))" for n
  have c [simp]: "\<tau> n c = num (C n)" for n using cm by (simp add: \<tau>_def \<rho>_def)
  have m [simp]: "\<tau> n m = num (P (f n))" for n by (simp add: \<tau>_def)
  have v [simp]: "v (\<tau> n) = u (f n)" for n
    unfolding u_def by (rule independent_sfD[OF v]) (simp add: \<tau>_def \<rho>_def equal_except_def)
  have "\<tau> \<Turnstile> Before Count v c m"
    unfolding Before_def Conj_def sat_Always_Step sat_Always_Eventually sat_suffix_Init square_def
  proof (intro conjI allI)
    show "\<tau> \<Turnstile> Init (\<lambda>s. s m \<in> Nat \<and> s c = s m)" using C_new[of 0] by (simp add: Init_def start)
    fix n
    show "(\<tau> n c = num 0 \<and> v (\<tau> (Suc n)) \<noteq> v (\<tau> n) \<and> \<tau> n m = Count (v (\<tau> n)) (v (\<tau> (Suc n))) \<and>
            \<tau> (Suc n) m \<in> Nat \<and> \<tau> (Suc n) c = \<tau> (Suc n) m \<or>
           \<tau> n c \<noteq> num 0 \<and> v (\<tau> (Suc n)) = v (\<tau> n) \<and> \<tau> (Suc n) m = \<tau> n m \<and> \<tau> (Suc n) c = \<tau> n c \<ominus> num 1) \<or>
          (\<tau> (Suc n) c, \<tau> (Suc n) m, v (\<tau> (Suc n))) = (\<tau> n c, \<tau> n m, v (\<tau> n))"
    proof (cases "r n = 0")
      case False
      have "chg (f n)" by (rule r_chg[OF False])
      then show ?thesis using False down[OF False] by (simp add: C_def)
    next
      case True
      note j = jump[OF True]
      have C': "C (Suc n) = P (Suc (f n))" using C_new[of "Suc n"] j by simp
      show ?thesis
      proof (cases "chg (f n)")
        case chg: True
        then have "u (Suc (f n)) \<noteq> u (f n)" "Count (u (f n)) (u (Suc (f n))) = num (P (f n))"
          using N P_chg by (simp_all add: chg_def)
        then show ?thesis using chg True j C' by (simp add: C_def)
      next
        case chg: False
        then have "u (Suc (f n)) = u (f n)" by (simp add: chg_def)
        then show ?thesis using chg j C' P_same[OF chg] by (simp add: C_def)
      qed
    qed
  next
    fix i
    show "\<exists>n\<ge>i. \<tau> n c = num 0"
    proof (cases "\<exists>k\<ge>f i. chg k")
      case False
      then have "C i = 0" using P_none by (auto simp: C_def)
      then show ?thesis by (intro exI[of _ i]) simp
    next
      case True
      then obtain k where k: "f i \<le> k" "chg k" by blast
      obtain n where n: "f n = k" "f (Suc n) = Suc k" using slowdown_crosses[OF f] by blast
      have "i \<le> n"
      proof (rule ccontr)
        assume "\<not> i \<le> n"
        then have "f (Suc n) \<le> f i" by (intro slowdown_mono[OF f]) simp
        then show False using n k by simp
      qed
      moreover have "r n = 0" using n down[of n] by (cases "r n = 0") simp_all
      ultimately show ?thesis using n k by (intro exI[of _ n]) (simp add: C_def)
    qed
  qed
  moreover have "\<rho> \<simeq>\<^bsub>{m}\<^esub> \<tau>" by (simp add: Equal_except_def equal_except_def \<tau>_def)
  ultimately have "\<rho> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>m: Before Count v c m)" unfolding EE_def using stut_refl by blast
  moreover have "\<sigma> \<circ> f \<simeq>\<^bsub>{c}\<^esub> \<rho>" by (simp add: Equal_except_def equal_except_def \<rho>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>c: \<^bold>\<exists>\<^bold>\<exists>m: Before Count v c m)"
    unfolding EE_def[of c] using stut_sym[OF stut_slowdown[OF f]] by blast
qed

end

end
