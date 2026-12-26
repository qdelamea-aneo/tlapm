(*  Title:   Auxiliary_Variables.thy
    Content: sanity check: history, prediction and stuttering variables, proved from the semantics
*)

section \<open>Auxiliary variables\<close>

theory Auxiliary_Variables
  imports Kernel_Axioms
begin

text \<open>
  These theorems are derived in TLA+ from TRACE and INSERT (modules \<^verbatim>\<open>AuxHistory\<close>,
  \<^verbatim>\<open>AuxPredict\<close>, \<^verbatim>\<open>AuxStutter\<close>).  Here they are proved directly from the definition of \<open>\<exists>\<exists>\<close>, with the
  same statements, as a check of these definitions and of those statements.  No other theory uses
  them.  \<open>v\<close> is any state function that does not contain the new variable, for instance a tuple.
\<close>

subsection \<open>History\<close>

text \<open>
\<^verbatim>\<open>
  Hist(v, h) == h = F(v) /\ [][v' # v /\ h' = G(v, v', h)]_<<h, v>>
\<close>
\<close>

definition Hist :: "('a \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> 'x \<Rightarrow> ('x, 'v) formula" where
  "Hist F G v h = (Init (\<lambda>s. s h = F (v s)) \<^bold>\<and>
                   \<box>[\<lambda>s s'. v s' \<noteq> v s \<and> s' h = G (v s) (v s') (s h)]_(\<lambda>s. (s h, v s)))"

fun history_values :: "('a \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'v \<Rightarrow> 'v) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'v" where
  "history_values F G u 0 = F (u 0)"
| "history_values F G u (Suc n) =
     (if u (Suc n) = u n then history_values F G u n
      else G (u n) (u (Suc n)) (history_values F G u n))"

theorem History:
  fixes v :: "('x, 'v, 'a) statefun"
  assumes v: "independent_sf {h} v"
  shows "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>h: Hist F G v h)"
proof (rule validI)
  fix \<sigma> :: "('x, 'v) behavior"
  define H where "H = history_values F G (\<lambda>n. v (\<sigma> n))"
  define \<tau> where "\<tau> n = (\<sigma> n)(h := H n)" for n
  have h [simp]: "\<tau> n h = H n" for n by (simp add: \<tau>_def)
  have v [simp]: "v (\<tau> n) = v (\<sigma> n)" for n
    by (rule independent_sfD[OF v]) (simp add: \<tau>_def equal_except_def)
  have "\<tau> \<Turnstile> Hist F G v h"
    unfolding Hist_def Conj_def sat_Always_Step square_def by (simp add: Init_def H_def)
  moreover have "\<sigma> \<simeq>\<^bsub>{h}\<^esub> \<tau>" by (simp add: Equal_except_def equal_except_def \<tau>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>h: Hist F G v h)" unfolding EE_def using stut_refl by blast
qed


subsection \<open>One prediction\<close>

text \<open>
  \<open>p\<close> predicts something about the next step that changes \<open>v\<close> and satisfies \<open>C\<close>.
\<^verbatim>\<open>
  Possible(v)   == Pi # {} /\ [][C(v, v') => \E i \in Pi : P(i, v, v')]_v
  Predict(v, p) == /\ p \in Pi
                   /\ [][/\ v' # v
                         /\ IF C(v, v') THEN P(p, v, v') /\ p' \in Pi ELSE p' = p]_<<p, v>>
\<close>
\<close>

definition Possible :: "'v set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('v \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
    ('x, 'v, 'a) statefun \<Rightarrow> ('x, 'v) formula" where
  "Possible Pi C P v = (Init (\<lambda>s. Pi \<noteq> {}) \<^bold>\<and>
     \<box>[\<lambda>s s'. C (v s) (v s') \<longrightarrow> (\<exists>i\<in>Pi. P i (v s) (v s'))]_v)"

definition Predict :: "'v set \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> ('v \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow>
    ('x, 'v, 'a) statefun \<Rightarrow> 'x \<Rightarrow> ('x, 'v) formula" where
  "Predict Pi C P v p = (Init (\<lambda>s. s p \<in> Pi) \<^bold>\<and>
     \<box>[\<lambda>s s'. v s' \<noteq> v s \<and>
          (if C (v s) (v s') then P (s p) (v s) (v s') \<and> s' p \<in> Pi else s' p = s p)]_(\<lambda>s. (s p, v s)))"

theorem Prediction:
  fixes v :: "('x, 'v, 'a) statefun"
  assumes v: "independent_sf {p} v"
  shows "\<turnstile> Possible Pi C P v \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>p: Predict Pi C P v p)"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume possible: "\<sigma> \<Turnstile> Possible Pi C P v"
  define u where "u n = v (\<sigma> n)" for n
  text \<open>\<open>use n\<close>: step \<open>n\<close> uses the prediction.  \<open>next_use n k\<close>: \<open>k\<close> is the first such step from \<open>n\<close> on.\<close>
  define "use" where "use n \<longleftrightarrow> u (Suc n) \<noteq> u n \<and> C (u n) (u (Suc n))" for n
  define next_use where "next_use n k \<longleftrightarrow> n \<le> k \<and> use k \<and> (\<forall>j. n \<le> j \<and> j < k \<longrightarrow> \<not> use j)" for n k
  define good where "good n i \<longleftrightarrow> i \<in> Pi \<and> (\<forall>k. next_use n k \<longrightarrow> P i (u k) (u (Suc k)))" for n i
  have nonempty: "Pi \<noteq> {}"
    and answer: "use k \<Longrightarrow> \<exists>i\<in>Pi. P i (u k) (u (Suc k))" for k
    using possible unfolding Possible_def Conj_def sat_Always_Step square_def use_def u_def
    by (simp add: Init_def, blast)
  have ex_good: "\<exists>i. good n i" for n
  proof (cases "\<exists>k. next_use n k")
    case True
    then obtain k where k: "next_use n k" by blast
    then have unique: "next_use n k' \<Longrightarrow> k' = k" for k'
      unfolding next_use_def by (meson linorder_neqE_nat)
    obtain i where "i \<in> Pi" "P i (u k) (u (Suc k))" using answer k next_use_def by blast
    then have "good n i" unfolding good_def using unique by blast
    then show ?thesis by blast
  next
    case False
    then show ?thesis using nonempty unfolding good_def by blast
  qed
  define Q where "Q n = (SOME i. good n i)" for n
  have good_Q: "good n (Q n)" for n unfolding Q_def using ex_good by (rule someI_ex)
  then have Q_Pi: "Q n \<in> Pi" for n by (simp add: good_def)
  have used: "P (Q n) (u n) (u (Suc n))" if "use n" for n
  proof -
    have "next_use n n" using that by (auto simp: next_use_def)
    then show ?thesis using good_Q[of n] unfolding good_def by blast
  qed
  text \<open>A step that does not use the prediction does not change what a good prediction is.\<close>
  have kept: "Q (Suc n) = Q n" if "\<not> use n" for n
  proof -
    have "next_use (Suc n) k \<longleftrightarrow> next_use n k" for k
      using that unfolding next_use_def by (metis Suc_leD le_antisym not_less_eq_eq)
    then have "good (Suc n) = good n" by (simp add: good_def fun_eq_iff)
    then show ?thesis by (simp add: Q_def)
  qed
  define \<tau> where "\<tau> n = (\<sigma> n)(p := Q n)" for n
  have p [simp]: "\<tau> n p = Q n" for n by (simp add: \<tau>_def)
  have v [simp]: "v (\<tau> n) = u n" for n
    unfolding u_def by (rule independent_sfD[OF v]) (simp add: \<tau>_def equal_except_def)
  have "\<tau> \<Turnstile> Predict Pi C P v p"
    unfolding Predict_def Conj_def sat_Always_Step square_def
    using Q_Pi used kept by (auto simp: Init_def use_def)
  moreover have "\<sigma> \<simeq>\<^bsub>{p}\<^esub> \<tau>" by (simp add: Equal_except_def equal_except_def \<tau>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>p: Predict Pi C P v p)" unfolding EE_def using stut_refl by blast
qed


subsection \<open>Stuttering\<close>

context tla_numbers
begin

text \<open>
\<^verbatim>\<open>
  AfterA(x, s) == \/ s = 0 /\ x' # x /\ s' = K(x, x')
                  \/ s # 0 /\ x' = x /\ s' = s - 1
  After(x, s)  == s = K0(x) /\ [][AfterA(x, s)]_<<s, x>> /\ []<>(s = 0)
\<close>
  The variable \<open>x\<close> of the module is the state function \<open>v\<close> here, and \<open>s\<close> is \<open>c\<close>.
\<close>

definition After :: "('a \<Rightarrow> 'v) \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'v) \<Rightarrow> ('x, 'v, 'a) statefun \<Rightarrow> 'x \<Rightarrow> ('x, 'v) formula" where
  "After K0 K v c =
     (Init (\<lambda>s. s c = K0 (v s)) \<^bold>\<and>
      \<box>[\<lambda>s s'. s c = num 0 \<and> v s' \<noteq> v s \<and> s' c = K (v s) (v s') \<or>
               s c \<noteq> num 0 \<and> v s' = v s \<and> s' c = s c \<ominus> num 1]_(\<lambda>s. (s c, v s)) \<^bold>\<and>
      \<box>\<diamond>(Init (\<lambda>s. s c = num 0)))"

theorem StutterAfter:
  fixes v :: "('x, 'v, 'a) statefun"
  assumes v: "independent_sf {c} v"
  shows "\<turnstile> Init (\<lambda>s. K0 (v s) \<in> Nat) \<^bold>\<and> \<box>[\<lambda>s s'. K (v s) (v s') \<in> Nat]_v
           \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>c: After K0 K v c)"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume "\<sigma> \<Turnstile> (Init (\<lambda>s. K0 (v s) \<in> Nat) \<^bold>\<and> \<box>[\<lambda>s s'. K (v s) (v s') \<in> Nat]_v)"
  then have nat0: "K0 (v (\<sigma> 0)) \<in> Nat"
    and nat: "v (\<sigma> (Suc n)) \<noteq> v (\<sigma> n) \<Longrightarrow> K (v (\<sigma> n)) (v (\<sigma> (Suc n))) \<in> Nat" for n
    unfolding Conj_def sat_Always_Step square_def by (simp add: Init_def, blast)
  text \<open>\<open>M i\<close> is the number of copies added after state \<open>i\<close>.\<close>
  obtain m0 where m0: "K0 (v (\<sigma> 0)) = num m0" using nat0 by blast
  have "\<exists>m. if v (\<sigma> (Suc n)) = v (\<sigma> n) then m = 0
            else K (v (\<sigma> n)) (v (\<sigma> (Suc n))) = num m" for n
    using nat[of n] by auto
  then obtain m where m: "if v (\<sigma> (Suc n)) = v (\<sigma> n) then m n = 0
                          else K (v (\<sigma> n)) (v (\<sigma> (Suc n))) = num (m n)" for n by metis
  define M where "M i = (case i of 0 \<Rightarrow> m0 | Suc n \<Rightarrow> m n)" for i
  define f where "f n = fst (copies M n)" for n
  define r where "r n = snd (copies M n)" for n
  have start: "f 0 = 0" "r 0 = m0" by (simp_all add: f_def r_def M_def)
  have jump: "r n = 0 \<Longrightarrow> f (Suc n) = Suc (f n) \<and> r (Suc n) = m (f n)" for n
    by (cases "copies M n") (simp add: f_def r_def M_def)
  have down: "r n \<noteq> 0 \<Longrightarrow> f (Suc n) = f n \<and> r (Suc n) = r n - 1" for n
    by (cases "copies M n") (simp add: f_def r_def)
  have f: "slowdown f" using copies_slowdown[of M] by (simp add: f_def[abs_def])
  define \<tau> where "\<tau> n = (\<sigma> (f n))(c := num (r n))" for n
  have c [simp]: "\<tau> n c = num (r n)" for n by (simp add: \<tau>_def)
  have v [simp]: "v (\<tau> n) = v (\<sigma> (f n))" for n
    by (rule independent_sfD[OF v]) (simp add: \<tau>_def equal_except_def)
  have "\<tau> \<Turnstile> After K0 K v c"
    unfolding After_def Conj_def sat_Always_Step sat_Always_Eventually sat_suffix_Init square_def
  proof (intro conjI allI)
    show "\<tau> \<Turnstile> Init (\<lambda>s. s c = K0 (v s))" by (simp add: Init_def start m0)
    show "(\<tau> n c = num 0 \<and> v (\<tau> (Suc n)) \<noteq> v (\<tau> n) \<and> \<tau> (Suc n) c = K (v (\<tau> n)) (v (\<tau> (Suc n))) \<or>
           \<tau> n c \<noteq> num 0 \<and> v (\<tau> (Suc n)) = v (\<tau> n) \<and> \<tau> (Suc n) c = \<tau> n c \<ominus> num 1) \<or>
          (\<tau> (Suc n) c, v (\<tau> (Suc n))) = (\<tau> n c, v (\<tau> n))" for n
      using jump[of n] down[of n] m[of "f n"] by (cases "r n = 0") (auto split: if_splits)
    show "\<exists>n\<ge>i. \<tau> n c = num 0" for i
    proof (intro exI conjI)
      show "\<tau> (i + r i) c = num 0"
        using copies_countdown[of M i "f i" "r i"] by (simp add: f_def r_def)
    qed simp
  qed
  moreover have "\<sigma> \<circ> f \<simeq>\<^bsub>{c}\<^esub> \<tau>" by (simp add: Equal_except_def equal_except_def \<tau>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>c: After K0 K v c)"
    unfolding EE_def using stut_sym[OF stut_slowdown[OF f]] by blast
qed

end

end
