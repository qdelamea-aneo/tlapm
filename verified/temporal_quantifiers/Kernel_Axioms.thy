(*  Title:   Kernel_Axioms.thy
    Content: the two closed formulas TRACE and INSERT of AuxKernel.tla are valid
*)

section \<open>TRACE and INSERT\<close>

theory Kernel_Axioms
  imports Temporal_Quantifiers "HOL-Library.Nat_Bijection"
begin

subsection \<open>The values\<close>

text \<open>
  What the two formulas use of the values of TLA+: the natural numbers with \<open>+\<close> and \<open>-\<close>, and the
  application \<open>t[n]\<close> of a function to a number.  \<open>num n\<close> is the TLA+ value of the number \<open>n\<close>.

  The locale \<open>tla_values\<close> adds one assumption: every countable sequence of values is a value,
  namely the function \<open>[n \<in> Nat \<mapsto> s n]\<close>.  It is true in the set theory of TLA+ and false for an
  arbitrary type of Isabelle/HOL, for instance for \<open>nat\<close> (there are more sequences of numbers than
  numbers).  Only TRACE uses it, and TRACE needs it: see \<open>TRACE_needs_sequences\<close> below.
\<close>

locale tla_numbers =
  fixes num :: "nat \<Rightarrow> 'v"
    and plus :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (infixl \<open>\<oplus>\<close> 65)
    and minus :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (infixl \<open>\<ominus>\<close> 65)
    and app :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (\<open>_\<lbrakk>_\<rbrakk>\<close> [1000, 0] 1000)
  assumes num_eq [simp]: "num m = num n \<longleftrightarrow> m = n"
    and num_plus [simp]: "num m \<oplus> num n = num (m + n)"
    and num_minus [simp]: "n \<le> m \<Longrightarrow> num m \<ominus> num n = num (m - n)"
begin

abbreviation Nat :: "'v set" where "Nat \<equiv> range num"

end

locale tla_values = tla_numbers num plus minus app
  for num :: "nat \<Rightarrow> 'v"
    and plus :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (infixl \<open>\<oplus>\<close> 65)
    and minus :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (infixl \<open>\<ominus>\<close> 65)
    and app :: "'v \<Rightarrow> 'v \<Rightarrow> 'v"  (\<open>_\<lbrakk>_\<rbrakk>\<close> [1000, 0] 1000) +
  assumes sequence_is_value: "\<And>s. \<exists>t. \<forall>n. t\<lbrakk>num n\<rbrakk> = s n"

text \<open>
  The assumptions can be satisfied in Isabelle/HOL without any axiom.  Take as values the functions
  from \<open>nat\<close> to \<open>nat\<close>.  A sequence \<open>s\<close> of such functions is coded by one of them, with the usual
  pairing of numbers: \<open>t \<langle>i, j\<rangle> = s i j\<close>.
\<close>

type_synonym seq_value = "nat \<Rightarrow> nat"

definition sv_num :: "nat \<Rightarrow> seq_value" where "sv_num n = (\<lambda>_. n)"
definition sv_plus :: "seq_value \<Rightarrow> seq_value \<Rightarrow> seq_value" where "sv_plus a b = (\<lambda>i. a i + b i)"
definition sv_minus :: "seq_value \<Rightarrow> seq_value \<Rightarrow> seq_value" where "sv_minus a b = (\<lambda>i. a i - b i)"
definition sv_app :: "seq_value \<Rightarrow> seq_value \<Rightarrow> seq_value"
  where "sv_app t a = (\<lambda>j. t (prod_encode (a 0, j)))"

interpretation seq_values: tla_values sv_num sv_plus sv_minus sv_app
proof
  fix s :: "nat \<Rightarrow> seq_value"
  define t where "t k = (case prod_decode k of (i, j) \<Rightarrow> s i j)" for k
  have "sv_app t (sv_num n) = s n" for n
    by (simp add: sv_app_def sv_num_def t_def)
  then show "\<exists>t. \<forall>n. sv_app t (sv_num n) = s n" by blast
qed (auto simp: sv_num_def sv_plus_def sv_minus_def fun_eq_iff)

corollary tla_values_satisfiable: "\<exists>(num :: nat \<Rightarrow> seq_value) plus minus app. tla_values num plus minus app"
  using seq_values.tla_values_axioms by blast


text \<open>The numbers alone are not enough (Cantor's diagonal argument).\<close>

lemma no_tla_values_on_nat:
  fixes num :: "nat \<Rightarrow> nat"
  shows "\<not> tla_values num plus minus app"
proof
  assume "tla_values num plus minus app"
  then obtain t where t: "\<And>n. app t (num n) = Suc (app n (num n))"
    using tla_values.sequence_is_value[of num plus minus app "\<lambda>n. Suc (app n (num n))"] by blast
  from t[of t] show False by simp
qed


subsection \<open>TRACE\<close>

context tla_numbers
begin

text \<open>
\<^verbatim>\<open>
  Trace(v, h, t) == /\ h = 0
                    /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>>
                    /\ [](v = t[h])
\<close>
  Below, \<open>s\<close> is the current state and \<open>s'\<close> the next one: \<open>s h\<close> is \<open>h\<close> and \<open>s' h\<close> is \<open>h'\<close>.
\<close>

definition Trace :: "'x \<Rightarrow> 'x \<Rightarrow> 'x \<Rightarrow> ('x, 'v) formula" where
  "Trace v h t =
     (Init (\<lambda>s. s h = num 0) \<^bold>\<and>
      \<box>[\<lambda>s s'. s' v \<noteq> s v \<and> s' h = s h \<oplus> num 1 \<and> s' t = s t]_(\<lambda>s. (s h, s t, s v)) \<^bold>\<and>
      \<box>(Init (\<lambda>s. s v = (s t)\<lbrakk>s h\<rbrakk>)))"

text \<open>The same, state by state.\<close>

lemma sat_Trace:
  "(\<tau> \<Turnstile> Trace v h t) \<longleftrightarrow>
     \<tau> 0 h = num 0 \<and>
     (\<forall>n. \<tau> (Suc n) v \<noteq> \<tau> n v \<and> \<tau> (Suc n) h = \<tau> n h \<oplus> num 1 \<and> \<tau> (Suc n) t = \<tau> n t \<or>
          \<tau> (Suc n) h = \<tau> n h \<and> \<tau> (Suc n) t = \<tau> n t \<and> \<tau> (Suc n) v = \<tau> n v) \<and>
     (\<forall>n. \<tau> n v = (\<tau> n t)\<lbrakk>\<tau> n h\<rbrakk>)"
  unfolding Trace_def Conj_def sat_Always_Step sat_Always_Init square_def by (simp add: Init_def)

lemma insensitive_Trace [insens]: "insensitive (Trace v h t)"
  unfolding Trace_def by (intro insens)

end

context tla_values
begin

theorem Trace_exists:
  fixes v h t :: 'x
  assumes distinct: "v \<noteq> h" "v \<noteq> t" "h \<noteq> t"
  shows "\<turnstile> (\<^bold>\<exists>\<^bold>\<exists>h: \<^bold>\<exists>\<^bold>\<exists>t: Trace v h t)"
proof (rule validI)
  fix \<sigma> :: "('x, 'v) behavior"
  text \<open>\<open>N n\<close> is the number of changes of \<open>v\<close> before state \<open>n\<close>.\<close>
  define N where "N = changes (\<lambda>n. \<sigma> n v)"
  have N_step: "N (Suc n) = (if \<sigma> (Suc n) v = \<sigma> n v then N n else Suc (N n))" for n
    by (simp add: N_def)
  have N_v: "N m = N n \<Longrightarrow> \<sigma> m v = \<sigma> n v" for m n
    unfolding N_def by (rule changes_state[of "\<lambda>n. \<sigma> n v"])
  text \<open>\<open>T\<close> is the function that gives the value of \<open>v\<close> after its \<open>k\<close>-th change; it is arbitrary
    for the numbers \<open>k\<close> that are never reached.\<close>
  obtain T where T: "T\<lbrakk>num k\<rbrakk> = \<sigma> (SOME n. N n = k) v" for k
    using sequence_is_value[of "\<lambda>k. \<sigma> (SOME n. N n = k) v"] by blast
  have T_N: "T\<lbrakk>num (N n)\<rbrakk> = \<sigma> n v" for n
  proof -
    have "N (SOME m. N m = N n) = N n" by (rule someI) simp
    then show ?thesis unfolding T by (rule N_v)
  qed
  text \<open>The witness: no stuttering step is added.\<close>
  define \<tau> where "\<tau> n = (\<sigma> n)(h := num (N n), t := T)" for n
  have \<tau> [simp]: "\<tau> n h = num (N n)" "\<tau> n t = T" "\<tau> n v = \<sigma> n v" for n
    using distinct by (simp_all add: \<tau>_def)
  have "N 0 = 0" by (simp add: N_def)
  then have "\<tau> \<Turnstile> Trace v h t" by (simp add: sat_Trace N_step T_N)
  moreover have "\<sigma> \<simeq>\<^bsub>{h}\<^esub> (\<lambda>n. (\<sigma> n)(h := num (N n)))"
    and "(\<lambda>n. (\<sigma> n)(h := num (N n))) \<simeq>\<^bsub>{t}\<^esub> \<tau>"
    by (simp_all add: Equal_except_def equal_except_def \<tau>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>h: \<^bold>\<exists>\<^bold>\<exists>t: Trace v h t)"
    unfolding EE_def using stut_refl by blast
qed

text \<open>TRACE, the closed formula of \<^verbatim>\<open>AuxKernel.tla\<close>.\<close>

theorem TRACE:
  assumes "v \<noteq> h" "v \<noteq> t" "h \<noteq> t"
  shows "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<exists>\<^bold>\<exists>h: \<^bold>\<exists>\<^bold>\<exists>t: Trace v h t)"
  using Trace_exists[OF assms] by (simp only: AA_valid)


end

text \<open>
  The assumption on sequences is needed.  If TRACE is valid for some application \<open>app\<close>, then every
  sequence without two equal neighbours is a value.
\<close>

theorem (in tla_numbers) TRACE_needs_sequences:
  fixes v h t :: 'x and u :: "nat \<Rightarrow> 'v"
  assumes distinct: "v \<noteq> h" "v \<noteq> t" "h \<noteq> t"
    and TRACE: "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<exists>\<^bold>\<exists>h: \<^bold>\<exists>\<^bold>\<exists>t: Trace v h t)"
    and u: "\<And>n. u (Suc n) \<noteq> u n"
  shows "\<exists>T. \<forall>n. T\<lbrakk>num n\<rbrakk> = u n"
proof -
  define \<sigma> :: "('x, 'v) behavior" where "\<sigma> n = (\<lambda>_. u n)" for n
  have "\<sigma> \<Turnstile> EE_set {h, t} (Trace v h t)"
    using TRACE unfolding AA_valid EE_EE[OF insensitive_Trace] by (rule validD)
  then obtain f \<tau> where f: "slowdown f"
    and \<tau>: "\<sigma> \<circ> f \<simeq>\<^bsub>{h, t}\<^esub> \<tau>" "\<tau> \<Turnstile> Trace v h t"
    unfolding EE_set_iff_slowdown[OF insensitive_Trace] by blast
  have v: "\<tau> n v = u (f n)" for n
    using \<tau>(1) distinct by (simp add: Equal_except_def equal_except_def \<sigma>_def)
  have h0: "\<tau> 0 h = num 0"
    and step: "\<tau> (Suc n) v \<noteq> \<tau> n v \<and> \<tau> (Suc n) h = \<tau> n h \<oplus> num 1 \<and> \<tau> (Suc n) t = \<tau> n t \<or>
               \<tau> (Suc n) h = \<tau> n h \<and> \<tau> (Suc n) t = \<tau> n t \<and> \<tau> (Suc n) v = \<tau> n v"
    and value_v: "\<tau> n v = (\<tau> n t)\<lbrakk>\<tau> n h\<rbrakk>" for n
    using \<tau>(2) unfolding sat_Trace by blast+
  have "\<tau> n h = num (f n) \<and> \<tau> n t = \<tau> 0 t" for n
  proof (induction n)
    case 0
    show ?case using h0 slowdown_0[OF f] by simp
  next
    case (Suc n)
    then show ?case using step[of n] slowdown_step[OF f, of n] u[of "f n"] by (auto simp: v)
  qed
  then have "(\<tau> 0 t)\<lbrakk>num (f n)\<rbrakk> = u (f n)" for n using value_v[of n] v[of n] by metis
  then have "(\<tau> 0 t)\<lbrakk>num k\<rbrakk> = u k" for k using slowdown_reaches[OF f, of k] by metis
  then show ?thesis by blast
qed


subsection \<open>INSERT\<close>

context tla_numbers
begin

text \<open>
\<^verbatim>\<open>
  Insert(v, k, s) == /\ s = k
                     /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                     /\ []<><<s = 0>>_s
\<close>
  Here \<open>s\<close> is a variable, so the states are called \<open>w\<close> and \<open>w'\<close>.
\<close>

definition Insert :: "'x \<Rightarrow> 'x \<Rightarrow> 'x \<Rightarrow> ('x, 'v) formula" where
  "Insert v k s =
     (Init (\<lambda>w. w s = w k) \<^bold>\<and>
      \<box>[\<lambda>w w'. if w s = num 0 then w' s = w' k else w' v = w v \<and> w' s = w s \<ominus> num 1]_(\<lambda>w. (w s, w v)) \<^bold>\<and>
      \<box>\<diamond>\<langle>\<lambda>w w'. w s = num 0\<rangle>_(\<lambda>w. w s))"

text \<open>The same, state by state.\<close>

lemma sat_Insert:
  "(\<tau> \<Turnstile> Insert v k s) \<longleftrightarrow>
     \<tau> 0 s = \<tau> 0 k \<and>
     (\<forall>n. (if \<tau> n s = num 0 then \<tau> (Suc n) s = \<tau> (Suc n) k
           else \<tau> (Suc n) v = \<tau> n v \<and> \<tau> (Suc n) s = \<tau> n s \<ominus> num 1) \<or>
          \<tau> (Suc n) s = \<tau> n s \<and> \<tau> (Suc n) v = \<tau> n v) \<and>
     (\<forall>m. \<exists>n\<ge>m. \<tau> n s = num 0 \<and> \<tau> (Suc n) s \<noteq> \<tau> n s)"
  unfolding Insert_def Conj_def sat_Always_Step sat_Always_Eventually sat_suffix_Step
    square_def angle_def by (simp add: Init_def)

lemma insensitive_Insert [insens]: "insensitive (Insert v k s)"
  unfolding Insert_def by (intro insens)

end

text \<open>
  The behavior of the counter.  \<open>K i\<close> is the value of \<open>k\<close> in state \<open>i\<close> of \<open>\<sigma>\<close>.  \<open>copies K n = (i, c)\<close>:
  the \<open>n\<close>-th state of the new behavior is a copy of state \<open>i\<close>, and \<open>c\<close> copies of it are still to come.
\<close>

fun copies :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "copies K 0 = (0, K 0)"
| "copies K (Suc n) = (case copies K n of (i, c) \<Rightarrow> if c = 0 then (Suc i, K (Suc i)) else (i, c - 1))"

lemma copies_countdown:
  "copies K n = (i, c) \<Longrightarrow> copies K (n + c) = (i, 0)"
proof (induction c arbitrary: n)
  case (Suc c)
  then have "copies K (Suc n) = (i, c)" by simp
  from Suc.IH[OF this] show ?case by simp
qed simp

lemma copies_slowdown: "slowdown (\<lambda>n. fst (copies K n))"
proof (rule slowdownI)
  show "fst (copies K (Suc n)) = fst (copies K n) \<or> fst (copies K (Suc n)) = Suc (fst (copies K n))"
    for n by (simp split: prod.split)
  show "\<exists>n. m \<le> fst (copies K n)" for m
  proof (induction m)
    case (Suc m)
    then obtain n where n: "m \<le> fst (copies K n)" by blast
    obtain i c where ic: "copies K n = (i, c)" by fastforce
    have "copies K (Suc (n + c)) = (Suc i, K (Suc i))" using copies_countdown[OF ic] by simp
    then show ?case using n ic by (intro exI[of _ "Suc (n + c)"]) simp
  qed simp
qed simp

context tla_numbers
begin

theorem Insert_exists:
  fixes v k s :: 'x
  assumes distinct: "v \<noteq> s" "k \<noteq> s"
  shows "\<turnstile> \<box>(Init (\<lambda>w. w k \<in> Nat - {num 0})) \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)"
proof (rule valid_ImpI)
  fix \<sigma> :: "('x, 'v) behavior"
  assume "\<sigma> \<Turnstile> \<box>(Init (\<lambda>w. w k \<in> Nat - {num 0}))"
  then have k: "\<sigma> i k \<in> Nat - {num 0}" for i by (simp only: sat_Always_Init)
  have "\<exists>c. \<sigma> i k = num c \<and> c \<noteq> 0" for i
  proof -
    from k[of i] obtain c where "\<sigma> i k = num c" by blast
    then show ?thesis using k[of i] by auto
  qed
  then obtain K where K: "\<sigma> i k = num (K i)" "K i \<noteq> 0" for i by metis
  define f where "f n = fst (copies K n)" for n
  define c where "c n = snd (copies K n)" for n
  have start: "f 0 = 0" "c 0 = K 0" by (simp_all add: f_def c_def)
  have jump: "c n = 0 \<Longrightarrow> f (Suc n) = Suc (f n) \<and> c (Suc n) = K (Suc (f n))" for n
    by (cases "copies K n") (simp add: f_def c_def)
  have down: "c n \<noteq> 0 \<Longrightarrow> f (Suc n) = f n \<and> c (Suc n) = c n - 1" for n
    by (cases "copies K n") (simp add: f_def c_def)
  have f: "slowdown f" using copies_slowdown[of K] by (simp add: f_def[abs_def])
  text \<open>The witness: \<open>\<sigma>\<close> with the additional copies, and the counter as value of \<open>s\<close>.\<close>
  define \<tau> where "\<tau> n = (\<sigma> (f n))(s := num (c n))" for n
  have \<tau> [simp]: "\<tau> n s = num (c n)" "\<tau> n v = \<sigma> (f n) v" "\<tau> n k = num (K (f n))" for n
    using distinct K by (simp_all add: \<tau>_def)
  have "\<tau> \<Turnstile> Insert v k s"
    unfolding sat_Insert
  proof (intro conjI allI disjI1)
    show "\<tau> 0 s = \<tau> 0 k" by (simp add: start)
    show "if \<tau> n s = num 0 then \<tau> (Suc n) s = \<tau> (Suc n) k
          else \<tau> (Suc n) v = \<tau> n v \<and> \<tau> (Suc n) s = \<tau> n s \<ominus> num 1" for n
      using jump[of n] down[of n] by simp
    show "\<exists>n\<ge>m. \<tau> n s = num 0 \<and> \<tau> (Suc n) s \<noteq> \<tau> n s" for m
    proof -
      define n where "n = m + c m"
      have "c n = 0"
        using copies_countdown[of K m "f m" "c m"] by (simp add: n_def f_def c_def)
      then have "\<tau> n s = num 0 \<and> \<tau> (Suc n) s \<noteq> \<tau> n s" using jump[of n] K(2) by simp
      then show ?thesis by (metis n_def le_add1)
    qed
  qed
  moreover have "\<sigma> \<circ> f \<simeq>\<^bsub>{s}\<^esub> \<tau>" by (simp add: Equal_except_def equal_except_def \<tau>_def)
  ultimately show "\<sigma> \<Turnstile> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s)"
    unfolding EE_def using stut_sym[OF stut_slowdown[OF f]] by blast
qed

text \<open>INSERT, the closed formula of \<^verbatim>\<open>AuxKernel.tla\<close>.\<close>

theorem INSERT:
  assumes "v \<noteq> s" "k \<noteq> s"
  shows "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<forall>\<^bold>\<forall>k: \<box>(Init (\<lambda>w. w k \<in> Nat - {num 0})) \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>s: Insert v k s))"
  using Insert_exists[OF assms] by (simp only: AA_valid)

end

end
