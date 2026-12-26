(*  Title:   TLA_Values.thy
    Content: the values of TLA+ as the sets of Zermelo-Fraenkel set theory
*)

section \<open>The values of TLA+ as sets\<close>

theory TLA_Values
  imports TLA_EE_Proofs.Auxiliary_Library TLA_EE_Checker.Closed_Formulas ZFC_in_HOL.ZFC_Cardinals
begin

text \<open>
  The checker is sound for every interpretation of the symbols that satisfies the locale
  \<open>standard_interpretation\<close>.  Here is the one that a reader of TLA+ has in mind.  A value is a set, an
  element of the type \<open>V\<close> of the session \<open>ZFC_in_HOL\<close> of the Archive of Formal Proofs:

  \<^item> \<open>Nat\<close> is the set \<open>{0, 1, 2, \<dots>}\<close>, with \<open>+\<close> and \<open>-\<close> on the integers;
  \<^item> a function is the set of the pairs \<open>\<langle>x, f[x]\<rangle>\<close> for \<open>x\<close> in its domain, and \<open>f[x]\<close> is its application;
  \<^item> a tuple \<open>\<langle>e\<^sub>1, \<dots>, e\<^sub>n\<rangle>\<close> is the function with domain \<open>1..n\<close>;
  \<^item> \<open>TRUE\<close> and \<open>FALSE\<close> are two different values.

  TLA+ does not say which sets the numbers and the functions are.  With the choice made here, some
  equations are true that a specification must not rely on, such as \<open>\<langle>\<rangle> = 0\<close>.

  The type \<open>V\<close> rests on the axioms of \<open>ZFC_in_HOL\<close>.  No other session of this directory uses them.
\<close>

abbreviation set\<^sub>V :: "V set \<Rightarrow> V" where "set\<^sub>V \<equiv> ZFC_in_HOL.set"


subsection \<open>Numbers\<close>

definition num :: "nat \<Rightarrow> V" where "num = ord_of_nat"

text \<open>The integers: \<open>-n\<close> is a pair, and so it is not a natural number.\<close>

definition number :: "int \<Rightarrow> V"
  where "number i = (if 0 \<le> i then num (nat i) else vpair \<omega> (num (nat (- i))))"

definition plus :: "V \<Rightarrow> V \<Rightarrow> V" where "plus a b = number (inv number a + inv number b)"
definition minus :: "V \<Rightarrow> V \<Rightarrow> V" where "minus a b = number (inv number a - inv number b)"

lemma num_eq: "num m = num n \<longleftrightarrow> m = n"
  by (simp add: num_def)

lemma number_num: "number (int n) = num n"
  by (simp add: number_def)

lemma num_not_pair: "num n \<noteq> vpair a b"
proof
  assume eq: "num n = vpair a b"
  show False
  proof (cases n)
    case 0
    then have "vpair a b = 0" using eq by (simp add: num_def)
    then show False by (simp add: vpair_def' V_equalityI flip: elts_0)
  next
    case (Suc m)
    then have "0 \<in> elts (num n)" by (auto simp: num_def intro!: exI[of _ 0])
    then show False using eq zero_notin_vpair by simp
  qed
qed

lemma number_eq [simp]: "number i = number j \<longleftrightarrow> i = j"
  by (auto simp: number_def num_eq num_not_pair num_not_pair[symmetric] nat_eq_iff)

lemma integers: "plus (number i) (number j) = number (i + j)" "minus (number i) (number j) = number (i - j)"
  by (simp_all add: plus_def minus_def inv_f_f inj_def)

definition Nat :: V where "Nat = \<omega>"

lemma elts_Nat: "elts Nat = range num"
  by (auto simp: Nat_def num_def elts_\<omega>)


subsection \<open>Functions and tuples\<close>

text \<open>
  \<open>VLambda S f\<close> is \<open>[x \<in> S \<mapsto> f x]\<close>, the set of the pairs \<open>\<langle>x, f x\<rangle>\<close>, and \<open>app f x\<close> is \<open>f[x]\<close>, the \<open>y\<close> such
  that \<open>\<langle>x, y\<rangle> \<in> f\<close>.  Both are defined in \<open>ZFC_in_HOL\<close>.
\<close>

definition tuple :: "V list \<Rightarrow> V"
  where "tuple as = VLambda (set\<^sub>V (num ` {1..length as})) (\<lambda>i. as ! (inv num i - 1))"

lemma inv_num [simp]: "inv num (num n) = n"
  by (simp add: inv_f_f inj_def num_eq)

lemma sequence_is_function: "app (VLambda Nat (\<lambda>x. s (inv num x))) (num n) = s n"
  by (subst beta) (simp_all add: elts_Nat)

lemma domain_tuple: "elts (set\<^sub>V (num ` {1..n})) = num ` {1..n}"
  by (simp add: num_def)

lemma tuple_apply: "1 \<le> i \<Longrightarrow> i \<le> length as \<Longrightarrow> app (tuple as) (num i) = as ! (i - 1)"
  unfolding tuple_def by (subst beta) (simp_all add: domain_tuple)

lemma tuple_eq: "tuple as = tuple bs \<longleftrightarrow> as = bs"
proof
  assume eq: "tuple as = tuple bs"
  then have "set\<^sub>V (num ` {1..length as}) = set\<^sub>V (num ` {1..length bs})"
    unfolding tuple_def by (rule VLambda_eq_D1)
  then have "num ` {1..length as} = num ` {1..length bs}" by (metis domain_tuple)
  then have "{1..length as} = {1..length bs}"
    by (simp add: inj_image_eq_iff inj_def num_eq)
  then have len: "length as = length bs" by (metis card_atLeastAtMost diff_Suc_1)
  show "as = bs"
  proof (rule nth_equalityI[OF len])
    fix i assume "i < length as"
    then show "as ! i = bs ! i"
      using tuple_apply[of "Suc i" as] tuple_apply[of "Suc i" bs] len eq by simp
  qed
qed simp

text \<open>A string is the tuple of its characters, here their codes.  Different strings are different values.\<close>

definition string_value :: "String.literal \<Rightarrow> V"
  where "string_value s = tuple (map (num \<circ> of_char) (String.explode s))"

lemma string_value_eq: "string_value s = string_value s' \<longleftrightarrow> s = s'"
proof -
  have "inj (num \<circ> (of_char :: char \<Rightarrow> nat))" by (simp add: inj_def num_eq)
  then show ?thesis by (simp add: string_value_def tuple_eq inj_map_eq_map String.explode_inject)
qed


subsection \<open>The interpretation of the symbols\<close>

definition truth :: "bool \<Rightarrow> V" where "truth b = num (if b then 1 else 0)"
definition is_true :: "V \<Rightarrow> bool" where "is_true v \<longleftrightarrow> v = truth True"

text \<open>The value of a numeral, written in base ten.\<close>

definition numeral_value :: "String.literal \<Rightarrow> nat"
  where "numeral_value s = foldl (\<lambda>n c. 10 * n + (of_char c - 48)) 0 (String.explode s)"

lemma numeral_value_examples:
  "numeral_value STR ''0'' = 0" "numeral_value STR ''1'' = 1" "numeral_value STR ''2025'' = 2025"
  by code_simp+

text \<open>
  \<open>N s\<close> is the interpretation of a declared or defined constant operator \<open>s\<close>, and it is arbitrary.
  So is the value of an operator that has the wrong number of arguments.
\<close>

fun meaning :: "(String.literal \<Rightarrow> V list \<Rightarrow> V) \<Rightarrow> sym \<Rightarrow> V list \<Rightarrow> V" where
  "meaning N (Num s) [] = num (numeral_value s)"
| "meaning N Plus [a, b] = plus a b"
| "meaning N Minus [a, b] = minus a b"
| "meaning N Nats [] = Nat"
| "meaning N In [a, S] = truth (a \<in> elts S)"
| "meaning N SetMinus [S, T] = set\<^sub>V (elts S - elts T)"
| "meaning N Enum as = set\<^sub>V (list.set as)"
| "meaning N Tuple as = tuple as"
| "meaning N Apply [f, x] = app f x"
| "meaning N If [c, a, b] = (if is_true c then a else b)"
| "meaning N (Name s) as = N s as"
| "meaning N _ as = undefined as"

interpretation TLA: tla_values num plus minus app
proof
  show "num m = num n \<longleftrightarrow> m = n" for m n by (rule num_eq)
  show "plus (num m) (num n) = num (m + n)" for m n by (simp add: integers flip: number_num)
  show "minus (num m) (num n) = num (m - n)" if "n \<le> m" for m n
    using that by (simp add: integers of_nat_diff flip: number_num)
  show "\<exists>t. \<forall>n. app t (num n) = s n" for s
    by (rule exI[of _ "VLambda Nat (\<lambda>x. s (inv num x))"]) (simp add: sequence_is_function)
qed

lemma small_finite: "finite A \<Longrightarrow> small A" for A :: "V set"
  by (rule Finite_V)

interpretation TLA: standard_interpretation truth is_true "meaning N" \<B> \<P> num plus minus app
  for N \<B> \<P>
proof
  show "is_true (truth b) = b" for b by (simp add: is_true_def truth_def num_eq)
  show "meaning N (Num STR ''0'') [] = num 0" "meaning N (Num STR ''1'') [] = num 1"
    by (simp_all add: numeral_value_examples del: One_nat_def)
  show "meaning N Tuple as = meaning N Tuple bs \<longleftrightarrow> as = bs" for as bs by (simp add: tuple_eq)
  show "is_true (meaning N In [a, meaning N SetMinus [meaning N Nats [], meaning N Enum [num 0]]])
        \<longleftrightarrow> a \<in> range num - {num 0}" for a
    by (simp add: is_true_def truth_def num_eq elts_Nat[symmetric] small_finite down[of _ Nat] Diff_subset)
qed simp_all

text \<open>
  So the two axioms of the kernel hold with this meaning, and the checker is sound for it, whatever the
  binders (\<open>\<B>\<close>), the parameters (\<open>\<P>\<close>) and the declared constants (\<open>N\<close>) are.  The proofs are those of the
  general theorems.
\<close>

theorem checker_sound_ZFC:
  assumes "check r ob" and "\<And>\<Gamma> G. ob = Obligation \<Gamma> G \<Longrightarrow> TLA.derived_facts_ok N \<B> \<P> \<xi> \<Gamma>"
  shows "TLA.valid_obligation N \<B> \<P> \<xi> ob"
  using assms by (rule TLA.checker_sound)

theorem TRACE_ZFC:
  fixes v h t :: 'x
  assumes "v \<noteq> h" "v \<noteq> t" "h \<noteq> t"
  shows "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<exists>\<^bold>\<exists>h: \<^bold>\<exists>\<^bold>\<exists>t: TLA.Trace v h t)"
  using assms by (rule TLA.TRACE)

theorem INSERT_ZFC:
  fixes v k s :: 'x
  assumes "v \<noteq> s" "k \<noteq> s"
  shows "\<turnstile> (\<^bold>\<forall>\<^bold>\<forall>v: \<^bold>\<forall>\<^bold>\<forall>k: \<box>(Init (\<lambda>w. w k \<in> elts Nat - {num 0})) \<^bold>\<longrightarrow> (\<^bold>\<exists>\<^bold>\<exists>s: TLA.Insert v k s))"
  unfolding elts_Nat using assms by (rule TLA.INSERT)

text \<open>
  The formulas \<open>Trace\<close> and \<open>Insert\<close>, unfolded with this meaning.  \<open>\<tau> n x\<close> is the value of \<open>x\<close> in state \<open>n\<close>.
\<close>

theorem Trace_unfolded:
  "(\<tau> \<Turnstile> TLA.Trace v h t) \<longleftrightarrow>
     \<tau> 0 h = num 0 \<and>
     (\<forall>n. \<tau> (Suc n) v \<noteq> \<tau> n v \<and> \<tau> (Suc n) h = plus (\<tau> n h) (num 1) \<and> \<tau> (Suc n) t = \<tau> n t \<or>
          \<tau> (Suc n) h = \<tau> n h \<and> \<tau> (Suc n) t = \<tau> n t \<and> \<tau> (Suc n) v = \<tau> n v) \<and>
     (\<forall>n. \<tau> n v = app (\<tau> n t) (\<tau> n h))"
  by (rule TLA.sat_Trace)

theorem Insert_unfolded:
  "(\<tau> \<Turnstile> TLA.Insert v k s) \<longleftrightarrow>
     \<tau> 0 s = \<tau> 0 k \<and>
     (\<forall>n. (if \<tau> n s = num 0 then \<tau> (Suc n) s = \<tau> (Suc n) k
           else \<tau> (Suc n) v = \<tau> n v \<and> \<tau> (Suc n) s = minus (\<tau> n s) (num 1)) \<or>
          \<tau> (Suc n) s = \<tau> n s \<and> \<tau> (Suc n) v = \<tau> n v) \<and>
     (\<forall>m. \<exists>n\<ge>m. \<tau> n s = num 0 \<and> \<tau> (Suc n) s \<noteq> \<tau> n s)"
  by (rule TLA.sat_Insert)

text \<open>
  \<open>VPi I (\<lambda>_. S)\<close> is the set \<open>[I \<rightarrow> S]\<close>.  So the theorem on arrays of predictions holds with this meaning.
\<close>

interpretation Array: tla_functions app "elts I" "elts S" "elts (VPi I (\<lambda>_. S))" for I S
proof
  fix f assume "\<And>d. d \<in> elts I \<Longrightarrow> f d \<in> elts S"
  then have "VLambda I f \<in> elts (VPi I (\<lambda>_. S))" by (rule VPi_I)
  then show "\<exists>p \<in> elts (VPi I (\<lambda>_. S)). \<forall>d \<in> elts I. app p d = f d"
    by (rule bexI[rotated]) simp
qed

text \<open>The build fails here if one of the theorems uses an oracle.\<close>

ML \<open>
  val () =
    if null (Thm_Deps.all_oracles @{thms checker_sound_ZFC TRACE_ZFC INSERT_ZFC Trace_unfolded
        Insert_unfolded Array.Prophecy_Array_exists string_value_eq tuple_apply integers TLA.standard_interpretation_axioms}) then ()
    else error "a theorem depends on an oracle";
\<close>

end
