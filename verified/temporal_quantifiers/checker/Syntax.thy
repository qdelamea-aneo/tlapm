(*  Title:   Syntax.thy
    Content: the small syntax of the rule checker, and the functions computed on it
*)

section \<open>The syntax of the checker\<close>

theory Syntax
  imports Main
begin

subsection \<open>Terms\<close>

text \<open>
  A term is a TLA+ expression after all definitions have been expanded.  As in TLA+, there is no
  difference between an expression and a formula.  Identifiers are replaced by numbers (de Bruijn
  indices): \<open>TVar 0\<close> is the variable of the innermost \<open>\<exists>\<exists>\<close>, \<open>TVar 1\<close> the one of the next \<open>\<exists>\<exists>\<close>,
  and so on; after the \<open>\<exists>\<exists>\<close> come the variables declared in the context, the last declared first.  Rigid bound
  identifiers (\<open>\<exists>c \<in> S\<close>, \<open>CHOOSE\<close>, \<open>[c \<in> S \<mapsto> \<dots>]\<close>) are numbered separately, in the same way, by \<open>TRigid\<close>.

  \<^item> \<open>TOp s [e\<^sub>1, \<dots>, e\<^sub>n]\<close> is the application of a constant operator: \<open>+\<close>, \<open>\<in>\<close>, \<open>\<langle>\<dots>\<rangle>\<close>, \<open>f[x]\<close>, \<open>IF\<close>, a
    declared \<open>CONSTANT\<close>, a number, \dots  The checker gives no meaning to \<open>s\<close>.
  \<^item> \<open>TBind s n [d\<^sub>1, \<dots>] e\<close> is an operator that binds \<open>n\<close> rigid identifiers in \<open>e\<close>, but not in the domains \<open>d\<^sub>i\<close>:
    \<open>\<forall>c \<in> d: e\<close>, \<open>CHOOSE c \<in> d: e\<close>, \<open>{c \<in> d: e}\<close>, \<open>[c \<in> d \<mapsto> e]\<close>, \dots
  \<^item> \<open>TParam l k p\<close> is the parameter number \<open>p\<close> declared by \<open>NEW STATE\<close>, \<open>NEW ACTION\<close> or \<open>NEW TEMPORAL\<close>.
    It stands for an unknown formula that may mention every variable except the \<open>k\<close> innermost ones, which
    are bound inside the scope of the declaration.
  \<^item> \<open>TSquare A v\<close> is \<open>[A]\<^sub>v\<close>.
\<close>

datatype sym =
    Num String.literal | Plus | Minus | Nats | In | SetMinus | Enum | Tuple | Apply | If
  | Name String.literal

datatype param_level = PState | PAction | PTemporal

datatype tm =
    TVar nat
  | TRigid nat
  | TParam param_level nat nat
  | TBool bool
  | TOp sym "tm list"
  | TBind sym nat "tm list" tm
  | TEq tm tm
  | TNot tm
  | TAnd tm tm
  | TOr tm tm
  | TImp tm tm
  | TPrime tm
  | TEnabled tm
  | TSquare tm tm
  | TBox tm
  | TEE tm

text \<open>The other operators are abbreviations.\<close>

definition mk_neq where "mk_neq a b = TNot (TEq a b)"
definition mk_dia where "mk_dia F = TNot (TBox (TNot F))"  \<comment> \<open>\<open>\<diamond>F\<close>\<close>
definition mk_AA where "mk_AA F = TNot (TEE (TNot F))"  \<comment> \<open>\<open>\<forall>\<forall>x: F\<close>\<close>
definition mk_angle where "mk_angle A v = TAnd A (TNot (TEq (TPrime v) v))"  \<comment> \<open>\<open>\<langle>A\<rangle>\<^sub>v\<close>\<close>
definition mk_dia_angle where "mk_dia_angle A v = TNot (TBox (TSquare (TNot A) v))"  \<comment> \<open>\<open>\<diamond>\<langle>A\<rangle>\<^sub>v\<close>\<close>
definition mk_WF where
  "mk_WF v A = TOr (TBox (mk_dia_angle A v)) (TBox (mk_dia (TNot (TEnabled (mk_angle A v)))))"
definition mk_SF where
  "mk_SF v A = TOr (TBox (mk_dia_angle A v)) (mk_dia (TBox (TNot (TEnabled (mk_angle A v)))))"

lemmas abbreviations =
  mk_neq_def mk_dia_def mk_AA_def mk_angle_def mk_dia_angle_def mk_WF_def mk_SF_def


subsection \<open>Levels\<close>

text \<open>
  0: constant; 1: state function; 2: action; 3: everything else (temporal formulas, and expressions
  that are not level-correct, such as \<open>x''\<close>).
\<close>

fun prime_level :: "nat \<Rightarrow> nat" where
  "prime_level l = (if l = 0 then 0 else if l = 1 then 2 else 3)"

fun max_list :: "nat list \<Rightarrow> nat" where
  "max_list [] = 0"
| "max_list (l # ls) = max l (max_list ls)"

primrec param_lv :: "param_level \<Rightarrow> nat" where
  "param_lv PState = 1" | "param_lv PAction = 2" | "param_lv PTemporal = 3"

primrec level :: "tm \<Rightarrow> nat" where
  "level (TVar i) = 1"
| "level (TRigid i) = 0"
| "level (TParam l k p) = param_lv l"
| "level (TBool b) = 0"
| "level (TOp s es) = max_list (map level es)"
| "level (TBind s n ds e) = max (max_list (map level ds)) (level e)"
| "level (TEq a b) = max (level a) (level b)"
| "level (TNot F) = level F"
| "level (TAnd F G) = max (level F) (level G)"
| "level (TOr F G) = max (level F) (level G)"
| "level (TImp F G) = max (level F) (level G)"
| "level (TPrime e) = prime_level (level e)"
| "level (TEnabled A) = (if level A \<le> 2 then 1 else 3)"
| "level (TSquare A v) = max (level A) (prime_level (level v))"
| "level (TBox F) = 3"
| "level (TEE F) = 3"


subsection \<open>Insensitivity to stuttering, and well-formedness\<close>

text \<open>
  \<open>si F\<close>: the formula \<open>F\<close> is recognised as insensitive to stuttering.  It is built from state
  predicates, \<open>\<box>[A]\<^sub>v\<close> (hence also \<open>\<diamond>\<langle>A\<rangle>\<^sub>v\<close>, \<open>WF\<close>, \<open>SF\<close>), by \<open>\<box>\<close>, \<open>\<exists>\<exists>\<close> and constant operators.
\<close>

fun is_square :: "tm \<Rightarrow> bool" where
  "is_square (TSquare A v) = (level A \<le> 2 \<and> level v \<le> 1)"
| "is_square _ = False"

primrec si :: "tm \<Rightarrow> bool" where
  "si (TVar i) = True"
| "si (TRigid i) = True"
| "si (TParam l k p) = (l = PState)"
| "si (TBool b) = True"
| "si (TOp s es) = list_all (\<lambda>b. b) (map si es)"
| "si (TBind s n ds e) = (list_all (\<lambda>b. b) (map si ds) \<and> si e)"
| "si (TEq a b) = (si a \<and> si b)"
| "si (TNot F) = si F"
| "si (TAnd F G) = (si F \<and> si G)"
| "si (TOr F G) = (si F \<and> si G)"
| "si (TImp F G) = (si F \<and> si G)"
| "si (TPrime e) = (level e = 0)"
| "si (TEnabled A) = (level A \<le> 2)"
| "si (TSquare A v) = False"
| "si (TBox F) = (si F \<or> is_square F)"
| "si (TEE F) = si F"

text \<open>
  \<open>wf d F\<close>: the body of every \<open>\<exists>\<exists>\<close> in \<open>F\<close> is insensitive.  Without this, \<open>\<exists>\<exists>x: F\<close> can depend on \<open>x\<close>
  (theorem \<open>EE_action_depends_on_hidden\<close>).  \<open>d\<close> is the number of quantifiers \<open>\<exists>\<exists>\<close> around \<open>F\<close>:
  a parameter is not declared inside a formula, so it does not mention their variables.
\<close>

primrec wf :: "nat \<Rightarrow> tm \<Rightarrow> bool" where
  "wf d (TVar i) = True"
| "wf d (TRigid i) = True"
| "wf d (TParam l k p) = (d \<le> k)"
| "wf d (TBool b) = True"
| "wf d (TOp s es) = list_all (\<lambda>b. b) (map (wf d) es)"
| "wf d (TBind s n ds e) = (list_all (\<lambda>b. b) (map (wf d) ds) \<and> wf d e)"
| "wf d (TEq a b) = (wf d a \<and> wf d b)"
| "wf d (TNot F) = wf d F"
| "wf d (TAnd F G) = (wf d F \<and> wf d G)"
| "wf d (TOr F G) = (wf d F \<and> wf d G)"
| "wf d (TImp F G) = (wf d F \<and> wf d G)"
| "wf d (TPrime e) = wf d e"
| "wf d (TEnabled A) = wf d A"
| "wf d (TSquare A v) = (wf d A \<and> wf d v)"
| "wf d (TBox F) = wf d F"
| "wf d (TEE F) = (si F \<and> wf (Suc d) F)"


subsection \<open>Entering the scope of a binder, and substitution\<close>

text \<open>
  \<open>lift c e\<close> is the same expression \<open>e\<close>, seen from inside the scope of one more variable, inserted
  at place \<open>c\<close>: the indices from \<open>c\<close> on grow by 1.  A lifted expression cannot mention the new
  variable: \<open>x does not occur in e\<close> is written ``\<open>e\<close> is \<open>lift 0\<close> of something''.
  \<open>rlift c n e\<close> is the same for \<open>n\<close> rigid identifiers.
\<close>

primrec lift :: "nat \<Rightarrow> tm \<Rightarrow> tm" where
  "lift c (TVar i) = TVar (if i < c then i else Suc i)"
| "lift c (TRigid i) = TRigid i"
| "lift c (TParam l k p) = TParam l (Suc k) p"
| "lift c (TBool b) = TBool b"
| "lift c (TOp s es) = TOp s (map (lift c) es)"
| "lift c (TBind s n ds e) = TBind s n (map (lift c) ds) (lift c e)"
| "lift c (TEq a b) = TEq (lift c a) (lift c b)"
| "lift c (TNot F) = TNot (lift c F)"
| "lift c (TAnd F G) = TAnd (lift c F) (lift c G)"
| "lift c (TOr F G) = TOr (lift c F) (lift c G)"
| "lift c (TImp F G) = TImp (lift c F) (lift c G)"
| "lift c (TPrime e) = TPrime (lift c e)"
| "lift c (TEnabled A) = TEnabled (lift c A)"
| "lift c (TSquare A v) = TSquare (lift c A) (lift c v)"
| "lift c (TBox F) = TBox (lift c F)"
| "lift c (TEE F) = TEE (lift (Suc c) F)"

primrec rlift :: "nat \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> tm" where
  "rlift c n (TVar i) = TVar i"
| "rlift c n (TRigid i) = TRigid (if i < c then i else i + n)"
| "rlift c n (TParam l k p) = TParam l k p"
| "rlift c n (TBool b) = TBool b"
| "rlift c n (TOp s es) = TOp s (map (rlift c n) es)"
| "rlift c n (TBind s m ds e) = TBind s m (map (rlift c n) ds) (rlift (c + m) n e)"
| "rlift c n (TEq a b) = TEq (rlift c n a) (rlift c n b)"
| "rlift c n (TNot F) = TNot (rlift c n F)"
| "rlift c n (TAnd F G) = TAnd (rlift c n F) (rlift c n G)"
| "rlift c n (TOr F G) = TOr (rlift c n F) (rlift c n G)"
| "rlift c n (TImp F G) = TImp (rlift c n F) (rlift c n G)"
| "rlift c n (TPrime e) = TPrime (rlift c n e)"
| "rlift c n (TEnabled A) = TEnabled (rlift c n A)"
| "rlift c n (TSquare A v) = TSquare (rlift c n A) (rlift c n v)"
| "rlift c n (TBox F) = TBox (rlift c n F)"
| "rlift c n (TEE F) = TEE (rlift c n F)"

text \<open>
  \<open>replace c e F\<close> replaces the variable number \<open>c\<close> by \<open>e\<close> in \<open>F\<close>, and removes it from the
  numbering.  \<open>e\<close> is seen from outside its scope; it is lifted when the replacement enters a binder.
\<close>

primrec replace :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm" where
  "replace c e (TVar i) = (if i < c then TVar i else if i = c then e else TVar (i - 1))"
| "replace c e (TRigid i) = TRigid i"
| "replace c e (TParam l k p) = TParam l (k - 1) p"
| "replace c e (TBool b) = TBool b"
| "replace c e (TOp s es) = TOp s (map (replace c e) es)"
| "replace c e (TBind s n ds b) = TBind s n (map (replace c e) ds) (replace c (rlift 0 n e) b)"
| "replace c e (TEq a b) = TEq (replace c e a) (replace c e b)"
| "replace c e (TNot F) = TNot (replace c e F)"
| "replace c e (TAnd F G) = TAnd (replace c e F) (replace c e G)"
| "replace c e (TOr F G) = TOr (replace c e F) (replace c e G)"
| "replace c e (TImp F G) = TImp (replace c e F) (replace c e G)"
| "replace c e (TPrime a) = TPrime (replace c e a)"
| "replace c e (TEnabled A) = TEnabled (replace c e A)"
| "replace c e (TSquare A v) = TSquare (replace c e A) (replace c e v)"
| "replace c e (TBox F) = TBox (replace c e F)"
| "replace c e (TEE F) = TEE (replace (Suc c) (lift 0 e) F)"


subsection \<open>When the substitution is allowed\<close>

text \<open>
  \<open>absent c F\<close>: the variable \<open>c\<close> does not occur in \<open>F\<close> (and the bodies of its \<open>\<exists>\<exists>\<close> are insensitive).
  \<open>unprimed c F\<close>: \<open>F\<close> uses at most the value of the variable \<open>c\<close> in the current state.  An
  \<open>ENABLED\<close> formula is a state predicate, so everything is allowed inside it.
\<close>

primrec absent :: "nat \<Rightarrow> tm \<Rightarrow> bool" where
  "absent c (TVar i) = (i \<noteq> c)"
| "absent c (TRigid i) = True"
| "absent c (TParam l k p) = (c < k)"
| "absent c (TBool b) = True"
| "absent c (TOp s es) = list_all (\<lambda>b. b) (map (absent c) es)"
| "absent c (TBind s n ds e) = (list_all (\<lambda>b. b) (map (absent c) ds) \<and> absent c e)"
| "absent c (TEq a b) = (absent c a \<and> absent c b)"
| "absent c (TNot F) = absent c F"
| "absent c (TAnd F G) = (absent c F \<and> absent c G)"
| "absent c (TOr F G) = (absent c F \<and> absent c G)"
| "absent c (TImp F G) = (absent c F \<and> absent c G)"
| "absent c (TPrime e) = absent c e"
| "absent c (TEnabled A) = absent c A"
| "absent c (TSquare A v) = (absent c A \<and> absent c v)"
| "absent c (TBox F) = absent c F"
| "absent c (TEE F) = (si F \<and> absent (Suc c) F)"

primrec unprimed :: "nat \<Rightarrow> tm \<Rightarrow> bool" where
  "unprimed c (TVar i) = True"
| "unprimed c (TRigid i) = True"
| "unprimed c (TParam l k p) = (l = PState \<or> c < k)"
| "unprimed c (TBool b) = True"
| "unprimed c (TOp s es) = list_all (\<lambda>b. b) (map (unprimed c) es)"
| "unprimed c (TBind s n ds e) = (list_all (\<lambda>b. b) (map (unprimed c) ds) \<and> unprimed c e)"
| "unprimed c (TEq a b) = (unprimed c a \<and> unprimed c b)"
| "unprimed c (TNot F) = unprimed c F"
| "unprimed c (TAnd F G) = (unprimed c F \<and> unprimed c G)"
| "unprimed c (TOr F G) = (unprimed c F \<and> unprimed c G)"
| "unprimed c (TImp F G) = (unprimed c F \<and> unprimed c G)"
| "unprimed c (TPrime e) = absent c e"
| "unprimed c (TEnabled A) = True"
| "unprimed c (TSquare A v) = (unprimed c A \<and> absent c v)"
| "unprimed c (TBox F) = absent c F"
| "unprimed c (TEE F) = (si F \<and> absent (Suc c) F)"

text \<open>
  \<open>replaceable c e F\<close>: the text \<open>replace c e F\<close> has the meaning \<open>F[e/x]\<close>.  The only operator that asks
  for something is \<open>ENABLED A\<close>, where \<open>x'\<close> is bound.  Either \<open>x'\<close> does not occur in \<open>A\<close>; or \<open>e\<close> is a
  variable \<open>y\<close> and \<open>y'\<close> does not occur in \<open>A\<close>.  See \<open>ENABLED_intro_unsound\<close> for what happens otherwise.
\<close>

fun fresh_witness :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "fresh_witness c (TVar y) A = unprimed (if y < c then y else Suc y) A"
| "fresh_witness c _ A = False"

primrec replaceable :: "nat \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "replaceable c e (TVar i) = True"
| "replaceable c e (TRigid i) = True"
| "replaceable c e (TParam l k p) = (c < k)"
| "replaceable c e (TBool b) = True"
| "replaceable c e (TOp s es) = list_all (\<lambda>b. b) (map (replaceable c e) es)"
| "replaceable c e (TBind s n ds b) =
    (list_all (\<lambda>b. b) (map (replaceable c e) ds) \<and> replaceable c (rlift 0 n e) b)"
| "replaceable c e (TEq a b) = (replaceable c e a \<and> replaceable c e b)"
| "replaceable c e (TNot F) = replaceable c e F"
| "replaceable c e (TAnd F G) = (replaceable c e F \<and> replaceable c e G)"
| "replaceable c e (TOr F G) = (replaceable c e F \<and> replaceable c e G)"
| "replaceable c e (TImp F G) = (replaceable c e F \<and> replaceable c e G)"
| "replaceable c e (TPrime a) = replaceable c e a"
| "replaceable c e (TEnabled A) =
    (replaceable c e A \<and> (unprimed c A \<or> fresh_witness c e A))"
| "replaceable c e (TSquare A v) = (replaceable c e A \<and> replaceable c e v)"
| "replaceable c e (TBox F) = replaceable c e F"
| "replaceable c e (TEE F) = (si F \<and> replaceable (Suc c) (lift 0 e) F)"


subsection \<open>Comparison\<close>

text \<open>
  \<open>same e f\<close>: the two terms are equal, except that the two sides of an equation may be exchanged.
  Bound identifiers have no names here, so renaming needs no care.
\<close>

fun list_match :: "(tm \<Rightarrow> bool) list \<Rightarrow> tm list \<Rightarrow> bool" where
  "list_match [] fs = (fs = [])"
| "list_match (t # ts) fs = (case fs of [] \<Rightarrow> False | f # fs' \<Rightarrow> t f \<and> list_match ts fs')"

primrec same :: "tm \<Rightarrow> tm \<Rightarrow> bool" where
  "same (TVar i) = (\<lambda>u. case u of TVar j \<Rightarrow> i = j | _ \<Rightarrow> False)"
| "same (TRigid i) = (\<lambda>u. case u of TRigid j \<Rightarrow> i = j | _ \<Rightarrow> False)"
| "same (TParam l k p) = (\<lambda>u. case u of TParam m j q \<Rightarrow> l = m \<and> k = j \<and> p = q | _ \<Rightarrow> False)"
| "same (TBool b) = (\<lambda>u. case u of TBool a \<Rightarrow> b = a | _ \<Rightarrow> False)"
| "same (TOp s es) = (\<lambda>u. case u of TOp t fs \<Rightarrow> s = t \<and> list_match (map same es) fs | _ \<Rightarrow> False)"
| "same (TBind s n ds e) = (\<lambda>u. case u of
      TBind t m cs f \<Rightarrow> s = t \<and> n = m \<and> list_match (map same ds) cs \<and> same e f | _ \<Rightarrow> False)"
| "same (TEq a b) = (\<lambda>u. case u of
      TEq c d \<Rightarrow> same a c \<and> same b d \<or> same a d \<and> same b c | _ \<Rightarrow> False)"
| "same (TNot F) = (\<lambda>u. case u of TNot F' \<Rightarrow> same F F' | _ \<Rightarrow> False)"
| "same (TAnd F G) = (\<lambda>u. case u of TAnd F' G' \<Rightarrow> same F F' \<and> same G G' | _ \<Rightarrow> False)"
| "same (TOr F G) = (\<lambda>u. case u of TOr F' G' \<Rightarrow> same F F' \<and> same G G' | _ \<Rightarrow> False)"
| "same (TImp F G) = (\<lambda>u. case u of TImp F' G' \<Rightarrow> same F F' \<and> same G G' | _ \<Rightarrow> False)"
| "same (TPrime e) = (\<lambda>u. case u of TPrime e' \<Rightarrow> same e e' | _ \<Rightarrow> False)"
| "same (TEnabled A) = (\<lambda>u. case u of TEnabled A' \<Rightarrow> same A A' | _ \<Rightarrow> False)"
| "same (TSquare A v) = (\<lambda>u. case u of TSquare A' v' \<Rightarrow> same A A' \<and> same v v' | _ \<Rightarrow> False)"
| "same (TBox F) = (\<lambda>u. case u of TBox F' \<Rightarrow> same F F' | _ \<Rightarrow> False)"
| "same (TEE F) = (\<lambda>u. case u of TEE F' \<Rightarrow> same F F' | _ \<Rightarrow> False)"


subsection \<open>Grouping of conjunctions and disjunctions\<close>

text \<open>
  \<open>regroup F\<close> is \<open>F\<close> with the conjunctions and the disjunctions nested to the right.  The terms given to the checker
  are written so, but \<open>replace\<close> can put a conjunction to the left in another one: for \<open>e = (a \<and> b)\<close>, the
  text of \<open>F[e/x]\<close> has \<open>(a \<and> b) \<and> c\<close> where that of the fact has \<open>a \<and> (b \<and> c)\<close>.
\<close>

fun join_and :: "tm \<Rightarrow> tm \<Rightarrow> tm" where
  "join_and (TAnd F G) H = TAnd F (join_and G H)"
| "join_and F H = TAnd F H"

fun join_or :: "tm \<Rightarrow> tm \<Rightarrow> tm" where
  "join_or (TOr F G) H = TOr F (join_or G H)"
| "join_or F H = TOr F H"

primrec regroup :: "tm \<Rightarrow> tm" where
  "regroup (TVar i) = TVar i"
| "regroup (TRigid i) = TRigid i"
| "regroup (TParam l k p) = TParam l k p"
| "regroup (TBool b) = TBool b"
| "regroup (TOp s es) = TOp s (map regroup es)"
| "regroup (TBind s n ds e) = TBind s n (map regroup ds) (regroup e)"
| "regroup (TEq a b) = TEq (regroup a) (regroup b)"
| "regroup (TNot F) = TNot (regroup F)"
| "regroup (TAnd F G) = join_and (regroup F) (regroup G)"
| "regroup (TOr F G) = join_or (regroup F) (regroup G)"
| "regroup (TImp F G) = TImp (regroup F) (regroup G)"
| "regroup (TPrime e) = TPrime (regroup e)"
| "regroup (TEnabled A) = TEnabled (regroup A)"
| "regroup (TSquare A v) = TSquare (regroup A) (regroup v)"
| "regroup (TBox F) = TBox (regroup F)"
| "regroup (TEE F) = TEE (regroup F)"

end
