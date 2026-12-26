(*  Title:   Checker.thy
    Content: proof obligations, the checker of the rules, and its soundness
*)

section \<open>The rule checker\<close>

theory Checker
  imports Replace_Soundness
begin

subsection \<open>Proof obligations\<close>

text \<open>
  An obligation is a list of hypotheses and a goal.  All terms are in the scope of the same declared variables.

  \<^item> \<open>Assumed usable F\<close>: an assumption of the theorem or of an enclosing step.  \<open>usable\<close> is false if
    it is hidden, that is, not cited.  \<^emph>\<open>Every\<close> assumption must be in the list, hidden or not, also the domain
    \<open>c \<in> S\<close> of a \<open>NEW c \<in> S\<close>.
  \<^item> \<open>Derived [P\<^sub>1, \<dots>] k [H\<^sub>1, \<dots>] C\<close>: a fact that has been \<^emph>\<open>proved\<close> from these assumptions,
    \<open>ASSUME P\<^sub>1, \<dots>, NEW VARIABLE x\<^sub>1, \<dots>, x\<^sub>k, H\<^sub>1, \<dots> PROVE C\<close>.  The \<open>H\<^sub>i\<close> and \<open>C\<close> are in the scope of the \<open>k\<close> new
    variables (\<open>x\<^sub>k\<close> is \<open>TVar 0\<close>), the \<open>P\<^sub>i\<close> are not.  An ordinary fact \<open>C\<close> is \<open>Derived [] 0 [] C\<close>.
\<close>

datatype hyp = Assumed bool tm | Derived "tm list" nat "tm list" tm

datatype obligation = Obligation "hyp list" tm

text \<open>
  The rules.  A witness is given by the caller; to find it is not the task of the checker.

  \<^item> \<open>EEIntro [e\<^sub>1, \<dots>, e\<^sub>k]\<close>: goal \<open>\<exists>\<exists>x\<^sub>1, \<dots>, x\<^sub>k: F\<close>; the conjuncts of \<open>F[e\<^sub>1/x\<^sub>1, \<dots>]\<close> are usable facts.
  \<^item> \<open>EEIntroFrom [e\<^sub>1, \<dots>, e\<^sub>k]\<close>: the same goal, from a fact \<open>NEW VARIABLE x\<^sub>1, \<dots>, \<box>(x\<^sub>1 = e\<^sub>1), \<dots> PROVE F\<close>.
  \<^item> \<open>EEElim\<close>: from \<open>\<exists>\<exists>x: F\<close> and a fact \<open>NEW VARIABLE x, F PROVE G\<close>, the goal \<open>G\<close>.
  \<^item> \<open>AAIntro\<close>: from a fact \<open>NEW VARIABLE x PROVE F\<close>, the goal \<open>\<forall>\<forall>x: F\<close>.
  \<^item> \<open>AAElim [e\<^sub>1, \<dots>, e\<^sub>k]\<close>: from \<open>\<forall>\<forall>x\<^sub>1, \<dots>, x\<^sub>k: F\<close> the goal \<open>F[e\<^sub>1/x\<^sub>1, \<dots>]\<close>.
  \<^item> \<open>TraceAxiom\<close>, \<open>InsertAxiom\<close>: the goal is one of the two closed formulas of \<open>AuxKernel.tla\<close>.
\<close>

datatype rule =
    EEIntro "tm list" | EEIntroFrom "tm list" | EEElim | AAIntro | AAElim "tm list"
  | TraceAxiom | InsertAxiom


subsection \<open>Facts\<close>

text \<open>The conjuncts of a formula.\<close>

fun conjuncts :: "tm \<Rightarrow> tm list" where
  "conjuncts (TAnd F G) = conjuncts F @ conjuncts G"
| "conjuncts (TBool True) = []"
| "conjuncts F = [F]"

text \<open>
  The readings of a formula as ``antecedents \<open>\<Longrightarrow>\<close> conclusion'': \<open>A \<Rightarrow> (B \<Rightarrow> C)\<close> can be read as itself, as \<open>B \<Rightarrow> C\<close>
  under \<open>A\<close>, or as \<open>C\<close> under \<open>A, B\<close>; and \<open>\<not>F\<close> as itself or as \<open>FALSE\<close> under \<open>F\<close>.
\<close>

fun readings :: "tm \<Rightarrow> (tm list \<times> tm) list" where
  "readings (TImp F G) = ([], TImp F G) # map (\<lambda>(as, g). (conjuncts F @ as, g)) (readings G)"
| "readings (TNot F) = [([], TNot F), (conjuncts F, TBool False)]"
| "readings F = [([], F)]"

definition among :: "tm \<Rightarrow> tm list \<Rightarrow> bool"
  where "among F Fs = list_ex (same F) Fs"

text \<open>The assumptions, usable or not; and the usable facts that do not declare variables.\<close>

fun assumption :: "hyp \<Rightarrow> tm list" where
  "assumption (Assumed u F) = [F]"
| "assumption (Derived ps k hs c) = []"

definition assumptions :: "hyp list \<Rightarrow> tm list"
  where "assumptions \<Gamma> = concat (map assumption \<Gamma>)"

fun plain_fact :: "hyp \<Rightarrow> tm list" where
  "plain_fact (Assumed u F) = (if u then conjuncts F else [])"
| "plain_fact (Derived ps k hs c) = (if k = 0 then conjuncts (foldr TImp (ps @ hs) c) else [])"

text \<open>
  \<open>closure\<close> adds what follows by modus ponens: from \<open>A \<Rightarrow> C\<close> and the conjuncts of \<open>A\<close>, those of \<open>C\<close>, repeatedly.  The first
  argument bounds the number of rounds; \<open>arrows\<close> computes a sufficient one.
\<close>

fun fire :: "tm list \<Rightarrow> tm \<Rightarrow> tm list" where
  "fire av (TImp A C) =
     (if list_all (\<lambda>a. among a av) (conjuncts A) then filter (\<lambda>c. \<not> among c av) (conjuncts C) else [])"
| "fire av _ = []"

fun closure :: "nat \<Rightarrow> tm list \<Rightarrow> tm list" where
  "closure 0 av = av"
| "closure (Suc n) av = (let new = concat (map (fire av) av) in
     if new = [] then av else closure n (av @ new))"

fun arrows :: "tm \<Rightarrow> nat" where
  "arrows (TImp A C) = Suc (arrows C)"
| "arrows (TAnd F G) = arrows F + arrows G"
| "arrows _ = 0"

definition available :: "hyp list \<Rightarrow> tm list \<Rightarrow> tm list" where
  "available \<Gamma> as = (let av = as @ concat (map plain_fact \<Gamma>) in closure (sum_list (map arrows av)) av)"

text \<open>The facts that declare variables, in all their readings: \<open>(P\<^sub>1 \<dots>, k, H\<^sub>1 \<dots>, C)\<close>.\<close>

type_synonym sequent = "tm list \<times> nat \<times> tm list \<times> tm"

fun sequent :: "hyp \<Rightarrow> sequent list" where
  "sequent (Assumed u F) = []"
| "sequent (Derived ps k hs c) =
     map (\<lambda>(as, g). (concat (map conjuncts ps), k, concat (map conjuncts hs) @ as, g)) (readings c)"

definition sequents :: "hyp list \<Rightarrow> sequent list"
  where "sequents \<Gamma> = concat (map sequent \<Gamma>)"


subsection \<open>Several bound variables\<close>

text \<open>\<open>\<exists>\<exists>x\<^sub>1, \<dots>, x\<^sub>k: F\<close> is \<open>\<exists>\<exists>x\<^sub>1: \<dots> \<exists>\<exists>x\<^sub>k: F\<close>.  \<open>ee_body k\<close> and \<open>aa_body k\<close> return \<open>F\<close>.\<close>

fun ee_body :: "nat \<Rightarrow> tm \<Rightarrow> tm option" where
  "ee_body 0 F = Some F"
| "ee_body (Suc k) (TEE F) = ee_body k F"
| "ee_body (Suc k) _ = None"

fun aa_body :: "nat \<Rightarrow> tm \<Rightarrow> tm option" where
  "aa_body 0 F = Some F"
| "aa_body (Suc k) (TNot (TEE (TNot F))) = aa_body k F"
| "aa_body (Suc k) _ = None"

text \<open>The term \<open>F\<close>, seen from inside the scope of \<open>k\<close> new variables.\<close>

fun lifts :: "nat \<Rightarrow> tm \<Rightarrow> tm" where
  "lifts 0 F = F"
| "lifts (Suc k) F = lift 0 (lifts k F)"

text \<open>\<open>F[e\<^sub>1/x\<^sub>1, \<dots>, e\<^sub>k/x\<^sub>k]\<close>, if the \<open>e\<^sub>i\<close> are state functions and the replacement is allowed.\<close>

definition allowed :: "tm \<Rightarrow> tm \<Rightarrow> bool"
  where "allowed e F \<longleftrightarrow> level e \<le> 1 \<and> replaceable 0 e F"

fun ee_instance :: "tm list \<Rightarrow> tm \<Rightarrow> tm option" where
  "ee_instance [] F = Some F"
| "ee_instance (e # es) (TEE F) = (if allowed e F then ee_instance es (replace 0 e F) else None)"
| "ee_instance (e # es) _ = None"

fun aa_instance :: "tm list \<Rightarrow> tm \<Rightarrow> tm option" where
  "aa_instance [] F = Some F"
| "aa_instance (e # es) (TNot (TEE (TNot F))) =
     (if allowed e F then aa_instance es (replace 0 e F) else None)"
| "aa_instance (e # es) _ = None"


subsection \<open>The two closed formulas\<close>

text \<open>
\<^verbatim>\<open>
  Trace(v, h, t)  == /\ h = 0
                     /\ [][v' # v /\ h' = h + 1 /\ t' = t]_<<h, t, v>>
                     /\ [](v = t[h])
  TRACE == \AA v : \EE h, t : Trace(v, h, t)

  Insert(v, k, s) == /\ s = k
                     /\ [][IF s = 0 THEN s' = k' ELSE v' = v /\ s' = s - 1]_<<s, v>>
                     /\ []<><<s = 0>>_s
  INSERT == \AA v, k : [](k \in Nat \ {0}) => \EE s : Insert(v, k, s)
\<close>
  Conjunctions are nested to the right.
\<close>

abbreviation zero where "zero \<equiv> TOp (Num STR ''0'') []"
abbreviation one where "one \<equiv> TOp (Num STR ''1'') []"

definition trace_formula :: tm where
  "trace_formula = (let v = TVar 2; h = TVar 1; t = TVar 0 in
     mk_AA (TEE (TEE (TAnd (TEq h zero) (TAnd
       (TBox (TSquare (TAnd (mk_neq (TPrime v) v) (TAnd (TEq (TPrime h) (TOp Plus [h, one])) (TEq (TPrime t) t)))
                      (TOp Tuple [h, t, v])))
       (TBox (TEq v (TOp Apply [t, h]))))))))"

definition insert_formula :: tm where
  "insert_formula = (let v = TVar 2; k = TVar 1; s = TVar 0 in
     mk_AA (mk_AA (TImp
       (TBox (TOp In [TVar 0, TOp SetMinus [TOp Nats [], TOp Enum [zero]]]))
       (TEE (TAnd (TEq s k) (TAnd
         (TBox (TSquare (TOp If [TEq s zero, TEq (TPrime s) (TPrime k),
                                 TAnd (TEq (TPrime v) v) (TEq (TPrime s) (TOp Minus [s, one]))])
                        (TOp Tuple [s, v])))
         (TBox (mk_dia_angle (TEq s zero) s))))))))"


subsection \<open>The rules\<close>

text \<open>
  \<open>outside av k H\<close>: the hypothesis \<open>H\<close> of a fact with \<open>k\<close> variables is an available fact that does not mention them.
  \<open>names k es H\<close>: \<open>H\<close> is \<open>\<box>(x\<^sub>i = e\<^sub>i)\<close> for some \<open>i\<close>.
\<close>

definition outside :: "tm list \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool"
  where "outside av k H = list_ex (\<lambda>F. same H (lifts k F) \<and> wf 0 F) av"

definition names :: "tm list \<Rightarrow> tm \<Rightarrow> bool"
  where "names es H = list_ex
    (\<lambda>i. same H (TBox (TEq (TVar (length es - Suc i)) (lifts (length es) (es ! i))))) [0..<length es]"

text \<open>The assumptions of the obligation and the antecedents \<open>as\<close> of the goal are insensitive.\<close>

definition context_si :: "hyp list \<Rightarrow> tm list \<Rightarrow> bool"
  where "context_si \<Gamma> as = list_all (\<lambda>F. si F \<and> wf 0 F) (as @ assumptions \<Gamma>)"

text \<open>
  One rule, for one reading \<open>(as, g)\<close> of the goal.  Every rule also requires that the quantified formula is
  well-formed: \<open>wf 0 g\<close> for a goal, \<open>wf 0 a\<close> for a fact.  Then its \<open>\<exists>\<exists>\<close> are those of equation (49), by the theorem
  \<open>denotes_EE\<close>.  For an ill-formed formula, a statement about \<open>eval\<close> would say nothing about TLA+.
  An instance is compared with the facts and with the goal after \<open>regroup\<close>.
\<close>

fun check_reading :: "rule \<Rightarrow> hyp list \<Rightarrow> tm list \<times> tm \<Rightarrow> bool" where
  "check_reading (EEIntro es) \<Gamma> (as, g) =
     (wf 0 g \<and> (case ee_instance es g of None \<Rightarrow> False | Some F \<Rightarrow>
        (let av = map regroup (available \<Gamma> as) in list_all (\<lambda>c. among c av) (conjuncts (regroup F)))))"
| "check_reading (EEIntroFrom es) \<Gamma> (as, g) =
     (wf 0 g \<and> (case ee_body (length es) g of None \<Rightarrow> False | Some F \<Rightarrow>
        list_all (\<lambda>e. level e \<le> 1) es \<and> list_all (wf 0) (assumptions \<Gamma>) \<and>
        (let av = available \<Gamma> as in
         list_ex (\<lambda>(fs, f). list_ex (\<lambda>(ps, k, hs, c).
            k = length es \<and> same c f \<and> list_all (\<lambda>p. among p av) ps \<and>
            list_all (\<lambda>h. among h fs \<or> names es h \<or> outside av k h) hs) (sequents \<Gamma>)) (readings F))))"
| "check_reading EEElim \<Gamma> (as, g) =
     (si g \<and> wf 0 g \<and> context_si \<Gamma> as \<and>
        (let av = available \<Gamma> as in
         list_ex (\<lambda>(ps, k, hs, c).
            same c (lifts k g) \<and> list_all (\<lambda>p. among p av) ps \<and>
            list_ex (\<lambda>a. case ee_body k a of None \<Rightarrow> False | Some F \<Rightarrow>
               wf 0 a \<and> (let fs = conjuncts F in list_all (\<lambda>h. among h fs \<or> outside av k h) hs)) av)
           (sequents \<Gamma>)))"
| "check_reading AAIntro \<Gamma> (as, g) =
     (wf 0 g \<and> context_si \<Gamma> as \<and>
        (let av = available \<Gamma> as in
         list_ex (\<lambda>(ps, k, hs, c). list_all (\<lambda>p. among p av) ps \<and>
            (case aa_body k g of None \<Rightarrow> False | Some F \<Rightarrow>
               list_ex (\<lambda>(fs, f). same c f \<and>
                 list_all (\<lambda>h. among h fs \<or> outside av k h) hs) (readings F))) (sequents \<Gamma>)))"
| "check_reading (AAElim es) \<Gamma> (as, g) =
     list_ex (\<lambda>a. case aa_instance es a of None \<Rightarrow> False | Some F \<Rightarrow> wf 0 a \<and> same (regroup F) (regroup g))
       (available \<Gamma> as)"
| "check_reading TraceAxiom \<Gamma> (as, g) = same g trace_formula"
| "check_reading InsertAxiom \<Gamma> (as, g) = same g insert_formula"

fun check :: "rule \<Rightarrow> obligation \<Rightarrow> bool" where
  "check r (Obligation \<Gamma> G) = list_ex (check_reading r \<Gamma>) (readings G)"

end
