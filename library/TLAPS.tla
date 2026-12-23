------------------------------- MODULE TLAPS --------------------------------

(* Backend pragmas. *)


(***************************************************************************)
(* Each of these pragmas can be cited with a BY or a USE.  The pragma that *)
(* is added to the context of an obligation most recently is the one whose *)
(* effects are triggered.                                                  *)
(***************************************************************************)

(***************************************************************************)
(* The following pragmas should be used only as a last resource.  They are *)
(* dependent upon the particular backend provers, and are unlikely to have *)
(* any effect if the set of backend provers changes.  Moreover, they are   *)
(* meaningless to a reader of the proof.                                   *)
(***************************************************************************)


(**************************************************************************)
(* Backend pragma: use the SMT solver for arithmetic.                     *)
(*                                                                        *)
(* This method exists under this name for historical reasons.             *)
(**************************************************************************)

\* (*{ by (prover:"smt3") }*)
SimpleArithmetic == TRUE (*{ by (prover:"smt3") }*)


(**************************************************************************)
(* Backend pragma: SMT solver                                             *)
(*                                                                        *)
(* This method translates the proof obligation to SMTLIB2. The supported  *)
(* fragment includes first-order logic, set theory, functions and         *)
(* records.                                                               *)
(* SMT calls the smt-solver with the default timeout of 5 seconds         *)
(* while SMTT(n) calls the smt-solver with a timeout of n seconds.        *)
(*                                                                        *)
(* SMTT also accepts a string argument of the form "rN" to bound the      *)
(* underlying Z3 solver by a deterministic `rlimit` budget instead of a    *)
(* wall-clock timeout, e.g. SMTT("r5"). N is a multiple of a fixed base    *)
(* resource count, so a small readable budget like "r5" is meaningful.     *)
(* Unlike a wall-clock timeout, an `rlimit` budget does not depend on CPU  *)
(* speed or load, so the proof's pass/fail outcome reproduces on any       *)
(* machine and every rerun (for a fixed Z3 build); how long it takes to    *)
(* consume the budget still varies by machine. This is Z3-specific.        *)
(**************************************************************************)

\* (*{ by (prover:"smt3") }*)
SMT == TRUE (*{ by (prover:"smt3") }*)
\* (*{ by (prover:"smt3"; timeout:@) }*)
SMTT(X) == TRUE (*{ by (prover:"smt3"; timeout:@) }*)


(**************************************************************************)
(* Backend pragma: cvc5 SMT solver                                        *)
(*                                                                        *)
(* These methods translate the proof obligation to SMTLIB2 and call cvc5. *)
(**************************************************************************)

(* CVC3* and CVC4* are kept for backward compatibility. They call cvc5. *)
\* (*{ by (prover: "cvc5") }*)
CVC3 == TRUE (*{ by (prover: "cvc5") }*)
\* (*{ by (prover:"cvc5"; timeout:@) }*)
CVC3T(X) == TRUE (*{ by (prover:"cvc5"; timeout:@) }*)

\* (*{ by (prover: "cvc5") }*)
CVC4 == TRUE (*{ by (prover: "cvc5") }*)
\* (*{ by (prover:"cvc5"; timeout:@) }*)
CVC4T(X) == TRUE (*{ by (prover:"cvc5"; timeout:@) }*)

\* (*{ by (prover: "cvc5") }*)
CVC5 == TRUE (*{ by (prover: "cvc5") }*)
\* (*{ by (prover:"cvc5"; timeout:@) }*)
CVC5T(X) == TRUE (*{ by (prover:"cvc5"; timeout:@) }*)


(**************************************************************************)
(* Backend pragma: Yices SMT solver                                       *)
(*                                                                        *)
(* This method translates the proof obligation to Yices native language.  *)
(**************************************************************************)

\* (*{ by (prover: "yices3") }*)
Yices == TRUE (*{ by (prover: "yices3") }*)
\* (*{ by (prover:"yices3"; timeout:@) }*)
YicesT(X) == TRUE (*{ by (prover:"yices3"; timeout:@) }*)

(**************************************************************************)
(* Backend pragma: veriT SMT solver                                       *)
(*                                                                        *)
(* This method translates the proof obligation to SMTLIB2 and calls veriT.*)
(**************************************************************************)

\* (*{ by (prover: "verit") }*)
veriT == TRUE (*{ by (prover: "verit") }*)
\* (*{ by (prover:"verit"; timeout:@) }*)
veriTT(X) == TRUE (*{ by (prover:"verit"; timeout:@) }*)

(**************************************************************************)
(* Backend pragma: Zipperposition solver                                  *)
(*                                                                        *)
(* This method translates the proof obligation to TPTP and                *)
(* calls Zipperposition.                                                  *)
(**************************************************************************)

\* (*{ by (prover: "zipper") }*)
Zipper == TRUE (*{ by (prover: "zipper") }*)
\* (*{ by (prover:"zipper"; timeout:@) }*)
ZipperT(X) == TRUE (*{ by (prover:"zipper"; timeout:@) }*)

(**************************************************************************)
(* Backend pragma: Z3 SMT solver                                          *)
(*                                                                        *)
(* This method translates the proof obligation to SMTLIB2 and calls Z3.   *)
(* Z3 is used by default but you can also explicitly call it.             *)
(* Z3T(n) bounds Z3 by a wall-clock timeout of n seconds, while Z3T("rN")  *)
(* bounds it by a deterministic `rlimit` budget of N base units, which      *)
(* reproduces the same outcome on any machine (see SMTT).                   *)
(**************************************************************************)

\* (*{ by (prover: "z33") }*)
Z3 == TRUE (*{ by (prover: "z33") }*)
\* (*{ by (prover:"z33"; timeout:@) }*)
Z3T(X) == TRUE (*{ by (prover:"z33"; timeout:@) }*)

(**************************************************************************)
(* Backend pragma: SPASS superposition prover                             *)
(*                                                                        *)
(* This method translates the proof obligation to the DFG format language *)
(* supported by the ATP SPASS. The translation is based on the SMT one.   *)
(**************************************************************************)

\* (*{ by (prover: "spass") }*)
Spass == TRUE (*{ by (prover: "spass") }*)
\* (*{ by (prover:"spass"; timeout:@) }*)
SpassT(X) == TRUE (*{ by (prover:"spass"; timeout:@) }*)

(**************************************************************************)
(* Backend pragma: The PTL propositional linear time temporal logic       *)
(* prover.  It currently is the LS4 backend.                              *)
(*                                                                        *)
(* This method translates the negetation of the proof obligation to       *)
(* Seperated Normal Form (TRP++ format) and checks for unsatisfiability   *)
(**************************************************************************)

\* (*{ by (prover: "ls4") }*)
LS4 == TRUE (*{ by (prover: "ls4") }*)
\* (*{ by (prover: "ls4"; timeout:@) }*)
LS4T(X) == TRUE (*{ by (prover: "ls4"; timeout:@) }*)
\* (*{ by (prover: "ls4") }*)
PTL == TRUE (*{ by (prover: "ls4") }*)

(**************************************************************************)
(* Backend pragma: Zenon with different timeouts (default is 10 seconds)  *)
(*                                                                        *)
(**************************************************************************)

\* (*{ by (prover:"zenon") }*)
Zenon == TRUE (*{ by (prover:"zenon") }*)
\* (*{ by (prover:"zenon"; timeout:@) }*)
ZenonT(X) == TRUE (*{ by (prover:"zenon"; timeout:@) }*)

(********************************************************************)
(* Backend pragma: Isabelle with different timeouts and tactics     *)
(*  (default is 30 seconds/auto)                                    *)
(********************************************************************)

\* (*{ by (prover:"isabelle") }*)
Isa == TRUE (*{ by (prover:"isabelle") }*)
\* (*{ by (prover:"isabelle"; timeout:@) }*)
IsaT(X) ==  TRUE (*{ by (prover:"isabelle"; timeout:@) }*)
\* (*{ by (prover:"isabelle"; tactic:@) }*)
IsaM(X) ==  TRUE (*{ by (prover:"isabelle"; tactic:@) }*)
\* (*{ by (prover:"isabelle"; tactic:@; timeout:@) }*)
IsaMT(X,Y) ==  TRUE (*{ by (prover:"isabelle"; tactic:@; timeout:@) }*)

(***************************************************************************)
(* The following theorem expresses the (useful implication of the) law of  *)
(* set extensionality, which can be written as                             *)
(*                                                                         *)
(*    THEOREM  \A S, T : (S = T) <=> (\A x : (x \in S) <=> (x \in T))      *)
(*                                                                         *)
(* Theorem SetExtensionality is sometimes required by the SMT backend for  *)
(* reasoning about sets. It is usually counterproductive to include        *)
(* theorem SetExtensionality in a BY clause for the Zenon or Isabelle      *)
(* backends. Instead, use the pragma IsaWithSetExtensionality to instruct  *)
(* the Isabelle backend to use the rule of set extensionality.             *)
(***************************************************************************)
\* (*{ by (prover:"isabelle"; tactic:"(auto intro: setEqualI)")}*)
IsaWithSetExtensionality == TRUE
           (*{ by (prover:"isabelle"; tactic:"(auto intro: setEqualI)")}*)

THEOREM SetExtensionality == \A S,T : (\A x : x \in S <=> x \in T) => S = T
OBVIOUS

(***************************************************************************)
(* The following theorem is needed to deduce NotInSetS \notin SetS from    *)
(* the definition                                                          *)
(*                                                                         *)
(*   NotInSetS == CHOOSE v : v \notin SetS                                 *)
(***************************************************************************)
THEOREM NoSetContainsEverything == \A S : \E x : x \notin S
OBVIOUS (*{by (isabelle "(auto intro: inIrrefl)")}*)
-----------------------------------------------------------------------------



(********************************************************************)
(********************************************************************)
(********************************************************************)


(********************************************************************)
(* Old versions of Zenon and Isabelle pragmas below                 *)
(* (kept for compatibility)                                         *)
(********************************************************************)


(**************************************************************************)
(* Backend pragma: Zenon with different timeouts (default is 10 seconds)  *)
(*                                                                        *)
(**************************************************************************)

\* (*{ by (prover:"zenon"; timeout:20) }*)
SlowZenon == TRUE (*{ by (prover:"zenon"; timeout:20) }*)
\* (*{ by (prover:"zenon"; timeout:40) }*)
SlowerZenon == TRUE (*{ by (prover:"zenon"; timeout:40) }*)
\* (*{ by (prover:"zenon"; timeout:80) }*)
VerySlowZenon == TRUE (*{ by (prover:"zenon"; timeout:80) }*)
\* (*{ by (prover:"zenon"; timeout:160) }*)
SlowestZenon == TRUE (*{ by (prover:"zenon"; timeout:160) }*)



(********************************************************************)
(* Backend pragma: Isabelle's automatic search ("auto")             *)
(*                                                                  *)
(* This pragma bypasses Zenon. It is useful in situations involving *)
(* essentially simplification and equational reasoning.             *)
(* Default imeout for all isabelle tactics is 30 seconds.           *)
(********************************************************************)
\* (*{ by (prover:"isabelle"; tactic:"auto") }*)
Auto == TRUE (*{ by (prover:"isabelle"; tactic:"auto") }*)
\* (*{ by (prover:"isabelle"; tactic:"auto"; timeout:120) }*)
SlowAuto == TRUE (*{ by (prover:"isabelle"; tactic:"auto"; timeout:120) }*)
\* (*{ by (prover:"isabelle"; tactic:"auto"; timeout:480) }*)
SlowerAuto == TRUE (*{ by (prover:"isabelle"; tactic:"auto"; timeout:480) }*)
\* (*{ by (prover:"isabelle"; tactic:"auto"; timeout:960) }*)
SlowestAuto == TRUE (*{ by (prover:"isabelle"; tactic:"auto"; timeout:960) }*)

(********************************************************************)
(* Backend pragma: Isabelle's "force" tactic                        *)
(*                                                                  *)
(* This pragma bypasses Zenon. It is useful in situations involving *)
(* quantifier reasoning.                                            *)
(********************************************************************)
\* (*{ by (prover:"isabelle"; tactic:"force") }*)
Force == TRUE (*{ by (prover:"isabelle"; tactic:"force") }*)
\* (*{ by (prover:"isabelle"; tactic:"force"; timeout:120) }*)
SlowForce == TRUE (*{ by (prover:"isabelle"; tactic:"force"; timeout:120) }*)
\* (*{ by (prover:"isabelle"; tactic:"force"; timeout:480) }*)
SlowerForce == TRUE (*{ by (prover:"isabelle"; tactic:"force"; timeout:480) }*)
\* (*{ by (prover:"isabelle"; tactic:"force"; timeout:960) }*)
SlowestForce == TRUE (*{ by (prover:"isabelle"; tactic:"force"; timeout:960) }*)

(***********************************************************************)
(* Backend pragma: Isabelle's "simplification" tactics                 *)
(*                                                                     *)
(* These tactics simplify the goal before running one of the automated *)
(* tactics. They are often necessary for obligations involving record  *)
(* or tuple projections. Use the SimplfyAndSolve tactic unless you're  *)
(* sure you can get away with just Simplification                      *)
(***********************************************************************)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp auto?") }*)
SimplifyAndSolve        == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp auto?") }*)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:120) }*)
SlowSimplifyAndSolve    == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:120) }*)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:480) }*)
SlowerSimplifyAndSolve  == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:480) }*)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:960) }*)
SlowestSimplifyAndSolve == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:960) }*)

\* (*{ by (prover:"isabelle"; tactic:"clarsimp") }*)
Simplification == TRUE (*{ by (prover:"isabelle"; tactic:"clarsimp") }*)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp"; timeout:120) }*)
SlowSimplification == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp"; timeout:120) }*)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp"; timeout:480) }*)
SlowerSimplification  == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp"; timeout:480) }*)
\* (*{ by (prover:"isabelle"; tactic:"clarsimp"; timeout:960) }*)
SlowestSimplification == TRUE
    (*{ by (prover:"isabelle"; tactic:"clarsimp"; timeout:960) }*)

(**************************************************************************)
(* Backend pragma: Isabelle's tableau prover ("blast")                    *)
(*                                                                        *)
(* This pragma bypasses Zenon and uses Isabelle's built-in theorem        *)
(* prover, Blast. It is almost never better than Zenon by itself, but     *)
(* becomes very useful in combination with the Auto pragma above. The     *)
(* AutoBlast pragma first attempts Auto and then uses Blast to prove what *)
(* Auto could not prove. (There is currently no way to use Zenon on the   *)
(* results left over from Auto.)                                          *)
(**************************************************************************)
\* (*{ by (prover:"isabelle"; tactic:"blast") }*)
Blast == TRUE (*{ by (prover:"isabelle"; tactic:"blast") }*)
\* (*{ by (prover:"isabelle"; tactic:"blast"; timeout:120) }*)
SlowBlast == TRUE (*{ by (prover:"isabelle"; tactic:"blast"; timeout:120) }*)
\* (*{ by (prover:"isabelle"; tactic:"blast"; timeout:480) }*)
SlowerBlast == TRUE (*{ by (prover:"isabelle"; tactic:"blast"; timeout:480) }*)
\* (*{ by (prover:"isabelle"; tactic:"blast"; timeout:960) }*)
SlowestBlast == TRUE (*{ by (prover:"isabelle"; tactic:"blast"; timeout:960) }*)

\* (*{ by (prover:"isabelle"; tactic:"auto, blast") }*)
AutoBlast == TRUE (*{ by (prover:"isabelle"; tactic:"auto, blast") }*)


(**************************************************************************)
(* Backend pragmas: multi-back-ends                                       *)
(*                                                                        *)
(* These pragmas just run a bunch of back-ends one after the other in the *)
(* hope that one will succeed. This saves time and effort for the user at *)
(* the expense of computation time.                                       *)
(**************************************************************************)

(* CVC3 goes first because it's bundled with TLAPS, then the other SMT
   solvers are unlikely to succeed if CVC3 fails, so we run zenon and
   Isabelle before them. *)
\* (*{
\*   by (prover:"cvc33")
\*   by (prover:"zenon")
\*   by (prover:"isabelle"; tactic:"auto")
\*   by (prover:"spass")
\*   by (prover:"smt3")
\*   by (prover:"yices3")
\*   by (prover:"verit")
\*   by (prover:"z33")
\*   by (prover:"isabelle"; tactic:"force")
\*   by (prover:"isabelle"; tactic:"(auto intro: setEqualI)")
\*   by (prover:"isabelle"; tactic:"clarsimp auto?")
\*   by (prover:"isabelle"; tactic:"clarsimp")
\*   by (prover:"isabelle"; tactic:"auto, blast")
\* }*)
AllProvers == TRUE (*{
    by (prover:"cvc33")
    by (prover:"zenon")
    by (prover:"isabelle"; tactic:"auto")
    by (prover:"spass")
    by (prover:"smt3")
    by (prover:"yices3")
    by (prover:"verit")
    by (prover:"z33")
    by (prover:"isabelle"; tactic:"force")
    by (prover:"isabelle"; tactic:"(auto intro: setEqualI)")
    by (prover:"isabelle"; tactic:"clarsimp auto?")
    by (prover:"isabelle"; tactic:"clarsimp")
    by (prover:"isabelle"; tactic:"auto, blast")
  }*)
\* (*{
\*   by (prover:"cvc33"; timeout:@)
\*   by (prover:"zenon"; timeout:@)
\*   by (prover:"isabelle"; tactic:"auto"; timeout:@)
\*   by (prover:"spass"; timeout:@)
\*   by (prover:"smt3"; timeout:@)
\*   by (prover:"yices3"; timeout:@)
\*   by (prover:"verit"; timeout:@)
\*   by (prover:"z33"; timeout:@)
\*   by (prover:"isabelle"; tactic:"force"; timeout:@)
\*   by (prover:"isabelle"; tactic:"(auto intro: setEqualI)"; timeout:@)
\*   by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:@)
\*   by (prover:"isabelle"; tactic:"clarsimp"; timeout:@)
\*   by (prover:"isabelle"; tactic:"auto, blast"; timeout:@)
\* }*)
AllProversT(X) == TRUE (*{
    by (prover:"cvc33"; timeout:@)
    by (prover:"zenon"; timeout:@)
    by (prover:"isabelle"; tactic:"auto"; timeout:@)
    by (prover:"spass"; timeout:@)
    by (prover:"smt3"; timeout:@)
    by (prover:"yices3"; timeout:@)
    by (prover:"verit"; timeout:@)
    by (prover:"z33"; timeout:@)
    by (prover:"isabelle"; tactic:"force"; timeout:@)
    by (prover:"isabelle"; tactic:"(auto intro: setEqualI)"; timeout:@)
    by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:@)
    by (prover:"isabelle"; tactic:"clarsimp"; timeout:@)
    by (prover:"isabelle"; tactic:"auto, blast"; timeout:@)
  }*)

\* (*{
\*   by (prover:"cvc33")
\*   by (prover:"smt3")
\*   by (prover:"yices3")
\*   by (prover:"verit")
\*   by (prover:"z33")
\* }*)
AllSMT == TRUE (*{
    by (prover:"cvc33")
    by (prover:"smt3")
    by (prover:"yices3")
    by (prover:"verit")
    by (prover:"z33")
  }*)
\* (*{
\*   by (prover:"cvc33"; timeout:@)
\*   by (prover:"smt3"; timeout:@)
\*   by (prover:"yices3"; timeout:@)
\*   by (prover:"verit"; timeout:@)
\*   by (prover:"z33"; timeout:@)
\* }*)
AllSMTT(X) == TRUE (*{
    by (prover:"cvc33"; timeout:@)
    by (prover:"smt3"; timeout:@)
    by (prover:"yices3"; timeout:@)
    by (prover:"verit"; timeout:@)
    by (prover:"z33"; timeout:@)
  }*)

\* (*{
\*   by (prover:"isabelle"; tactic:"auto")
\*   by (prover:"isabelle"; tactic:"force")
\*   by (prover:"isabelle"; tactic:"(auto intro: setEqualI)")
\*   by (prover:"isabelle"; tactic:"clarsimp auto?")
\*   by (prover:"isabelle"; tactic:"clarsimp")
\*   by (prover:"isabelle"; tactic:"auto, blast")
\* }*)
AllIsa == TRUE (*{
    by (prover:"isabelle"; tactic:"auto")
    by (prover:"isabelle"; tactic:"force")
    by (prover:"isabelle"; tactic:"(auto intro: setEqualI)")
    by (prover:"isabelle"; tactic:"clarsimp auto?")
    by (prover:"isabelle"; tactic:"clarsimp")
    by (prover:"isabelle"; tactic:"auto, blast")
  }*)
\* (*{
\*   by (prover:"isabelle"; tactic:"auto"; timeout:@)
\*   by (prover:"isabelle"; tactic:"force"; timeout:@)
\*   by (prover:"isabelle"; tactic:"(auto intro: setEqualI)"; timeout:@)
\*   by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:@)
\*   by (prover:"isabelle"; tactic:"clarsimp"; timeout:@)
\*   by (prover:"isabelle"; tactic:"auto, blast"; timeout:@)
\* }*)
AllIsaT(X) == TRUE (*{
    by (prover:"isabelle"; tactic:"auto"; timeout:@)
    by (prover:"isabelle"; tactic:"force"; timeout:@)
    by (prover:"isabelle"; tactic:"(auto intro: setEqualI)"; timeout:@)
    by (prover:"isabelle"; tactic:"clarsimp auto?"; timeout:@)
    by (prover:"isabelle"; tactic:"clarsimp"; timeout:@)
    by (prover:"isabelle"; tactic:"auto, blast"; timeout:@)
  }*)


(**************************************************************************)
(* The pragma ExpandEnabled invokes expansion of the operator ENABLED.    *)
(*                                                                        *)
(* The pragma ExpandCdot invokes expansion of the operator \cdot.         *)
(*                                                                        *)
(* The pragma AutoUSE invokes automated expansion of definitions,         *)
(* for both of ExpandEnabled and ExpandCdot, when each is present.        *)
(*                                                                        *)
(* The pragma Lambdify invokes expansion of the operators                 *)
(* ENABLED and \cdot to an intermediate form with bound VARIABLES,        *)
(* which is a form before introducing rigid quantifiers.                  *)
(* The pragma Lambdify is sound for occurrences of ENABLED and \cdot      *)
(* that are not nested.                                                   *)
(*                                                                        *)
(* The pragma ENABLEDaxioms invokes axioms about the operator ENABLED.    *)
(*                                                                        *)
(* The pragma ENABLEDrules invokes two proof rules about the operator     *)
(* ENABLED.                                                               *)
(*                                                                        *)
(* The pragma LevelComparison allows proofs that change only the levels   *)
(* of declared operators, or rename declared operators.                   *)
(**************************************************************************)
\* (*{ by (prover:"expandenabled") }*)
ExpandENABLED == TRUE  (*{ by (prover:"expandenabled") }*)
\* (*{ by (prover:"expandcdot") }*)
ExpandCdot == TRUE  (*{ by (prover:"expandcdot") }*)
\* (*{ by (prover:"autouse") }*)
AutoUSE == TRUE  (*{ by (prover:"autouse") }*)
\* (*{ by (prover:"lambdify") }*)
Lambdify == TRUE  (*{ by (prover:"lambdify") }*)
\* (*{ by (prover:"enabledaxioms") }*)
ENABLEDaxioms == TRUE  (*{ by (prover:"enabledaxioms") }*)
\* (*{ by (prover:"enabledrewrites") }*)
ENABLEDrewrites == TRUE  (*{ by (prover:"enabledrewrites") }*)
\* (*{ by (prover:"enabledrules") }*)
ENABLEDrules == TRUE  (*{ by (prover:"enabledrules") }*)
\* (*{ by (prover:"levelcomparison") }*)
LevelComparison == TRUE  (*{ by (prover:"levelcomparison") }*)

(**************************************************************************)
(* PROOF RULES FOR THE TEMPORAL QUANTIFIERS \EE AND \AA                   *)
(*                                                                        *)
(* The pragmas EEIntro, EEElim, AAIntro, AAElim, EEHistory, EEClock and   *)
(* EEProphecy invoke proof rules for the temporal quantifiers.  A rule is *)
(* checked by tlapm itself: it inspects the proof obligation (the goal,   *)
(* the usable facts, and also the hidden hypotheses and definitions) and  *)
(* either accepts it or fails with a message that says which condition    *)
(* does not hold.  No backend prover is called for such an obligation,    *)
(* and such a pragma cannot be combined with a backend in the same BY.    *)
(* The backend provers do not reason about \EE and \AA; the PTL backend   *)
(* treats a formula \EE x : F as an atom.                                 *)
(*                                                                        *)
(* Conventions.                                                           *)
(*  - The "usable facts" are the facts cited in the BY and the other      *)
(*    usable facts of the context.  A goal A => G is read as the goal G   *)
(*    with the conjuncts of A as additional usable facts ("antecedents"). *)
(*  - A fact                                                              *)
(*        ASSUME NEW VARIABLE x, H1, ..., Hn PROVE A => C                 *)
(*    is read as: variables x; hypotheses the conjuncts of H1, ..., Hn    *)
(*    and of A; conclusion C.  The fact must have been PROVED: a step of  *)
(*    the current proof, a SUFFICES step being justified, or a theorem.   *)
(*    A "side hypothesis" is a hypothesis of such a fact that does not    *)
(*    mention x and is a usable fact.                                     *)
(*  - Formulas are compared after expanding ALL definitions (also the     *)
(*    ones that are not cited in the BY), up to the names of bound        *)
(*    variables, the form of conjunctions (lists or /\), and the          *)
(*    orientation of equations.  No DEF clause is needed for the rules.   *)
(*  - All conditions are also checked after expanding all definitions.    *)
(*    The levels of expressions are checked strictly, as SANY does:       *)
(*    [](x' = x), [][ []P ]_v or \EE x : x' = x are not accepted.         *)
(*  - "Invariant under stuttering" means: built from state predicates,    *)
(*    [][A]_v, <><<A>>_v, WF, SF with the temporal operators, Boolean     *)
(*    connectives, quantifiers over state-level sets, \EE and \AA.  An    *)
(*    action such as x' = x is not, a TEMPORAL parameter is not, and an   *)
(*    ASSUME ... PROVE that declares a variable or a non-constant         *)
(*    parameter is not.                                                   *)
(*  - A variable is "new for" a formula if it does not occur in the       *)
(*    formula after expanding all definitions.                            *)
(*  - \EE x, y : F binds several variables; a fact must then declare      *)
(*    as many variables, in the same order.                               *)
(*  - The eigenvariables need names different from the bound variables in *)
(*    scope (SANY forbids the reuse of a name).  The PTL backend uses a   *)
(*    cited fact ASSUME NEW VARIABLE h PROVE F(h) only for a variable     *)
(*    with the same name h.                                               *)
(*                                                                        *)
(* EEIntro (two forms; the goal is \EE x : F in both).                    *)
(*  1. Witness variables.  For declared variables v (VARIABLE or NEW      *)
(*     VARIABLE), pairwise distinct and new for \EE x : F, every conjunct *)
(*     of F with v for x is a usable fact.  F must not mention a STATE,   *)
(*     ACTION or TEMPORAL parameter.  Example:                            *)
(*        <1>1. H(v)                                                      *)
(*        <1>2. \EE h : H(h)             BY <1>1, EEIntro                 *)
(*  2. Witness state functions.  A proved fact with conclusion F whose    *)
(*     hypotheses are exactly one [](x = t) for each bound variable x,    *)
(*     where t is a state function that mentions no variable of the fact, *)
(*     and side hypotheses.  (If F is P => Q, the conclusion may be Q and *)
(*     conjuncts of P may be hypotheses.)  Example:                       *)
(*        <1>1. ASSUME NEW VARIABLE h                                     *)
(*              PROVE  Spec /\ [](h = hbar) => HSpec(h)                   *)
(*        <1>2. Spec => \EE h : HSpec(h)   BY <1>1, EEIntro               *)
(*     In the proof of <1>1 with PTL, write (h = hbar)' and not           *)
(*     h' = hbar'.                                                        *)
(*  In both forms the body of every temporal quantifier of the goal must  *)
(*  be invariant under stuttering; in the second form this is also        *)
(*  required of the assumptions of the context and the antecedents.       *)
(*                                                                        *)
(* EEElim.  The goal is G.  A usable fact \EE x : F (or B => \EE x : F    *)
(* with the conjuncts of B usable) and a proved fact with conclusion G    *)
(* whose hypotheses are conjuncts of F and side hypotheses.               *)
(* Conditions: G, the antecedents of the goal and ALL ASSUMPTIONS in      *)
(* scope (hypotheses of the theorem and of the enclosing steps, HAVE,     *)
(* CASE, PICK, also when they are not usable) are invariant under         *)
(* stuttering, and the domains of the declared constants are state-level. *)
(* Proved facts of any form may be in scope.  Examples:                   *)
(*        <1>1. \EE h : H(h)                                              *)
(*        <1>2. ASSUME NEW VARIABLE h PROVE H(h) => G                     *)
(*        <1>3. G                        BY <1>1, <1>2, EEElim            *)
(*  or                                                                    *)
(*        <1>2. SUFFICES ASSUME NEW VARIABLE h, H(h) PROVE G              *)
(*              BY <1>1, EEElim                                           *)
(*  (The reason for the conditions: \EE h : H(h) provides a behavior that *)
(*  satisfies H(h) and differs from the current one by the values of h    *)
(*  AND BY STUTTERING STEPS.  An assumption such as y' # y, true of the   *)
(*  current behavior, need not hold for that behavior.)                   *)
(*                                                                        *)
(* AAIntro.  The goal is \AA x : F.  A proved fact with conclusion F all  *)
(* of whose hypotheses are side hypotheses (if F is P => Q, the           *)
(* conclusion may be Q and conjuncts of P may be hypotheses).  Same       *)
(* conditions on the assumptions and antecedents as for EEElim.  Example: *)
(*        <1>1. ASSUME NEW VARIABLE b PROVE Cut(b) => P(b)                *)
(*        <1>2. \AA b : Cut(b) => P(b)   BY <1>1, AAIntro                 *)
(*                                                                        *)
(* AAElim.  A usable fact \AA x : F; the goal is F with declared          *)
(* variables v for x, with the same conditions on v and F as in the first *)
(* form of EEIntro.  Example:                                             *)
(*        <1>1. \AA b : P(b)                                              *)
(*        <1>2. P(v)                     BY <1>1, AAElim                  *)
(*                                                                        *)
(* EEHistory (history variable).  The goal is                             *)
(*        \EE h : /\ h = f                                                *)
(*                /\ [][v' # v /\ h' = g]_<<h, v>>                        *)
(* where f and v are state functions that do not mention h, and g is an   *)
(* action in which h occurs only where it stands for its value in the     *)
(* current state: not under a prime, UNCHANGED, ENABLED, \cdot, [A]_w,    *)
(* nor as an argument of an operator other than the builtin constant      *)
(* operators and declared CONSTANT operators.  g may mention h, primed    *)
(* and unprimed other variables, and ENABLED formulas without h.  The     *)
(* subscript may be <<v, h>> or <<h, v1, ..., vn>> for v = <<v1, .., vn>>;*)
(* the first conjunct of the action may be v # v'.  Example:              *)
(*        <1>1. \EE h : (h = 0) /\ [][x' # x /\ h' = h + 1]_<<h, x>>      *)
(*              BY EEHistory                                              *)
(*                                                                        *)
(* EEClock.  The goal is                                                  *)
(*        \EE t : (t = FALSE) /\ [][t' = ~t]_t /\ []<><<t' = ~t>>_t       *)
(* (t changes at every step of the behavior).                             *)
(*                                                                        *)
(* EEProphecy (prediction of one step).  With the usable facts            *)
(*        Pi # {}      and      [][C => \E i \in Pi : P(i)]_v             *)
(* the goal is                                                            *)
(*        \EE p : /\ p \in Pi                                             *)
(*                /\ [][/\ v' # v                                         *)
(*                      /\ IF C THEN P(p) /\ p' \in Pi                    *)
(*                              ELSE p' = p]_<<p, v>>                     *)
(* The guard may be omitted on both sides:                                *)
(*        [][\E i \in Pi : P(i)]_v                                        *)
(*        [][v' # v /\ P(p) /\ p' \in Pi]_<<p, v>>                        *)
(* Pi is a constant, v a state function, C and P(i) are actions; p does   *)
(* not occur in Pi, v, C; in P(i) the identifier i occurs only where the  *)
(* h of EEHistory may occur.  The two premises may be antecedents of the  *)
(* goal.  (p predicts an i that satisfies P(i) at the next step that      *)
(* changes v and satisfies C.)  Example:                                  *)
(*        THEOREM (Int # {}) /\ [][\E i \in Int : Send => x' = i]_x       *)
(*                => \EE p : /\ p \in Int                                 *)
(*                           /\ [][/\ x' # x                              *)
(*                                 /\ Send => x' = p                      *)
(*                                 /\ p' \in Int]_<<p, x>>                *)
(*        BY EEProphecy                                                   *)
(*                                                                        *)
(* The option --debug tquant of tlapm prints, for every obligation, the   *)
(* hypotheses with their status (proved fact or assumption) and whether   *)
(* they are invariant under stuttering.                                   *)
(**************************************************************************)
\* (*{ by (prover:"eeintro") }*)
EEIntro == TRUE  (*{ by (prover:"eeintro") }*)
\* (*{ by (prover:"eeelim") }*)
EEElim == TRUE  (*{ by (prover:"eeelim") }*)
\* (*{ by (prover:"aaintro") }*)
AAIntro == TRUE  (*{ by (prover:"aaintro") }*)
\* (*{ by (prover:"aaelim") }*)
AAElim == TRUE  (*{ by (prover:"aaelim") }*)
\* (*{ by (prover:"eehistory") }*)
EEHistory == TRUE  (*{ by (prover:"eehistory") }*)
\* (*{ by (prover:"eeclock") }*)
EEClock == TRUE  (*{ by (prover:"eeclock") }*)
\* (*{ by (prover:"eeprophecy") }*)
EEProphecy == TRUE  (*{ by (prover:"eeprophecy") }*)

(* The operators EnabledWrapper and CdotWrapper occur in an intermediate  *)
(* representation within TLAPM.                                           *)
EnabledWrapper(Op(_)) == FALSE
CdotWrapper(Op(_)) == FALSE

(***************************************************************************)
(* The following may be used in a `BY ONLY ThmName` for unit testing the   *)
(* triviality checks in TLAPM.                                             *)
(***************************************************************************)
\* (*{ by (prover:"trivial") }*)
Trivial == TRUE  (*{ by (prover:"trivial") }*)


=============================================================================

The material below is obsolete: the TLA proof rules below are superseded by
the PTL decision procedure, and their formulation is unsound for the semantics
of temporal reasoning that TLAPS adopts.

----------------------------------------------------------------------------
(***************************************************************************)
(*                           TEMPORAL LOGIC                                *)
(*                                                                         *)
(* The following rules are intended to be used when TLAPS handles temporal *)
(* logic.  They will not work now.  Moreover when temporal reasoning is    *)
(* implemented, these rules may be changed or omitted, and additional      *)
(* rules will probably be added.  However, they are included mainly so     *)
(* their names will be defined, preventing the use of identifiers that are *)
(* likely to produce name clashes with future versions of this module.     *)
(***************************************************************************)


(***************************************************************************)
(* The following proof rules (and their names) are from the paper "The     *)
(* Temporal Logic of Actions".                                             *)
(***************************************************************************)
THEOREM RuleTLA1 == ASSUME STATE P, STATE f,
                           P /\ (f' = f) => P'
                    PROVE  []P <=> P /\ [][P => P']_f

THEOREM RuleTLA2 == ASSUME STATE P, STATE Q, STATE f, STATE g,
                           ACTION A, ACTION B,
                           P /\ [A]_f => Q /\ [B]_g
                    PROVE  []P /\ [][A]_f => []Q /\ [][B]_g

THEOREM RuleINV1 == ASSUME STATE I, STATE F,  ACTION N,
                           I /\ [N]_F => I'
                    PROVE  I /\ [][N]_F => []I

THEOREM RuleINV2 == ASSUME STATE I, STATE f, ACTION N
                    PROVE  []I => ([][N]_f <=> [][N /\ I /\ I']_f)

THEOREM RuleWF1 == ASSUME STATE P, STATE Q, STATE f, ACTION N, ACTION A,
                          P /\ [N]_f => (P' \/ Q'),
                          P /\ <<N /\ A>>_f => Q',
                          P => ENABLED <<A>>_f
                   PROVE  [][N]_f /\ WF_f(A) => (P ~> Q)

THEOREM RuleSF1 == ASSUME STATE P, STATE Q, STATE f,
                          ACTION N, ACTION A, TEMPORAL F,
                          P /\ [N]_f => (P' \/ Q'),
                          P /\ <<N /\ A>>_f => Q',
                          []P /\ [][N]_f /\ []F => <> ENABLED <<A>>_f
                   PROVE  [][N]_f /\ SF_f(A) /\ []F => (P ~> Q)

(***************************************************************************)
(* The rules WF2 and SF2 in "The Temporal Logic of Actions" are obtained   *)
(* from the following two rules by the following substitutions: `.         *)
(*                                                                         *)
(*          ___        ___         _______________                         *)
(*      M <- M ,   g <- g ,  EM <- ENABLED <<M>>_g       .'                *)
(***************************************************************************)
THEOREM RuleWF2 == ASSUME STATE P, STATE f, STATE g, STATE EM,
                          ACTION A, ACTION B, ACTION N, ACTION M,
                          TEMPORAL F,
                          <<N /\ B>>_f => <<M>>_g,
                          P /\ P' /\ <<N /\ A>>_f /\ EM => B,
                          P /\ EM => ENABLED A,
                          [][N /\ ~B]_f /\ WF_f(A) /\ []F /\ <>[]EM => <>[]P
                   PROVE  [][N]_f /\ WF_f(A) /\ []F => []<><<M>>_g \/ []<>(~EM)

THEOREM RuleSF2 == ASSUME STATE P, STATE f, STATE g, STATE EM,
                          ACTION A, ACTION B, ACTION N, ACTION M,
                          TEMPORAL F,
                          <<N /\ B>>_f => <<M>>_g,
                          P /\ P' /\ <<N /\ A>>_f /\ EM => B,
                          P /\ EM => ENABLED A,
                          [][N /\ ~B]_f /\ SF_f(A) /\ []F /\ []<>EM => <>[]P
                   PROVE  [][N]_f /\ SF_f(A) /\ []F => []<><<M>>_g \/ <>[](~EM)


(***************************************************************************)
(* The following rule is a special case of the general temporal logic      *)
(* proof rule STL4 from the paper "The Temporal Logic of Actions".  The    *)
(* general rule is for arbitrary temporal formulas F and G, but it cannot  *)
(* yet be handled by TLAPS.                                                *)
(***************************************************************************)
THEOREM RuleInvImplication ==
  ASSUME STATE F, STATE G,
         F => G
  PROVE  []F => []G
PROOF OMITTED

(***************************************************************************)
(* The following rule is a special case of rule TLA2 from the paper "The   *)
(* Temporal Logic of Actions".                                             *)
(***************************************************************************)
THEOREM RuleStepSimulation ==
  ASSUME STATE I, STATE f, STATE g,
         ACTION M, ACTION N,
         I /\ I' /\ [M]_f => [N]_g
  PROVE  []I /\ [][M]_f => [][N]_g
PROOF OMITTED

(***************************************************************************)
(* The following may be used to invoke a decision procedure for            *)
(* propositional temporal logic.                                           *)
(***************************************************************************)
PropositionalTemporalLogic == TRUE
=============================================================================
