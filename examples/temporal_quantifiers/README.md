# Hidden variables and auxiliary variables: examples

A specification often has internal variables that its user must not see. TLA+
hides them with the temporal quantifier `\EE`:

    Spec == \EE q : Inner(q)!Spec

"There are values of `q` along the behavior such that `Inner(q)!Spec` holds."
To prove that an implementation satisfies such a specification, you must give
these values. In a simple case they are a function of the variables of the
implementation, a *refinement mapping*. When there is no such function, you
first add *auxiliary variables* to the implementation: a variable that
remembers the past, predicts the future, or makes additional steps.

These examples show how to do such proofs with tlapm. The auxiliary variables
come from the modules `Aux*` of the standard library. Module `AuxKernel` has
an overview, and each module has a complete example in its header.

## The method

Every refinement proof below has this shape (here with one auxiliary
variable `h`):

    H == INSTANCE AuxHistory WITH Init <- ..., Update <- ...

    THEOREM (\EE m : Low(m)!Spec) => \EE y : High(y)!Spec
    <1>1. SUFFICES ASSUME NEW VARIABLE m, Low(m)!Spec          name the hidden
                   PROVE  \EE y : High(y)!Spec                 variable of the
      BY EEElim                                                implementation
    <1>2. \EE h : H!History(<<x, m>>, h)                       h exists
      BY H!HistoryExists, AAElim
    <1>3. SUFFICES ASSUME NEW VARIABLE h, H!History(<<x, m>>, h)
                   PROVE  \EE y : High(y)!Spec                 name it
      BY <1>2, EEElim
    <1>4. High(ybar(m, h))!Spec                                an ordinary
      BY <1>1, <1>3, Refinement, PTL                           refinement proof
    <1>. QED BY <1>4, EEIntro                                  ybar(m, h) is y

## Reading order

Start with `1_first_steps` (one page per module), then read `QuizRefine` in
`6_combined`: it uses a history, a prophecy and a stuttering variable in one
short proof. After this, take what you need.

### `1_first_steps`: one module of the library at a time

The examples of the headers of the library, as modules that you can run and
change.

| Module | Shows |
|---|---|
| `HistoryExample` | A history variable: the specification remembers more than the implementation. |
| `ProphecyExample` | A prophecy variable: the specification chooses earlier than the implementation. |
| `ProphecyArrayExample` | Several predictions open at the same time, one per index. |
| `StutteringExample` | A stuttering variable: the specification makes more steps. |
| `StutterSetExample` | One additional step for each element of a set. |
| `ClockExample` | A hidden variable that never stops. |
| `QuantifierLaws` | The usual laws: monotonicity, `\/`, `/\`, exchange, renaming. Copy the pattern that you need. |

### `2_hidden_variable`: `\EE` without auxiliary variables

| Module | Shows |
|---|---|
| `RefineFIFO` | A two-stage buffer implements a FIFO whose queue is hidden. |
| `TwoStageFIFO`, `RingTwoStage`, `Chain` | Both sides hide their variables; implementations are composed by transitivity, with PTL alone. |
| `Visible` | Consequences of a specification, proved through its hidden variable. |
| `AnyEnvironment` | `\AA` read as "whatever the environment does". |
| `Channel`, `Inner*`, `HiddenSpecs` | The specifications (after *Specifying Systems*, chapters 4 and 5). |

### `3_history`

| Module | Shows |
|---|---|
| `MinMax1`, `MinMax2`, `MinMaxRefine` | The first example of *Auxiliary Variables in TLA+* (Lamport, Merz), in both directions. |
| `MinMaxProps` | A safety and a liveness property, proved for the simple specification and transferred by the refinement. |
| `Queue`, `Log`, `QueueLog`, `QueueProps` | A queue implements a log with a read position, with fairness. |

### `4_prophecy`

| Module | Shows |
|---|---|
| `SendInt1`, `SendInt2`, `SendIntP` | One prediction (*Prophecy Made Simple*, Lamport, Merz). |
| `LossyBatch` | One prediction whose value is a function: the fate of every message of a batch. |
| `SendSet`, `SendSetUndo`, `SendSetUndoRefine` | An array of predictions, for an arbitrary set of data. |

### `5_stuttering`

| Module | Shows |
|---|---|
| `HourMin`, `HourRefine` | A clock that shows hours implements a clock that hides its minutes, with fairness. |
| `ClockCountdown` | A hidden counter that runs while the visible variable does not change. |

### `6_combined`: several auxiliary variables in one proof

| Module | Auxiliary variables | Theorem |
|---|---|---|
| `QuizRefine` | history, prophecy, stuttering | A quiz that chooses each number when it shows it implements one that chooses it before and never repeats a number. |
| `MaxRefine` | history, stuttering | A server that keeps the maximum implements one that keeps all numbers. |
| `TicketRefine` | history, prophecy | Tickets drawn when they are printed implement tickets drawn in advance. |
| `CoinRefine` | prophecy, stuttering | A coin whose side is chosen when it is shown is equivalent to a coin that lands before. |
| `DiskRefine`, `DiskProps` | prophecy, stuttering | A register on two disks, with failures and crashes, implements a crash-safe register, with fairness; two properties are transferred. |
| `SnapRefine` (`SnapStep1`, `SnapStep2`, `SnapFair`) | history, prophecy array, stuttering set | The snapshot algorithm of Afek et al. (simplified) is linearizable, for any sets of readers, writers and values. `SnapFair` adds fairness to the second half. |

**Is every variable necessary?** `6_combined/search` answers this for small
instances: the programs `nomap_*.py` try all functions from the states of the
implementation to the hidden variables of the specification. For each
example above a refinement mapping exists with all the auxiliary variables of
the proof, and with no smaller set of them. (For the snapshot, the search
covers the second half. That a history variable is necessary in the first half
is an argument: `seen` contains values that nobody has read.)

    cd 6_combined/search; python3 nomap_quiz.py

`6_combined/tlc` has TLC models of the same refinements, where the auxiliary
variables are ordinary variables. It is a good way to find a mapping before you
prove it.

### `7_machine_closure`: a different use of `\EE` and `\AA`

The safety part of a formula `F(x)` can be written with a variable `b` that
cuts the behavior:

    Cut(b)  == b = TRUE /\ [][b = TRUE /\ b' = FALSE]_b /\ <>(b = FALSE)
    CL_F(x) == \AA b : Cut(b) => \EE y : F(y) /\ [](b => y = x)

`(S, L)` is machine closed iff `S => CL_{S /\ L}`. That this formula expresses
the closure of the semantics is an argument on paper, not a checked theorem.

| Module | Shows |
|---|---|
| `CounterMC`, `CounterFair` | The simplest case: a counter, with weak fairness. |
| `TwoCountersMC`, `ProdCons`, `ProdConsMC`, `ProdConsFair`, `ToggleSF` | Two variables, weak and strong fairness. |
| `FairMC`, `FairMC2`, `FairSF2` | General theorems: fairness of subactions gives machine closure. |
| `CutPoint`, `NotMachineClosed` | Pairs that are NOT machine closed, among them example (8.40) of *Specifying Systems*. |

### `8_published_locks`: a published example, and the theorem that it leaves open

The modules `Lock`, `Peterson`, `LockHS` and `Stuttering` come from
[tlaplus/Examples](https://github.com/tlaplus/Examples), unchanged. They prove
that Peterson's algorithm implements a lock that is taken in one step, and that
this lock, *with two added variables*, implements Peterson's algorithm. That the
added variables remove no behavior of the lock is not one of their theorems.
With `\EE` it can be written, and proved. The `README.md` of the directory
explains this in detail.

| Module | Shows |
|---|---|
| `LockHSExists` | The two added variables are harmless: `Spec <=> \EE h_turn, s : SpecHS`. Hence the lock implements Peterson's algorithm. |
| `LockPetersonEquiv` | The two specifications are equivalent, for one refinement mapping. This needs a prophecy. |
| `LockHSBad` | A wrong variant of `LockHS`: all the published theorems are still proved. Do not use it as a model. |

### `negative_controls`: false theorems

Every `THEOREM` of a module `NegX` is false, and tlapm must refuse it: exactly
one obligation fails for each. They are variants of the theorems of the module
`X`: an auxiliary variable is missing, updated too early, or predicts too
little. `NegMisuse` collects mistakes that are easy to make. Do not use these
modules as models. (`NegLockHS` belongs to `LockHSExists`, and `NegLockPeterson`
to `LockPetersonEquiv`.)

## Running

    tlapm --cleanfp File.tla                    in the directory of the file
    ./check.sh [tlapm options]                  everything (about fifteen minutes)

Both work also with `--parser sany`. A negative control needs the other
directories: `tlapm -I ../6_combined NegQuiz.tla`. `SnapStep1` and `SnapStep2`
take a few minutes; every other module takes less than one.

## Things to know when you write such proofs

**About auxiliary variables**
- *The tuple given to a stuttering theorem* must contain all the variables that
  can change alone. A variable that is left out may change during an inserted
  step.
- *A prediction that is never used can be wrong.* If the implementation stops,
  nothing forces the prediction to be possible. Either the specification
  accepts any value until it is used (`QuizRefine`), or the mapping corrects
  the value (`TicketRefine`).
- *Order.* Auxiliary variables are independent, unless one is defined from
  another. Then the first belongs to the tuple of the second (`q` depends on
  `p` in `SnapStep2`).

**About the rules**
- `EEIntro` accepts an expression for a hidden variable, except when the
  variable occurs inside `ENABLED`, hence in a fairness condition. In this case
  prove the refinement for a new variable that is always equal to the
  expression:
  `ASSUME NEW VARIABLE y PROVE [](y = ybar) => High(y)!Spec BY ...`, then
  `EEIntro` (`DiskRefine`, `HourRefine`).
- To rename a quantified variable, or to weaken a quantified formula, use
  `EEElim` and `EEIntro` (`QuantifierLaws`).

**About PTL**
- PTL treats a formula without temporal operators as an atom. The premises and
  the conclusion must use the same names: state the facts about the first state
  with `H!HistoryInit(v, h)` and those about one step with
  `[H!HistoryNext(v, h)]_<<h, v>>`, and use `DEF H!History` only in the last
  step.
- Prove the facts about one step BEFORE you assume a temporal formula. A fact
  proved under a temporal assumption holds only now, not at every moment.
- A lemma `ASSUME NEW VARIABLE h PROVE ...` is used by PTL only for a variable
  with the same name.
- For fairness, define the formula and its `ENABLED` predicate in the inner
  module (`FairRd` and `CanRd` in `SnapLate`), and prove what you need about
  these names.
