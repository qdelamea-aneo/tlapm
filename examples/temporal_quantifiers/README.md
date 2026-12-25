# Proofs with the temporal quantifiers `\EE` and `\AA`

These modules exercise the proof rules for temporal quantification
(`EEIntro`, `EEElim`, `AAIntro`, `AAElim`, `EEHistory`, `EEClock`, `EEPace`,
`EEProphecy`; see the comments in `library/TLAPS.tla`). Every module that is
not named `Neg*` is completely proved, with the default parser and with
`--parser sany`, and contains no `OMITTED` step, with one exception stated
below. The modules named `Neg*` are negative controls: each contains false
variants of the theorems of its neighbours and must keep failed obligations.

Run one module with

    tlapm --cleanfp File.tla
    tlapm --cleanfp --parser sany File.tla

## `history_variable/` — refinement with a history variable, and recovering properties

| Module | Content |
|---|---|
| `MinMax1`, `MinMax2` | The two specifications of "Auxiliary Variables in TLA+", section 3. |
| `MinMaxRefine` | `Spec2 => \EE g : SpecH(g)` (rule `EEHistory`), `SpecH => Spec1`, hence `Spec2 => \EE y : Spec1`. |
| `MinMaxProps` | A safety and a liveness property proved for the high-level specification and transferred to the low-level one through the refinement. |
| `Queue`, `Log`, `QueueLog`, `QueueProps` | A queue refines a log with a read position; the witness needs a history variable. |
| `NegMinMax`, `NegQueue` | Negative controls. |

## `machine_closure/` — closure and machine closure

The closure of `F(x)` is written with a "cut" variable:

    Cut(b)  == b = TRUE /\ [][b = TRUE /\ b' = FALSE]_b /\ <>(b = FALSE)
    CL_F(x) == \AA b : Cut(b) => \EE y : F(y) /\ [](b => y = x)

`(S, L)` is machine closed iff `S => CL_{S /\ L}`. That this formula expresses
the semantic closure is a hand argument, not a checked theorem.

| Module | Content |
|---|---|
| `CounterMC`, `CounterFair` | A counter: `S <=> CL_S`, and machine closure with weak fairness. |
| `TwoCountersMC`, `ProdCons`, `ProdConsMC`, `ProdConsFair`, `ToggleSF` | Two variables, weak and strong fairness. |
| `FairMC`, `FairMC2`, `FairSF2` | Generic theorems (fairness on subactions gives machine closure), instantiated by the modules above. |
| `CutPoint`, `NotMachineClosed` | Five proofs that a pair is NOT machine closed, among them the example (8.40) of *Specifying Systems*. |

## `prophecy_stuttering/` — prophecy and stuttering variables

| Module | Content |
|---|---|
| `SendInt1`, `SendInt2`, `SendIntP` | "Prophecy Made Simple": `Spec <=> \EE z : I2(z)!Spec` with one prediction (rule `EEProphecy`). |
| `LossyBatch` | One prophecy variable whose value is a function: the fate of every message of a batch is predicted, and all predictions are consumed by one step. |
| `SendSet`, `SendSetUndo`, `SendSetUndoEE` | A set of predictions over a finite set `Data`, by induction on the set. |
| `SendSetUndoGeneral` | The same for an arbitrary set. It has ONE `OMITTED` step: an instance of a rule for arrays of predictions that is proposed in the module header and not implemented. |
| `ClockCountdown` | What `EEClock` and `EEHistory` give without inserting steps: a counter that runs while the visible variable stutters. |
| `StutterPace`, `HourMin`, `HourEE` | Stuttering variables (rule `EEPace`): `Hour => \EE m : HourMin`. |
| `NegArray`, `NegControls`, `NegHour`, `NegUndo` | Negative controls. |

## `hidden_variable/` — the canonical form `Spec == \EE q : Inner(q)!Spec`

| Module | Content |
|---|---|
| `Channel`, `InnerFIFO`, `InnerTwoStage`, `InnerRing` | Specifications with an internal variable (after *Specifying Systems*, chapter 4). |
| `HiddenSpecs` | Three buffer specifications, each with its internal variables hidden: `FIFO`, `TwoStage`, `Ring`. |
| `RefineFIFO` | A two-stage buffer with visible variables implements the FIFO whose queue is hidden. |
| `TwoStageFIFO` | `TwoStage => FIFO`: both sides hide their internal variables. |
| `RingTwoStage`, `Chain` | `Ring => TwoStage` (two hidden variables on the abstract side), and `Ring => FIFO` by transitivity, with PTL alone. |
| `Visible` | Visible consequences of `FIFO` proved through the hidden variable (`EEElim`), and the duality of `\EE` and `\AA`. |
| `AnyEnvironment` | `\AA` read as "whatever the environment does": an arbiter and its request line. |

## Things to know when writing such proofs

- The fairness condition of an instantiated module is opaque to the backends.
  Define the fairness formula (and its `ENABLED` predicate) in the inner
  module and prove what is needed about it there.
- For PTL, `a # b` and `~(a = b)` are different atoms, and so are
  `\EE s : A /\ B` and the same formula written as a bulleted list.
- A lemma `ASSUME NEW VARIABLE h PROVE ...` is used by PTL only for a variable
  of the same name; use `AAIntro` / `AAElim` to rename.
- Nested quantifiers are eliminated one at a time; there is no rule for
  monotonicity under a quantifier.
