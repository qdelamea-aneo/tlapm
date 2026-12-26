# Lock and Peterson: two added variables, and the proof that they are harmless

This directory builds on a published example of
[tlaplus/Examples](https://github.com/tlaplus/Examples), `specifications/locks_auxiliary_vars`. Its modules `Lock`,
`Peterson`, `LockHS` and `Stuttering` are copied here without any change; `ORIGIN.md` gives their commit and their
licence. The new modules prove a statement that the example gives only in a comment.

## The published example

`Lock` is an abstract lock for two processes: a process takes it in one step, `l1`. `Peterson` is Peterson's algorithm,
which needs three steps, `a1`, `a2` and `a3`, and has two more variables, `c` and `turn`. The example proves with TLAPS
that each one implements the other:

| Published theorem | Module | Meaning |
|---|---|---|
| `Spec => L!Spec` | `Peterson` | Peterson implements Lock |
| `SpecHS => Spec` | `LockHS` | LockHS implements Lock |
| `SpecHS => P!Spec` | `LockHS` | LockHS implements Peterson |

The first theorem is an ordinary refinement: a function of the state of `Peterson` gives the state of `Lock`. In the
other direction, a function of the state is not enough: `Lock` does not contain the value of `turn`, and it has no steps
for `a2` and `a3`. So the example uses `LockHS`, which is `Lock` with two *auxiliary variables*:

- `h_turn` is a *history variable*. It records what `turn` would be.
- `s` is a *stuttering variable*. It adds two steps after each step `l1`, in which `pc` and `lock` do not change.

## What the published theorems do not say

An auxiliary variable must be harmless: if we look only at `pc` and `lock`, `LockHS` must have the same behaviors as
`Lock`. One half is the theorem `SpecHS => Spec`. The other half is that *every behavior of `Lock` is still possible in
`LockHS`*, and no theorem says it. Without it, `SpecHS => P!Spec` says nothing about `Lock`: the two theorems of `LockHS`
would also hold if `SpecHS` were `FALSE`.

The example does not hide this. It takes the variables from a method, that of the paper *Auxiliary Variables in TLA+*
(Lamport, Merz), which explains why a variable that is added by its rules is harmless. `LockHS` also proves one of the
conditions of these rules, `StutterConstantCondition`. But that `LockHS` follows the rules, and that the rules are right,
is an argument on paper. TLAPS does not check it.

**This matters: the mistake is possible, and the published proofs do not see it.** `LockHSBad` is `LockHS` with one
condition more, in the step that gives back the lock:

    \/ NoStutter(NoHistoryChange(l2(self)))                         LockHS
    \/ NoStutter(NoHistoryChange(l2(self)) /\ h_turn = 2)           LockHSBad

An auxiliary variable must never forbid a step, but here `h_turn` does. When process 2 is at `l2`, `h_turn` is 1, so
process 2 can never give back the lock. Yet:

- all 279 obligations of the published proofs are still proved, `SpecHS => P!Spec` included;
- TLC finds no error in the published model when its check of deadlocks is off (`CHECK_DEADLOCK FALSE`), and even the
  number of distinct states is the same, 28. With this check, which is on by default, TLC reports that process 2 is
  blocked at `l2`.

`LockHSBad` was made for this directory. The published `LockHS` does not have this defect, as the next theorem shows.

## The new theorems

With the temporal quantifier `\EE`, the missing half is a formula: *for every behavior of `Lock`, there are values of
`h_turn` and `s` along the behavior such that `SpecHS` holds*.

| Theorem | Module |
|---|---|
| `Harmless`: `Spec <=> \EE h_turn, s : HS(h_turn, s)!SpecHS` | `LockHSExists` |
| `LockPeterson`: `Spec => \EE h_turn, s : HS(h_turn, s)!PSpec` | `LockHSExists` |
| `LockPetersonLink`: `Spec => \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Link(ppc)` | `LockHSExists` |
| `Equivalence`: `Spec <=> \EE ppc, c, turn : Pet(ppc, c, turn)!Spec /\ []Seen(ppc, c, turn)` | `LockPetersonEquiv` |

`HS(h_turn, s)` is the published `LockHS`, and `PSpec` is its `P!Spec`. `Pet(ppc, c, turn)` is the published `Peterson`,
with the name `ppc` for its variable `pc`.

**`Harmless` is the missing statement**, for the published `LockHS`. With it, the theorem `SpecHS => P!Spec` says
something about `Lock`: this is `LockPeterson`. So the method of the example was applied correctly, and its conclusion
that `Lock` can be refined to `Peterson` is right.

**What remains visible must be written.** The formula `Spec => \EE ppc, c, turn : Pet(ppc, c, turn)!Spec` would say
almost nothing. All the variables of `Peterson` are hidden, so it only says that `Peterson` has a behavior. In
`LockPeterson`, the link with `Lock` is in the refinement mapping, which contains `pc`. `LockPetersonLink` writes it as a
formula, `Link`: a process is at `l0` when it is at `a0` in Peterson, at `l1` when at `a1`, at `cs` when at `a2`, `a3` or
`cs`, and at `l2` when at `a4`.

**`Equivalence` is a stronger theorem, and needs another proof.** The header of `LockHS` speaks of "an equivalence
between the Lock and Peterson specifications". The published refinements use two different mappings. When a process has
just taken the lock, `LockHS` puts it at `a2`, and the mapping of `Peterson` shows `a2` as `l1`: the process still waits.
So the theorems say that each specification implements the other, but each time for another mapping. `Equivalence` uses
only one, that of `Peterson`: `Seen` says that `<<pc, lock>>` is the value of this mapping. Its proof does not use
`LockHS`. The steps `a1` and `a2` must now come *before* the step that takes the lock. At that moment one must already
know which process will take it. This needs a third kind of auxiliary variable, a *prophecy variable*, which predicts the
next process that takes the lock.

## The auxiliary variables of the new proofs

They come from the library of tlapm, where the existence of each variable is a theorem.

| Kind | Library module | `LockHSExists` | `LockPetersonEquiv` |
|---|---|---|---|
| stuttering | `AuxStuttering` | `k`: 2 steps after `l1` | `s`, `m`: 2 steps before `l1` |
| history | `AuxHistory` | `h`: the value of `h_turn` | `h`: the value of `turn` |
| prophecy | `AuxProphecy` | none | `p`: the next process that takes the lock |

Three points that are useful for other proofs:

1. The variable `s` of `LockHS` is a record, and that of the library is a number. The proof does not need the same
   variable: it gives `s` as a function of `k` and `pc` (`sBar`), and the rule `EEIntro` accepts this function.
2. `h_turn` changes during an added step. So `h` is the history of `<<pc, lock, k>>`, not of `<<pc, lock>>`: an auxiliary
   variable is added to all the variables that came before it.
3. If the lock is never taken again, nothing forces the prediction `p` to be right, and the counter `m` can have any
   value. The mapping must be right in this case too. This is why `Entering` tests `pc` and `lock`, and not only `m`.

About 150 lines of the two modules (`RemoveVariables`, `RefinesPeterson`, `PetersonImplementsLock`) prove again what the
published modules prove. tlapm cannot cite a *temporal* theorem of an instance with parameters, such as
`HS(h_turn, s)!AddingVariables`, and with a quantifier the parameters are necessary.

## What is checked

`check.sh`, in the directory above, checks these modules with either parser of tlapm:

| Module | Obligations | |
|---|---|---|
| `Lock`, `Peterson`, `LockHS` | 29, 65, 279 | published, all proved |
| `LockHSBad` | 279 | the wrong variant, all proved |
| `LockHSExists` | 232 | new, all proved |
| `LockPetersonEquiv` | 232 | new, all proved |
| `negative_controls/NegLockHS`, `NegLockPeterson` | 4, 2 | false theorems, all refused |

Each new module takes less than one minute. Some steps of the published proofs are close to the time limit of the provers:
on a loaded machine, run `tlapm --stretch 5`, as `check.sh` does.

The negative controls are single steps or states: `LockHSBad` has no step for a step `l2` of `Lock`; without the history,
the stuttering or the prophecy variable, the step that needs it is not a step of Peterson; and the two published mappings
are not the inverse of each other.

Three models in `tlc` show the same with TLC, on whole behaviors:

| Command | Result |
|---|---|
| `tlc/run.sh LockTLC` | `NoRelease2` is violated: in `Lock`, process 2 can give back the lock. |
| `tlc/run.sh LockHSBadTLC` | No error: in `LockHSBad` it cannot, and the published properties hold. |
| `tlc/run.sh SeenTLC` | `SeenPc` is violated in the third state: the two published mappings differ. |

## What is not checked

- **Liveness.** The published specifications have no fairness condition. The theorems are only about safety: nothing says
  that a process that waits takes the lock.
- **More than two processes.** All the modules are written for two.
- **That `Harmless` is false for `LockHSBad`.** The step and the TLC models above show it, but it is not a theorem of
  tlapm. A proof that fails does not show that a theorem is false.
- **The rules for `\EE`** and the two axioms of `AuxKernel` are not checked in these modules. They are proved in Isabelle:
  see `verified/temporal_quantifiers/README.md`, which also says what is trusted. The proofs here rely, as every proof of
  tlapm, on tlapm and its provers.
- **Review.** The author of the published example has not reviewed this directory.
