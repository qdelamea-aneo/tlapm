# Exploration documents

**These are raw working notes of the first phase, with paths of the machine where they were written; the report on the current version is in [`../rapport/`](../rapport/README.md) (in French).**

Working documents of the exploration, kept as they were written (English, one author per file).
Absolute paths such as `/home/user/ee-work/...` and `/home/user/wt/...` refer to the machine on which the
work was done; the reproducers that matter have been turned into tests under `test/soundness_tests/` and
`test/fast/temporal_quant/`, and the experiment proofs are in `examples/temporal_quantifiers/`.

| Directory | Content |
|---|---|
| `notes/` | T1-T5: theory (Specifying Systems, TLA rules, Auxiliary Variables, Prophecy Made Simple, machine closure). C1-C7: tlapm code and upstream issues. `P3-P4-integration-log.md`: log of the integration (French). |
| `design/` | Design of the rules (v1, v2). |
| `review/` | Semantic review (R1) and usability review (R4) of the design. |
| `impl/` | One report per work package (A: atoms and sequents, B: front end, C: rules) and per fix round. |
| `verify/` | Independent reviews of work packages A and B. |
| `redteam/`, `redteam2/`, `redteam3/`, `redteam4/` | Reports of the adversarial rounds. |
| `experiments/` | Reports of the four experiments. |
