# Atlas v4.37.0-rc2 compatibility

[Apsiape/undecidable-phase-diagram](https://github.com/Apsiape/undecidable-phase-diagram/tree/007fbc270ce5769847d70e25733f608e3a82822a), release `v1.2.0`, upstream Lean `v4.35.0`. The Lean sources are dual-licensed under MIT and Apache-2.0. The repository also supplies notice and rights files.

Fixer is GPT-6.1 Sol medium. The [patch](compatibility.patch) records eight proof-level compatibility edits.

- `UndecidablePhaseDiagram/Background/Conditioning.lean` gives the outside-set witness an explicit membership type for the indicator rewrite.
- `UndecidablePhaseDiagram/Background/Label.lean` uses Mathlib's multiplicity divisibility lemmas via `Nat.padicValNat_def`.
- `UndecidablePhaseDiagram/Background/Ready.lean` unfolds the valuation with `Nat.padicValNat_def` before the product rewrite.
- `UndecidablePhaseDiagram/Payload/Graph.lean`, `UndecidablePhaseDiagram/Gibbs/Dobrushin.lean` and `UndecidablePhaseDiagram/Gibbs/Product.lean` use the current `Sym2` induction case name `mk`.
- `UndecidablePhaseDiagram/Peierls/Limit.lean` uses an explicit division congruence to avoid elaboration timeout.
- `UndecidablePhaseDiagram/Gibbs/Site.lean` uses the current name `Measurable.tsum`.

The selected closure contains 71 modules and three indexed declarations in `UndecidablePhaseDiagram.Main`. Theorem A and Corollary B retain H1 and H2 as explicit arguments. The compatibility build and declaration-level axiom audit passed.
