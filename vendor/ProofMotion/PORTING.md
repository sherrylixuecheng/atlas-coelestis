# ProofMotion — CM-36

Source https://github.com/sarveshkapre/ProofMotion/tree/cf6341620d770421f5987b672010bfb508efb27c, release v0.1.0, original Lean4.15.0; MIT copyright ProofMotion contributors retained in LICENSE. Every copied module retains its exact upstream path.

Selected module: ProofMotion/Isochrony.lean, declaration ProofMotion.common_sphere_iff. Required dependencies only: ProofMotion.Core, ProofMotion.Kernel, ProofMotion.Algebra, ProofMotion.Geometry, ProofMotion.Guides, ProofMotion.Continuous, ProofMotion.Clock. No other upstream modules, executables or scripts copied.

Scope: Rational three-dimensional guide endpoints and a uniform field g. The system is valid when the guide list is nonempty and every guide has nonzero displacement d from start to stop, positive field projection g·d and nonnegative radius; e is a rational with e >= 0. All starting displacements lie on the sphere centered at -e*g/4 through the origin iff each guide's arrival time equals sqrt(e). The arrival time is the model's closed form t² = 2|d|²/(g·d) (Kernel.lean:27), not derived from equations of motion. Each guide may have its own translated stop. The motion is the released-from-rest projected-acceleration straight-guide model with a perfectly inelastic catch; friction, collisions between guides, arbitrary constraints and interaction forces are not covered. Human scientific review pending.

Compatibility edits (fixer GPT-6.1 Sol medium, confirmed from this worker initial spawn configuration by the root agent; no local proof authorship inferred):
- ProofMotion/Core.lean: obsolete Batteries.Data.Rat.Basic import replaced by current core Init.Data.Rat.
- ProofMotion/Algebra.lean: Mathlib.Data.Real.Sqrt import replaced by Mathlib.Analysis.SpecialFunctions.Sqrt; obsolete LinearOrderedCommRing binder replaced by equivalent CommRing, LinearOrder, IsStrictOrderedRing assumptions.
- ProofMotion/Clock.lean: remove no-progress dsimp only at he after congrArg; current elaboration already exposes the same expression.
- Other five files unchanged. No definitions or theorem conclusions modified.

Validation: all eight modules compiled in independent output on pinned Atlas Lean4.37.0-rc2/Mathlib using maxSynthPendingDepth3 and maxHeartbeats2000000. Target axioms exactly propext, Classical.choice, Quot.sound. No upstream scripts executed; human scientific review pending.

Module granularity: the eight required source modules contain additional algebra/geometry/trajectory declarations beyond common_sphere_iff. Those declarations remain in the upstream dependency unit; only the named isochronous-sphere iff is selected in the catalogue.
