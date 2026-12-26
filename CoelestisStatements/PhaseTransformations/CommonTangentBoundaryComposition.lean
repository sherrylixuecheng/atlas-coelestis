import CoelestisStatements.PhaseTransformations.RegularSolution

/-!
# PT-02 · Coexistence at a boundary composition is not a common tangent

Theory: binary equilibrium Gibbs energy as the convex envelope of the phase curves on `[0, 1]`.

Results. (1) For the two curves `g₀(y) = y` and `g₁(y) = (y - 1/2)²` the chord from composition
`0` to `1/2` lies below both curves, the two phases coexist on `[0, 1/2]`, and yet `g₀'(0) = 1`
differs from the chord slope `0`. The interior hypothesis `0 < x₁` of
`equilibriumGibbs_twoPhase_iff_commonTangent` cannot be dropped. (2) At `x₁ = 0` the correct
necessary condition is the inequality `chord slope ≤ g'(0⁺)`.

Proof idea: the line `0` is below both curves; apply the existing sufficiency theorem. The
one-sided condition is the limit of the difference quotients.
Catalogue id: PT-02. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set Filter Topology OMAI.PhyslibBridge.Calphad

namespace Coelestis.PhaseTransformations

/-- Two phase curves whose lowest chord starts at the pure component. -/
noncomputable def boundaryTangentPair : Fin 2 → ℝ → ℝ :=
  ![fun y => y, fun y => (y - 1 / 2) ^ 2]

/-- The two phases coexist on `[0, 1/2]`, with equilibrium Gibbs energy zero. -/
theorem boundaryTangentPair_coexist :
    ∀ x ∈ Icc (0 : ℝ) (1 / 2), equilibriumGibbs boundaryTangentPair x =
      twoPhaseEnergy (boundaryTangentPair 0) (boundaryTangentPair 1) x 0 (1 / 2) := by
  sorry

/-- At the boundary composition the curve is not tangent to the chord. -/
theorem boundaryTangentPair_not_tangent :
    deriv (boundaryTangentPair 0) 0 ≠
      (boundaryTangentPair 1 (1 / 2) - boundaryTangentPair 0 0) / (1 / 2 - 0) := by
  sorry

/-- One-sided replacement of tangency: a line through `(0, g 0)` that stays below `g` on `[0, 1]`
has slope at most the right derivative of `g` at `0`. -/
theorem slope_le_rightDeriv_of_line_le {g : ℝ → ℝ} {s g' : ℝ}
    (hDeriv : HasDerivWithinAt g g' (Ioi 0) 0)
    (hLine : ∀ y ∈ Icc (0 : ℝ) 1, g 0 + s * y ≤ g y) : s ≤ g' := by
  sorry

end Coelestis.PhaseTransformations
