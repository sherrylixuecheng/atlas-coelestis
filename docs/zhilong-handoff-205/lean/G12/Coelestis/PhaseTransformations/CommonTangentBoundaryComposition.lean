import Coelestis.PhaseTransformations.RegularSolution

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
  have hB : ∀ p y, y ∈ Icc (0 : ℝ) 1 → (0 : ℝ) ≤ boundaryTangentPair p y := by
    intro p y hy
    fin_cases p
    · change (0 : ℝ) ≤ y
      exact hy.1
    · change (0 : ℝ) ≤ (y - 1 / 2) ^ 2
      positivity
  have hZero : boundaryTangentPair 0 0 = 0 := rfl
  have hHalf : boundaryTangentPair 1 (1 / 2) = 0 := by
    change ((1 : ℝ) / 2 - 1 / 2) ^ 2 = 0
    norm_num
  apply equilibriumGibbs_eq_twoPhase_of_line_le hB le_rfl (by norm_num) (by norm_num)
  intro p y hy
  rw [hZero, hHalf]
  have h := hB p y hy
  have hLine : (0 : ℝ) + (0 - 0) / (1 / 2 - 0) * (y - 0) = 0 := by norm_num
  rw [hLine]
  exact h

/-- At the boundary composition the curve is not tangent to the chord. -/
theorem boundaryTangentPair_not_tangent :
    deriv (boundaryTangentPair 0) 0 ≠
      (boundaryTangentPair 1 (1 / 2) - boundaryTangentPair 0 0) / (1 / 2 - 0) := by
  have hDeriv : deriv (boundaryTangentPair 0) 0 = 1 := by
    change deriv (fun y : ℝ => y) 0 = 1
    exact (hasDerivAt_id' (0 : ℝ)).deriv
  have hZero : boundaryTangentPair 0 0 = 0 := rfl
  have hHalf : boundaryTangentPair 1 (1 / 2) = 0 := by
    change ((1 : ℝ) / 2 - 1 / 2) ^ 2 = 0
    norm_num
  rw [hDeriv, hZero, hHalf]
  norm_num

/-- One-sided replacement of tangency: a line through `(0, g 0)` that stays below `g` on `[0, 1]`
has slope at most the right derivative of `g` at `0`. -/
theorem slope_le_rightDeriv_of_line_le {g : ℝ → ℝ} {s g' : ℝ}
    (hDeriv : HasDerivWithinAt g g' (Ioi 0) 0)
    (hLine : ∀ y ∈ Icc (0 : ℝ) 1, g 0 + s * y ≤ g y) : s ≤ g' := by
  have hSet : Ioi (0 : ℝ) \ {0} = Ioi 0 := by
    ext y
    simp only [mem_sdiff, mem_Ioi, mem_singleton_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne'⟩⟩
  have hTendsto := hasDerivWithinAt_iff_tendsto_slope.mp hDeriv
  rw [hSet] at hTendsto
  apply ge_of_tendsto hTendsto
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with y hy
  rw [slope_def_field, le_div_iff₀ (by linarith [hy.1])]
  have := hLine y ⟨hy.1.le, hy.2.le⟩
  linarith

end Coelestis.PhaseTransformations
