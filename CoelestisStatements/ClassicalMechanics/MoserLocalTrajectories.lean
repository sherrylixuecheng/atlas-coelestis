import CoelestisStatements.ClassicalMechanics.MoserVelocityCancellation

/-!
# CM-25 · Local trajectories of the Moser velocity

For a C¹ time-dependent matrix and primitive, invert the matrix at
a nonsingular point by its polynomial adjugate and reciprocal determinant.
The velocity is C¹ there. Adjoin time as an extra coordinate with velocity
one and use Picard–Lindelöf to solve the resulting autonomous ODE.
Nearby initial points have trajectories on a common time interval.
Spatial smoothness of the resulting flow and continuation across a full
Moser homotopy require additional work.
-/

set_option autoImplicit false
open Set
open scoped Matrix ContDiff

namespace Coelestis.ClassicalMechanics

/-- The coordinate Moser velocity is C¹ where the determinant is nonzero. -/
theorem moser_velocity_contDiffAt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Ω : E → Matrix (Fin n) (Fin n) ℝ) (α : E → Fin n → ℝ)
    (p : E) (hΩ : ∀ i j, ContDiffAt ℝ 1 (fun q => Ω q i j) p)
    (hα : ∀ i, ContDiffAt ℝ 1 (fun q => α q i) p) (hdet : (Ω p).det ≠ 0) :
    ContDiffAt ℝ 1 (fun q => moserVelocity (Ω q) (α q)) p := by
  sorry

/-- Local Moser trajectories on a common interval for nearby spatial initial data. -/
theorem moser_local_trajectories {n : ℕ}
    (Ω : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (hΩ : ∀ i j, ContDiffAt ℝ 1 (fun q => Ω q i j) (t₀, x₀))
    (hα : ∀ i, ContDiffAt ℝ 1 (fun q => α q i) (t₀, x₀))
    (hdet : (Ω (t₀, x₀)).det ≠ 0) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ x ∈ Metric.closedBall x₀ r,
      ∃ φ : ℝ → Fin n → ℝ, φ t₀ = x ∧
        ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
          HasDerivAt φ (moserVelocity (Ω (t, φ t)) (α (t, φ t))) t := by
  sorry

end Coelestis.ClassicalMechanics
