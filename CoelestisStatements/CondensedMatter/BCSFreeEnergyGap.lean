import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# CD-41 · Finite scalar BCS gap equation from stationarity

For finitely many pairing levels with energies ξ measured from the chemical
potential, use the scalar mean-field free energy Δ²/g − (2/β) Σ log(2 cosh(βE/2)),
where E = sqrt(ξ² + Δ²). With attractive coupling g > 0, inverse temperature
β > 0 and Δ ≠ 0, differentiate the finite sum and divide by Δ to obtain the
finite gap equation. The free energy is the model input. The microscopic
mean-field approximation and the limit to the Matsubara equation are separate.
-/

namespace Coelestis.CondensedMatter

/-- Quasiparticle energy for a scalar gap. -/
noncomputable def bcsLevelEnergy (ξ Δ : ℝ) : ℝ :=
  Real.sqrt (ξ ^ 2 + Δ ^ 2)

/-- Finite mean-field free energy, up to a gap-independent additive constant. -/
noncomputable def bcsFiniteFreeEnergy {ι : Type*} [Fintype ι]
    (ξ : ι → ℝ) (g β Δ : ℝ) : ℝ :=
  Δ ^ 2 / g - (2 / β) * ∑ i, Real.log (2 * Real.cosh (β * bcsLevelEnergy (ξ i) Δ / 2))

/-- A nonzero scalar gap is stationary exactly when it solves the finite BCS equation. -/
theorem bcs_finite_gap_iff_stationary {ι : Type*} [Fintype ι] (ξ : ι → ℝ)
    {g β Δ : ℝ} (_hg : 0 < g) (hβ : 0 < β) (hΔ : Δ ≠ 0) :
    HasDerivAt (bcsFiniteFreeEnergy ξ g β) 0 Δ ↔
      2 / g = ∑ i, Real.sinh (β * bcsLevelEnergy (ξ i) Δ / 2) /
        (Real.cosh (β * bcsLevelEnergy (ξ i) Δ / 2) * bcsLevelEnergy (ξ i) Δ) := by
  sorry

end Coelestis.CondensedMatter
