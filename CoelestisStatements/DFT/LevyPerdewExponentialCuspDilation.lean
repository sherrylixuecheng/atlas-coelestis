import CoelestisStatements.DFT.LevyPerdewDensityVariation
import QM.Schrodinger.Kato.HydrogenCusp

/-!
# DF-40 · L¹ dilation of a three-dimensional exponential density with a nuclear cusp

On the three-dimensional Cartesian coordinate space, the radial exponential `exp(-a |x|₂)`
with `a > 0` is smooth away from the nucleus and has a spatial cusp there. Positive coordinate
scaling has an explicit scalar derivative even at the cusp. An integrable slower exponential
dominates the scaling difference quotients, supplying DF-37's hypotheses and the actual L¹
derivative. Its zero integral gives invariance of the tangent pairing under constant potential
shifts. The overall normalization of the profile is omitted. This density result leaves the
energy functional derivative and representability as separate problems.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory Set
open scoped Topology
open QM.ManyBody.CoordinateScaling

/-- Three-dimensional radial exponential on Cartesian coordinates using the Euclidean norm. -/
noncomputable def nuclearExponentialDensity (a : ℝ) (x : Site 3) : ℝ :=
  Real.exp (-(a * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖))

/-- The explicit unit-scale tangent, including its continuous representative at the nucleus. -/
noncomputable def nuclearExponentialDilationTangent (a : ℝ) (x : Site 3) : ℝ :=
  (3 - a * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖) * nuclearExponentialDensity a x

/-- The spatial density has a genuine cusp at the nucleus for every positive exponent. -/
theorem nuclearExponentialDensity_not_differentiableAt_zero (a : ℝ) (ha : 0 < a) :
    ¬ DifferentiableAt ℝ (nuclearExponentialDensity a) 0 := by
  sorry

/-- Positive-exponent nuclear cusp profiles satisfy the DF-37 dominated-slope criterion. -/
theorem densityDilationRegularity_of_nuclearExponential (a : ℝ) (ha : 0 < a) :
    DensityDilationRegularity (nuclearExponentialDensity a) := by
  sorry

/-- The three-dimensional positive-scale densities realize an L¹ curve with the explicit
exponential tangent at unit scale. -/
theorem exists_scaleDensity_hasDerivAt_L1_of_nuclearExponential (a : ℝ) (ha : 0 < a) :
    ∃ (u : ℝ → (Site 3 →₁[volume] ℝ))
      (hTangent : Integrable (nuclearExponentialDilationTangent a)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ (nuclearExponentialDensity a)) ∧
        HasDerivAt u (hTangent.toL1 (nuclearExponentialDilationTangent a)) 1 := by
  sorry

/-- The explicit tangent has zero total mass and is invariant under adding a constant to any
potential for which the tangent pairing is integrable. -/
theorem nuclearExponentialDilationTangent_zero_mass_and_pairing (a : ℝ) (ha : 0 < a) :
    (∫ x, nuclearExponentialDilationTangent a x) = 0 ∧
      ∀ (v : Site 3 → ℝ) (c : ℝ),
        Integrable (fun x => nuclearExponentialDilationTangent a x * v x) →
          (∫ x, nuclearExponentialDilationTangent a x * (v x + c)) =
            ∫ x, nuclearExponentialDilationTangent a x * v x := by
  sorry

end Coelestis.DFT
