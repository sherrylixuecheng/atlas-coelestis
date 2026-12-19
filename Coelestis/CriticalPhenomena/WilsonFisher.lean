import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# CP-16 · One-loop Wilson–Fisher fixed point and exponent expansion

For a single real scalar with quartic interaction in the formal dimension `d = 4 - ε`,
use the truncated quartic beta function `-εg + 3g²`, with `g` rescaled to give the loop
coefficient 3 and RG time the logarithm of the momentum scale. The thermal eigenvalue
`y_t = 2 - g` and vanishing anomalous dimension `η = 0` are one-loop inputs.
The exponent scaling relations are explicit hypotheses. Factoring the beta function
gives the non-Gaussian zero, and differentiating it gives the quartic slope. Substitution
in the scaling relations gives the linear terms and exact quadratic remainders of the
truncated model. For `0 < ε ≤ 1`, both `6 - ε` and `2 - ε` are bounded away from zero.

Source: Wilson and Fisher (1972), DOI 10.1103/PhysRevLett.28.240, for the Ising-like
susceptibility coefficient. See Tong, *Statistical Field Theory*, §3.5.1, for the
thermal eigenvalue and the exponent relations.
The perturbative beta coefficients, the scaling relations themselves, and error control
for the untruncated field theory are outside the formalization.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- One-loop quartic beta function in the momentum-scale convention. -/
def wilsonFisherBeta (ε g : ℝ) : ℝ := -ε * g + 3 * g ^ 2

/-- The truncated quartic flow has a unique nonzero zero for positive ε, with slope ε. -/
theorem wilsonFisher_fixedPoint (ε : ℝ) (hε : 0 < ε) :
    (∀ g : ℝ, wilsonFisherBeta ε g = 0 ↔ g = 0 ∨ g = ε / 3) ∧
      0 < ε / 3 ∧ HasDerivAt (wilsonFisherBeta ε) ε (ε / 3) := by
  refine ⟨?_, by linarith, ?_⟩
  · intro g
    unfold wilsonFisherBeta
    rw [show -ε * g + 3 * g ^ 2 = g * (3 * g - ε) by ring, mul_eq_zero]
    constructor
    · rintro (hZero | hRoot)
      · exact Or.inl hZero
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by ring)
  · unfold wilsonFisherBeta
    convert (((hasDerivAt_id (ε / 3)).const_mul (-ε)).add
      (((hasDerivAt_id (ε / 3)).pow 2).const_mul 3)) using 1
    · funext g
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring

/-- Scaling relations at the non-Gaussian zero yield the one-loop exponent coefficients. -/
theorem wilsonFisher_exponentExpansion (ε g yt η ν γ α β δ : ℝ)
    (hε : 0 < ε) (hεmax : ε ≤ 1) (hg : g ≠ 0) (hBeta : wilsonFisherBeta ε g = 0)
    (hThermal : yt = 2 - g) (hEta : η = 0) (hNu : ν = 1 / yt)
    (hGamma : γ = (2 - η) * ν) (hAlpha : α = 2 - (4 - ε) * ν)
    (hMag : β = (2 - ε + η) * ν / 2) (hDelta : δ = (6 - ε - η) / (2 - ε + η)) :
    ν = 1 / 2 + ε / 12 + ε ^ 2 / (12 * (6 - ε)) ∧
      γ = 1 + ε / 6 + ε ^ 2 / (6 * (6 - ε)) ∧
      α = ε / 6 + ε ^ 2 / (6 * (6 - ε)) ∧
      β = 1 / 2 - ε / 6 - ε ^ 2 / (6 * (6 - ε)) ∧
      δ = 3 + ε + ε ^ 2 / (2 - ε) := by
  have hCoupling : g = ε / 3 :=
    ((wilsonFisher_fixedPoint ε hε).1 g |>.1 hBeta).resolve_left hg
  have hThermalDenom : 2 - ε / 3 ≠ 0 := by linarith
  have hDenomNu : 6 - ε ≠ 0 := by linarith
  have hDenomDelta : 2 - ε ≠ 0 := by linarith
  have hReciprocal : 1 / (2 - ε / 3) = 3 / (6 - ε) := by
    rw [div_eq_div_iff hThermalDenom hDenomNu]
    ring
  rw [hGamma, hAlpha, hMag, hDelta, hEta, hNu, hThermal, hCoupling]
  simp only [hReciprocal]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    field_simp [hDenomNu, hDenomDelta] <;> ring

end Coelestis.CriticalPhenomena
