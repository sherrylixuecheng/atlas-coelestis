import Coelestis.Elasticity.EshelbyKelvinDipoleTranslated

/-!
# EA-14 · Weak test pairing of a translated Kelvin dipole

Evaluating the translated distributional source identity makes all
derivatives fall on the Schwartz test and identifies the source with a
first derivative of that test at the chosen point. This is the
Kelvin-kernel pairing used in Eshelby's equal-modulus inclusion
(1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Physlib.Distribution
open scoped Space SchwartzMap

namespace Coelestis.Elasticity

private abbrev D₃ := Physlib.Distribution ℝ (Space 3) ℝ

private theorem eval_navier_laplacian (u : D₃) (η : 𝓢(Space 3, ℝ)) :
    (Δᵈ u) η = ∑ j : Fin 3, (Space.distDeriv j (Space.distDeriv j u)) η := by
  simp only [Space.distLaplacian, LinearMap.comp_apply, Space.distDiv_apply_eq_sum_distDeriv]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply, Space.distGrad_apply,
    PiLp.neg_apply, neg_neg]

private theorem eval_regular_second (f : Space 3 → ℝ) (hf : Space.IsDistBounded f)
    (j k : Fin 3) (η : 𝓢(Space 3, ℝ)) :
    Space.distDeriv j (Space.distDeriv k (Space.distOfFunction f hf)) η =
      ∫ x, Space.deriv k (Space.deriv j (η : Space 3 → ℝ)) x * f x := by
  simp only [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply,
    neg_neg, Space.distOfFunction_apply, smul_eq_mul]
  rfl

/-- In the weak Navier pairing, the source of a translated Kelvin dipole is a test derivative at its center. -/
theorem eshelby_kelvin_dipole_translated_weak_pairing (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (a : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) (η : 𝓢(Space 3, ℝ)) :
    μ * (∑ j : Fin 3, ∫ x,
      Space.deriv j (Space.deriv j (η : Space 3 → ℝ)) x *
        kelvinPartial (fun z => kelvinDisplacement μ ν F z i) k (x - Space.basis.repr.symm a).val) +
      (lam + μ) * (∑ j : Fin 3, ∫ x,
        Space.deriv j (Space.deriv i (η : Space 3 → ℝ)) x *
          kelvinPartial (fun z => kelvinDisplacement μ ν F z j) k (x - Space.basis.repr.symm a).val) =
      F i * Space.deriv k (η : Space 3 → ℝ) (Space.basis.repr.symm a) := by
  obtain ⟨hG, hN⟩ := eshelby_kelvin_dipole_translated_distributional_navier μ lam ν F hμ hν hLam a k
  have h := congrArg (fun t : D₃ => t η) (hN i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    eval_navier_laplacian, map_sum, sum_apply, eval_regular_second] at h
  rwa [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply, diracDelta_apply, neg_mul_neg] at h

end Coelestis.Elasticity
