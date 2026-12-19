import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Identities
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Coefficient

/-!
# The source-normalized Plancherel identity in inner-product form

`SourceNormalized/Coefficient.lean` proves the source-normalized Plancherel identity on the
**diagonal** only — `tsum_integral_norm_sq_srcCoeff`, `tsum_lintegral_enorm_sq_srcCoeff` and
`plancherel_sourceNormalized` are all statements about `‖·‖²`. This module supplies the polarized
form, together with the two lemmas a consumer needs in order to use it: subtractivity of `srcCoeff`,
which `Coefficient.lean` has for `_add` and `_smul` but not for a difference, and the
`ℝ≥0∞`-valued majorant bound obtained from it by the triangle inequality.

## The normalization constant is stated, never assumed

`CylinderL2 d n` carries **mass-one** Haar on the torus and Mathlib's frequency convention;
a source that runs the position variable over the box `[0,2π)^d` and uses the unnormalized
velocity-frequency transform differs from it by exactly `(2π)^n`:

`∑'_k ∫ conj(f̂(k,η))·ĝ(k,η) dη = (2π)^n·⟪f, g⟫`.

That is `plancherel_inner_sourceNormalized`, and it is the polarization of `boxNorm_sq`. Two
independent powers of `2π` are in play and they must be kept apart: the torus mass contributes
`(2π)^d` and the frequency dilation `(2π)^n`. They coincide only on the balanced diagonal `n = d`,
so **anything generalizing off the diagonal must not collapse them** — the exponent in the identity
above is `n`, the velocity dimension, and never `d`.

## Which slot is conjugated

Mathlib's `inner ℂ` is conjugate-linear in slot **one**, and the identity above is stated in that
convention: `conj (srcCoeff F)` pairs with `srcCoeff G` for `inner ℂ F G`. A source that conjugates
its second slot produces the complex conjugate of this statement, which agrees with it on moduli —
so a modulus-level check cannot detect the mismatch.

## The majorant bound is stated against arbitrary representing families

`twoPiPow_mul_enorm_inner_le_tsum_lintegral` takes two families `a`, `c` and asks only that they
agree a.e. with the two coefficient fields **on each mode separately**. That is what lets a caller
feed a *pointwise* coefficient such as `srcCoeffIntegral`, whose value at a shifted frequency
`η − t·ℓ` is not seen by the `Lp`-based `srcCoeff` at all (a single frequency is a null set),
without proving anything new about `Lp` representatives. Everything on the right lives in
`[0,∞]`, so no summability and no integrability hypothesis appears: the bound is unconditional
and it is the caller's job to know the right side is finite.

## Provenance

Commissioned by the Landau-damping repository, whose nonlinear-commutator packet needed the pairing
form of the isometry step; promoted here unchanged under its register entry
`PROM-P08-srcplancherel`. The `lem:P08-…` / `eq:P08-…` labels in the declaration docstrings
below are that packet's source labels
(`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`), kept verbatim because the promotion
changed no statement, no proof and no declaration docstring.

## Regime

Every `(d, n)`, every pair of `L²` cylinder functions, every pair of representing families. No
integrability, summability or regularity hypothesis anywhere.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace CylinderFourier

variable {d n : ℕ}

/-! ## The source-normalized Plancherel identity, in inner-product form -/

/-- **Subtractivity of the source coefficient** (a.e., as `Lp` forces): the `srcCoeff_add` of
`AnalysisBase` at a difference. Needed because `eq:P08-commfourier` is an identity for the
*difference of coefficients* `ĥ_{BLw} − ĥ_{LBw}`, and the pairing sees the coefficient of the
difference. -/
theorem srcCoeff_sub (F G : CylinderL2 d n) :
    srcCoeff d n (F - G) =ᵐ[coeffMeasure d n] srcCoeff d n F - srcCoeff d n G := by
  have h : (Fcyl d n (F - G) : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n]
      (Fcyl d n F : CoeffIndex d n → ℂ) - (Fcyl d n G : CoeffIndex d n → ℂ) := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  exact (srcCoeff_congr_ae h).trans (Filter.Eventually.of_forall fun p => rfl)

/-- Each `η`-slice of the source-normalized pairing is the dilated repo slice, in the Bochner
display. No integrability hypothesis: `Measure.integral_comp_smul` is unconditional. The
`ℂ`-valued twin of `AnalysisBase.integral_norm_sq_srcCoeff_slice`. -/
theorem integral_conj_srcCoeff_slice (F G : CylinderL2 d n) (k : Fin d → ℤ) :
    ∫ η : EuclideanSpace ℝ (Fin n),
        conj (srcCoeff d n F (k, η)) * srcCoeff d n G (k, η)
      = ((((2 * Real.pi) ^ n : ℝ)) : ℂ)
          * ∫ ξ : EuclideanSpace ℝ (Fin n),
              conj ((Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ))
                * (Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ) := by
  have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun ξ : EuclideanSpace ℝ (Fin n) =>
      conj ((Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ))
        * (Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ)) ((2 * Real.pi)⁻¹)
  rw [finrank_euclideanSpace_fin, ← inv_pow, inv_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ n)] at h
  simp only [srcCoeff_apply]
  rw [h]
  -- the scalar is a real acting on `ℂ`; `rw` cannot see through the `NormedSpace ℝ ℂ` action
  -- (`AGENTS.md`), so the defeq step is taken by `exact`.
  exact Complex.real_smul

/-- **`lem:P08-isometry` (`eq:P08-plancherel`) in inner-product form**, with the normalization
constant explicit:

`∑'_k ∫ conj(f̂(k,η))·ĝ(k,η) dη = (2π)^n·⟪f, g⟫`.

The `ℂ`-valued companion of `AnalysisBase.tsum_integral_norm_sq_srcCoeff`, which is this identity's
diagonal. At `n = d` the left side is the source's box pairing `⟪f,g⟫_{L²(Q_d×ℝ^d)}`, by
`boxNorm_sq`; that is why the estimate of `cor:P08-maincomm` may be stated with both sides
source-normalized.

Regime: every `(d, n)`, every pair of `L²` cylinder functions. No integrability hypothesis. -/
theorem plancherel_inner_sourceNormalized (F G : CylinderL2 d n) :
    (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
        conj (srcCoeff d n F (k, η)) * srcCoeff d n G (k, η))
      = ((((2 * Real.pi) ^ n : ℝ)) : ℂ) * (inner ℂ F G : ℂ) := by
  calc (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          conj (srcCoeff d n F (k, η)) * srcCoeff d n G (k, η))
      = ∑' k : Fin d → ℤ, ((((2 * Real.pi) ^ n : ℝ)) : ℂ)
          * ∫ ξ : EuclideanSpace ℝ (Fin n),
              conj ((Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ))
                * (Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ) :=
        tsum_congr fun k => integral_conj_srcCoeff_slice F G k
    _ = ((((2 * Real.pi) ^ n : ℝ)) : ℂ) * ∑' k : Fin d → ℤ,
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            conj ((Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ))
              * (Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ) := tsum_mul_left
    _ = ((((2 * Real.pi) ^ n : ℝ)) : ℂ) * (inner ℂ F G : ℂ) := by
        rw [← plancherel_inner d n F G]

/-! ## The majorant bound -/

/-- **The isometry step of `eq:P08-maincomm`'s proof.** Plancherel in the source normalization,
then the triangle inequality in the sum and in the integral:

`(2π)^n·|⟪f,g⟫| ≤ ∑'_k ∫⁻ |a(k,η)|·|c(k,η)| dη`

for any families `a`, `c` representing the two coefficient fields a.e. on each mode.

Everything on the right is in `[0,∞]` (gate G6-A), so no summability and no integrability hypothesis
appears: the bound is unconditional, and it is the caller's job to know the right side is finite.

Regime: every `(d, n)`, every `t`-independent pair of `L²` cylinder functions, every pair of
representing families. -/
theorem twoPiPow_mul_enorm_inner_le_tsum_lintegral (F G : CylinderL2 d n)
    (a c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (ha : ∀ k : Fin d → ℤ, (fun η => srcCoeff d n F (k, η)) =ᵐ[volume] a k)
    (hc : ∀ k : Fin d → ℤ, (fun η => srcCoeff d n G (k, η)) =ᵐ[volume] c k) :
    ENNReal.ofReal ((2 * Real.pi) ^ n) * ‖(inner ℂ F G : ℂ)‖ₑ
      ≤ ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a k η‖ₑ * ‖c k η‖ₑ := by
  have hconj : ∀ z : ℂ, ‖(starRingEnd ℂ) z‖ₑ = ‖z‖ₑ := fun z => by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, Complex.norm_conj]
  -- ▸ the triangle inequality, in the lattice sum and then in the velocity integral
  have hstep : ‖(inner ℂ F G : ℂ)‖ₑ
      ≤ ∑' k : Fin d → ℤ, ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
          ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ
            * ‖(Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ)‖ₑ := by
    rw [plancherel_inner d n F G]
    refine le_trans enorm_tsum_le_tsum_enorm (ENNReal.tsum_le_tsum fun k => ?_)
    refine le_trans (enorm_integral_le_lintegral_enorm _) (le_of_eq (lintegral_congr fun ξ => ?_))
    rw [enorm_mul, hconj]
  -- ▸ the frequency dilation, mode by mode: this is where `(2π)^n` is spent
  have hdil : ∀ k : Fin d → ℤ,
      ENNReal.ofReal ((2 * Real.pi) ^ n) * ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
            ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ
              * ‖(Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ)‖ₑ
        = ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a k η‖ₑ * ‖c k η‖ₑ := by
    intro k
    have hmeas : AEMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ
          * ‖(Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ)‖ₑ)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      ((aestronglyMeasurable_coeffSlice (Fcyl d n F) k).enorm).mul
        ((aestronglyMeasurable_coeffSlice (Fcyl d n G) k).enorm)
    rw [← lintegral_comp_inv_twoPi_smul hmeas]
    refine lintegral_congr_ae ?_
    filter_upwards [ha k, hc k] with η h1 h2
    rw [← h1, ← h2]
    simp only [srcCoeff_apply]
  calc ENNReal.ofReal ((2 * Real.pi) ^ n) * ‖(inner ℂ F G : ℂ)‖ₑ
      ≤ ENNReal.ofReal ((2 * Real.pi) ^ n) * ∑' k : Fin d → ℤ,
            ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
              ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ
                * ‖(Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ)‖ₑ :=
        mul_le_mul' le_rfl hstep
    _ = ∑' k : Fin d → ℤ, ENNReal.ofReal ((2 * Real.pi) ^ n)
            * ∫⁻ ξ : EuclideanSpace ℝ (Fin n),
                ‖(Fcyl d n F : CoeffIndex d n → ℂ) (k, ξ)‖ₑ
                  * ‖(Fcyl d n G : CoeffIndex d n → ℂ) (k, ξ)‖ₑ :=
        ENNReal.tsum_mul_left.symm
    _ = ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n), ‖a k η‖ₑ * ‖c k η‖ₑ :=
        tsum_congr hdil

end CylinderFourier
