import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
# MR-03 · Drude dielectric function, plasma edge and normal-incidence reflectivity

**Theory.** Combining the AC Drude conductivity (MR-03) with `ε = 1 + iσ/(ε₀ω)` gives the Drude
dielectric function of free carriers
`ε(ω) = 1 − ω_p² / (ω² + iγω)`,
with plasma frequency `ω_p` and damping rate `γ = 1/τ` (time dependence `e^{−iωt}`). This file
takes that formula as the definition and proves:
* for `γ = 0` the function is real, `ε(ω) = 1 − ω_p²/ω²`, and for `0 < ω`, `0 < ω_p` it is
  negative exactly below the plasma frequency, `ε(ω) < 0 ↔ ω < ω_p`;
* for every `γ`, `ε(ω) → 1` as `ω → ∞` (transparency far above the plasma edge);
* normal-incidence reflectivity `R = |(n − 1)/(n + 1)|²` with a complex refractive index `n`,
  `n² = ε` (a definition): if `ε` is real and negative then `R = 1` for either square root, so a
  lossless Drude metal reflects totally below `ω_p`; above `ω_p` the physical root (`Re n > 0`)
  gives `R < 1`.

**Setting.** Real `ω_p`, `γ`, `ω`; the refractive index enters only through a hypothesis
`n² = ε(ω)` (no branch of the complex square root is fixed in the definitions). Interface
between vacuum and a nonmagnetic (`μ = μ₀`) half-space at normal incidence.

**Version.** Single-component free-carrier Drude model, no background (interband) permittivity
`ε_∞`.

**Proof sketch.** At `γ = 0` the denominator is the real number `ω²`. For large `ω`,
`|ω² + iγω| ≥ ω²`, so the correction is bounded by `ω_p²/ω² → 0`. If `n² = ε < 0` then
`Re n · Im n = 0` and `(Re n)² − (Im n)² < 0` force `Re n = 0`, whence `|n − 1| = |n + 1|`; if
`ε > 0` and `Re n > 0` then `Im n = 0` and `(n − 1)² < (n + 1)²`.

**Not covered.** Derivation of `ε = 1 + iσ/(ε₀ω)` from Maxwell's equations, `ε_∞ ≠ 1`, oblique
incidence and polarization, the damped reflectivity near the plasma edge, anomalous skin effect,
interband transitions and the identification of `ω_p² = n e²/(ε₀ m)` (MR-03.11, PL-03).

Catalogue id: MR-03 (extension). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Complex Filter Topology

/-- Drude dielectric function `ε(ω) = 1 − ω_p² / (ω² + iγω)`. -/
noncomputable def drudeEpsilon (ωp γ ω : ℝ) : ℂ :=
  1 - (ωp : ℂ) ^ 2 / ((ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ))

/-- Normal-incidence reflectivity `|(n − 1)/(n + 1)|²` for complex refractive index `n`. -/
noncomputable def normalReflectivity (n : ℂ) : ℝ :=
  Complex.normSq ((n - 1) / (n + 1))

/-- **Lossless Drude function.** For `γ = 0`, `ε(ω) = 1 − ω_p²/ω²` is real. -/
theorem drudeEpsilon_lossless (ωp ω : ℝ) :
    drudeEpsilon ωp 0 ω = ((1 - ωp ^ 2 / ω ^ 2 : ℝ) : ℂ) := by
  unfold drudeEpsilon
  push_cast
  simp

/-- **Plasma edge.** For `γ = 0`, `0 < ω` and `0 < ω_p`, `ε(ω) < 0` iff `ω < ω_p`. -/
theorem drudeEpsilon_lossless_neg_iff {ωp ω : ℝ} (hω : 0 < ω) (hωp : 0 < ωp) :
    (drudeEpsilon ωp 0 ω).re < 0 ↔ ω < ωp := by
  rw [drudeEpsilon_lossless, Complex.ofReal_re]
  have hω2 : 0 < ω ^ 2 := by positivity
  rw [sub_neg, one_lt_div hω2]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **High-frequency transparency.** For every damping `γ`, `ε(ω) → 1` as `ω → ∞`. -/
theorem tendsto_drudeEpsilon_atTop (ωp γ : ℝ) :
    Tendsto (drudeEpsilon ωp γ) atTop (𝓝 1) := by
  have hbound : ∀ᶠ ω : ℝ in atTop,
      ‖(ωp : ℂ) ^ 2 / ((ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ))‖ ≤ ωp ^ 2 / ω ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    have hre : ((ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ)).re = ω ^ 2 := by
      simp [sq]
    have hω2 : 0 < ω ^ 2 := by positivity
    have hden : ω ^ 2 ≤ ‖(ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ)‖ := by
      calc ω ^ 2 = |((ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ)).re| := by
            rw [hre, abs_of_pos hω2]
        _ ≤ ‖(ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ)‖ := Complex.abs_re_le_norm _
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg ωp) hω2 hden
  have hlim : Tendsto (fun ω : ℝ => ωp ^ 2 / ω ^ 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (n := 2) two_ne_zero).inv_tendsto_atTop.const_mul (ωp ^ 2)
    simpa [div_eq_mul_inv] using this
  have hzero : Tendsto (fun ω : ℝ => (ωp : ℂ) ^ 2 / ((ω : ℂ) ^ 2 + I * (γ : ℂ) * (ω : ℂ)))
      atTop (𝓝 0) := squeeze_zero_norm' hbound hlim
  have := (tendsto_const_nhds (x := (1 : ℂ))).sub hzero
  rw [sub_zero] at this
  exact this

/-- **Total reflection for a negative real permittivity.** If `n² = ε` with `ε` real and negative,
then `R = 1`, for either square root. -/
theorem normalReflectivity_eq_one_of_sq_neg {n : ℂ} {ε : ℝ} (hNeg : ε < 0)
    (hIndex : n ^ 2 = (ε : ℂ)) : normalReflectivity n = 1 := by
  have hre := congrArg Complex.re hIndex
  have him := congrArg Complex.im hIndex
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hx : n.re = 0 := by
    rcases mul_eq_zero.mp (show n.re * n.im = 0 by linarith) with h | h
    · exact h
    · rw [h] at hre; nlinarith [sq_nonneg n.re]
  have hplus : n + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hx] at this
  unfold normalReflectivity
  rw [Complex.normSq_div, div_eq_one_iff_eq (Complex.normSq_eq_zero.not.mpr hplus)]
  simp [Complex.normSq_apply, hx]

/-- **Total reflection below the plasma frequency.** For `γ = 0` and `0 < ω < ω_p`, every
complex refractive index with `n² = ε(ω)` gives `R = 1`. -/
theorem drude_total_reflection {ωp ω : ℝ} {n : ℂ} (hω : 0 < ω) (hBelow : ω < ωp)
    (hIndex : n ^ 2 = drudeEpsilon ωp 0 ω) : normalReflectivity n = 1 := by
  have hneg := (drudeEpsilon_lossless_neg_iff hω (hω.trans hBelow)).mpr hBelow
  rw [drudeEpsilon_lossless] at hIndex hneg
  rw [Complex.ofReal_re] at hneg
  exact normalReflectivity_eq_one_of_sq_neg hneg hIndex

/-- **Reflectivity below one for a real index branch.** If `n²` is real and `Re n > 0`, then
`R < 1`. -/
theorem normalReflectivity_lt_one_of_sq_real {n : ℂ} {ε : ℝ} (hIndex : n ^ 2 = (ε : ℂ))
    (hBranch : 0 < n.re) : normalReflectivity n < 1 := by
  have him := congrArg Complex.im hIndex
  simp only [sq, Complex.mul_im, Complex.ofReal_im] at him
  have hy : n.im = 0 := by
    rcases mul_eq_zero.mp (show n.re * n.im = 0 by linarith) with h | h
    · linarith
    · exact h
  have hplus : n + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hpos : 0 < Complex.normSq (n + 1) := Complex.normSq_pos.mpr hplus
  unfold normalReflectivity
  rw [Complex.normSq_div, div_lt_one hpos]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
    Complex.add_im, Complex.one_re, Complex.one_im, hy]
  nlinarith

/-- **Partial reflection above the plasma frequency.** For `γ = 0` and `0 < ω_p < ω`, the
permittivity is positive, the index `n = √ε(ω)` satisfies `n² = ε(ω)` with `Re n > 0`, and
`0 < R < 1`. -/
theorem drude_partial_reflection_above_plasma {ωp ω : ℝ} (hωp : 0 < ωp) (hAbove : ωp < ω) :
    0 < (drudeEpsilon ωp 0 ω).re ∧
      ∃ n : ℂ, n ^ 2 = drudeEpsilon ωp 0 ω ∧ 0 < n.re ∧
        0 < normalReflectivity n ∧ normalReflectivity n < 1 := by
  have hω : 0 < ω := hωp.trans hAbove
  have hω2 : 0 < ω ^ 2 := by positivity
  have hratio : ωp ^ 2 / ω ^ 2 < 1 := by
    rw [div_lt_one hω2]; nlinarith
  have hratio0 : 0 < ωp ^ 2 / ω ^ 2 := by positivity
  set ε : ℝ := 1 - ωp ^ 2 / ω ^ 2 with hε
  have hεpos : 0 < ε := by linarith
  have hεlt : ε < 1 := by linarith
  refine ⟨by rw [drudeEpsilon_lossless, Complex.ofReal_re]; exact hεpos, ?_⟩
  have hsq : ((Real.sqrt ε : ℝ) : ℂ) ^ 2 = (ε : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hεpos.le]
  have hs0 : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hεpos
  have hs1 : Real.sqrt ε < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  refine ⟨(Real.sqrt ε : ℂ), by rw [hsq, drudeEpsilon_lossless], by simpa using hs0, ?_,
    normalReflectivity_lt_one_of_sq_real hsq (by simpa using hs0)⟩
  unfold normalReflectivity
  have hnum : ((Real.sqrt ε : ℂ) - 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hden : ((Real.sqrt ε : ℂ) + 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  exact Complex.normSq_pos.mpr (div_ne_zero hnum hden)

end Coelestis.MaterialsResponse
