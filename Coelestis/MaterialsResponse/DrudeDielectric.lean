import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Coelestis.MaterialsResponse.Drude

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

/-! ## MR-37 restore: `ε(ω)` derived from the Drude equation of motion

Added 2026-12-25 by Claude Opus 5.5 medium. The damped equation of motion
`m v' = −e E − m γ v` with harmonic field `E₀ e^{−iωt}` gives `σ(ω) = n e²/(m (γ − iω))`; inserted in
`ε = 1 + iσ/(ε₀ω)` (taken as the constitutive input, not derived from Maxwell's equations here)
with `ω_p² = n e²/(ε₀ m)` it is `drudeEpsilon ω_p γ ω`. The `γ = 1/τ` form is identified with
MR-03's `drudeSigma`, and the plasma frequency with MR-03.11. -/

private theorem gamma_sub_I_mul_ne_zero (γ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (γ : ℂ) - I * ω ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hω this

/-- **Damped harmonic response.** For the field `E(t) = E₀ e^{−iωt}` the ansatz
`v(t) = v₀ e^{−iωt}` solves the Drude equation of motion `m v' = −e E(t) − m γ v` at every time
iff `m (γ − iω) v₀ = −e E₀`. Any real `γ`, including the lossless case `γ = 0`. -/
theorem drude_damped_ac_ansatz_iff {e m γ : ℝ} (hm : m ≠ 0) (ω : ℝ) (E₀ v₀ : ℂ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      ((-(e * (E₀ * cexp (-(I * ω * t)))) - m * γ * (v₀ * cexp (-(I * ω * t)))) / m) t) ↔
    (m : ℂ) * ((γ : ℂ) - I * ω) * v₀ = -(e * E₀) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      (v₀ * (cexp (-(I * ω * t)) * (-(I * ω)))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -(I * ω * (s : ℂ))) (-(I * ω)) t := by
      have := ((hasDerivAt_id (t : ℂ)).const_mul (I * ω)).neg.comp_ofReal
      simpa using this
    exact h1.cexp.const_mul v₀
  constructor
  · intro h
    have h0 := (hder 0).unique (h 0)
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, one_mul] at h0
    field_simp at h0
    linear_combination h0
  · intro h t
    convert hder t using 1
    field_simp
    linear_combination -h

/-- **MR-37 from the equation of motion.** For `m, ε₀, ω ≠ 0` and `ω_p² = n e²/(ε₀ m)`, every
harmonic solution `v₀ e^{−iωt}` of `m v' = −e E₀ e^{−iωt} − m γ v` carries the current amplitude
`j₀ = −n e v₀ = σ(ω) E₀` with `σ(ω) = n e²/(m (γ − iω))`, and `ε = 1 + iσ(ω)/(ε₀ ω)` is the Drude
dielectric function `drudeEpsilon ω_p γ ω = 1 − ω_p²/(ω² + iγω)`. -/
theorem drude_epsilon_of_equation_of_motion {n e m γ ε₀ ωp ω : ℝ} (hm : m ≠ 0)
    (hε₀ : ε₀ ≠ 0) (hω : ω ≠ 0) (hPlasma : ωp ^ 2 = n * e ^ 2 / (ε₀ * m)) {E₀ v₀ : ℂ}
    (hMotion : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      ((-(e * (E₀ * cexp (-(I * ω * t)))) - m * γ * (v₀ * cexp (-(I * ω * t)))) / m) t) :
    -((n : ℂ) * e) * v₀ = (n : ℂ) * e ^ 2 / (m * ((γ : ℂ) - I * ω)) * E₀ ∧
      1 + I * ((n : ℂ) * e ^ 2 / (m * ((γ : ℂ) - I * ω))) / (ε₀ * ω) =
        drudeEpsilon ωp γ ω := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hε' : (ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₀
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hD := gamma_sub_I_mul_ne_zero γ hω
  have hv := (drude_damped_ac_ansatz_iff (γ := γ) hm ω E₀ v₀).mp hMotion
  have hP : (ωp : ℂ) ^ 2 = n * e ^ 2 / (ε₀ * m) := by exact_mod_cast hPlasma
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hm' hD)]
    linear_combination (-(n : ℂ) * e) * hv
  · have hsplit : (ω : ℂ) ^ 2 + I * γ * ω = I * ω * ((γ : ℂ) - I * ω) := by
      ring_nf; rw [I_sq]; ring
    unfold drudeEpsilon
    rw [hP, hsplit]
    generalize (γ : ℂ) - I * ω = D at hD ⊢
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-- **Link to MR-03.** With `γ = 1/τ`, `drudeEpsilon ω_p γ ω = 1 + iσ(ω)/(ε₀ω)` for the AC Drude
conductivity `drudeSigma` of MR-03.6. -/
theorem drudeEpsilon_eq_drudeSigma {n e m τ ε₀ ωp ω : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0)
    (hε₀ : ε₀ ≠ 0) (hω : ω ≠ 0) (hPlasma : ωp ^ 2 = n * e ^ 2 / (ε₀ * m)) :
    drudeEpsilon ωp τ⁻¹ ω = 1 + I * drudeSigma n e τ m ω / (ε₀ * ω) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  have hε' : (ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₀
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hD : (1 : ℂ) - I * ω * τ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hP : (ωp : ℂ) ^ 2 = n * e ^ 2 / (ε₀ * m) := by exact_mod_cast hPlasma
  have hsplit : (ω : ℂ) ^ 2 + I * ((τ⁻¹ : ℝ) : ℂ) * ω = I * ω * (1 - I * ω * τ) / τ := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  unfold drudeEpsilon drudeSigma drudeSigma0
  rw [hP, hsplit]
  push_cast
  generalize (1 : ℂ) - I * ω * τ = D at hD ⊢
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Plasma frequency from MR-03.11.** `ω Im σ(ω) → ε₀ ω_p²` as `ω → ∞`, for
`ω_p² = n e²/(ε₀ m)`. -/
theorem drude_omega_mul_im_tendsto_plasma {n e m τ ε₀ ωp : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0)
    (hε₀ : ε₀ ≠ 0) (hPlasma : ωp ^ 2 = n * e ^ 2 / (ε₀ * m)) :
    Tendsto (fun ω => ω * (drudeSigma n e τ m ω).im) atTop (𝓝 (ε₀ * ωp ^ 2)) := by
  have h : ε₀ * ωp ^ 2 = n * e ^ 2 / m := by rw [hPlasma]; field_simp
  rw [h]
  exact drude_omega_mul_im_tendsto hτ hm

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-37.8–MR-37.10 · The Drude dielectric function derived from the equation of motion

The harmonic solution of the Drude equation of motion `m v̇ = −eE − m v/τ` (MR-03.5) carries the
current `j₀ = σ(ω) E₀` (MR-03.6). Adding the vacuum displacement current `−iωε₀E₀` of the
Ampère–Maxwell law gives the total current `−iωε₀ ε(ω) E₀` with
`ε(ω) = 1 + iσ(ω)/(ε₀ω) = 1 − ω_p²/(ω² + iγω)`, where `γ = 1/τ` and `ω_p² ε₀ m = n e²`. So the
formula taken as the definition above is derived, for `ω ≠ 0`, from Drude's equation of motion;
and the plasma frequency is the coefficient of MR-03.11: `ω Im σ(ω) → ε₀ ω_p²`.
Version: scalar, single-carrier, `ε_∞ = 1`, as above. -/

private theorem one_sub_I_mul_ne_zero' (ω τ : ℝ) : (1 : ℂ) - I * ω * τ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- **ε from σ.** If `ω_p² ε₀ m = n e²`, `m, τ, ε₀, ω ≠ 0`, then the Drude conductivity gives
`1 + iσ(ω)/(ε₀ω) = 1 − ω_p²/(ω² + iω/τ)`. -/
theorem drudeEpsilon_eq_one_add_I_mul_sigma {n e τ m ε₀ ωp ω : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0)
    (hε₀ : ε₀ ≠ 0) (hω : ω ≠ 0) (hPlasma : ωp ^ 2 * (ε₀ * m) = n * e ^ 2) :
    1 + I * drudeSigma n e τ m ω / ((ε₀ : ℂ) * ω) = drudeEpsilon ωp τ⁻¹ ω := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ
  have hε' : (ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₀
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hD := one_sub_I_mul_ne_zero' ω τ
  have hW : (ω : ℂ) * τ + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hden : (ω : ℂ) ^ 2 + I * ((τ⁻¹ : ℝ) : ℂ) * ω = ω * (ω * τ + I) / τ := by
    push_cast; field_simp
  have hP : ((ωp : ℂ)) ^ 2 * ((ε₀ : ℂ) * m) = n * e ^ 2 := by exact_mod_cast hPlasma
  unfold drudeEpsilon drudeSigma drudeSigma0
  rw [hden]
  have hIsplit : (1 : ℂ) - I * ω * τ = -I * (ω * τ + I) := by
    ring_nf; rw [I_sq]; ring
  rw [hIsplit]
  push_cast
  field_simp
  ring_nf
  rw [← hP]
  ring

/-- **Total current from the equation of motion.** If `v(t) = v₀ e^{−iωt}` solves the Drude
equation `m v̇ = −e E₀ e^{−iωt} − m v/τ`, then the displacement plus conduction current amplitude
`−iωε₀E₀ − n e v₀` equals `−iωε₀ ε(ω) E₀` with the Drude `ε` at `ω_p² ε₀ m = n e²`, `γ = 1/τ`. -/
theorem drude_totalCurrent_of_motion {n e τ m ε₀ ωp ω : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0)
    (hε₀ : ε₀ ≠ 0) (hω : ω ≠ 0) (hPlasma : ωp ^ 2 * (ε₀ * m) = n * e ^ 2) (E₀ v₀ : ℂ)
    (hMotion : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v₀ * cexp (-(I * ω * s)))
      ((-(e * (E₀ * cexp (-(I * ω * t)))) - m * (v₀ * cexp (-(I * ω * t))) / τ) / m) t) :
    -(I * ω * ε₀) * E₀ + -((n : ℂ) * e) * v₀ =
      -(I * ω * ε₀) * (drudeEpsilon ωp τ⁻¹ ω * E₀) := by
  have hv := (drude_ac_ansatz_iff hm hτ ω E₀ v₀).1 hMotion
  have hj := drude_ac_current (n := n) (e := e) (τ := τ) hm ω E₀
  rw [hv, hj, ← drudeEpsilon_eq_one_add_I_mul_sigma hm hτ hε₀ hω hPlasma]
  have hε' : (ε₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₀
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Plasma frequency.** With `ω_p² ε₀ m = n e²`, the high-frequency coefficient of MR-03.11 is
`ε₀ ω_p²`: `ω Im σ(ω) → ε₀ ω_p²`. -/
theorem drude_omega_mul_im_tendsto_plasma_product {n e τ m ε₀ ωp : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0)
    (hPlasma : ωp ^ 2 * (ε₀ * m) = n * e ^ 2) :
    Tendsto (fun ω => ω * (drudeSigma n e τ m ω).im) atTop (𝓝 (ε₀ * ωp ^ 2)) := by
  have h := drude_omega_mul_im_tendsto (n := n) (e := e) hτ hm
  have hval : n * e ^ 2 / m = ε₀ * ωp ^ 2 := by
    rw [← hPlasma]; field_simp
  rwa [hval] at h

end Coelestis.MaterialsResponse
