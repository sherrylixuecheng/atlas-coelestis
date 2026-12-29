import DFT.Continuum.HEG.Lindhard
import Stoodfast.Materials.ThomasFermi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic
import Mathlib

/-!
# Lindhard function: Thomas–Fermi limit and the 2k_F logarithmic singularity

The static three-dimensional Lindhard function of the vendored `lean_dft` library is
`F(z) = 1/2 + (1 − z²)/(4z) · log |(1 + z)/(1 − z)|` with `z = q/(2k_F)`, completed by
`F(0) = 1` and `F(1) = 1/2` (`DFT.Continuum.HEG.LinearResponse.lindhard`, used read-only).

Setting and assumptions: real variable `z`; the Thomas–Fermi limit is the right limit
`z → 0⁺`; the Kohn point is `z = 1` (`q = 2k_F`). For the dielectric corollary: a
three-dimensional parabolic band with spin degeneracy 2 and one valley, background
permittivity `ε_r ε₀ > 0`, charge `e ≠ 0`, mass `m > 0`, `ħ > 0`, Fermi wavevector
`k_F > 0`, and the static RPA form relative to the background,
`ε(q) = 1 + (k_TF²/q²) F(q/(2k_F))` with `k_TF² = e² m k_F/(ε_r ε₀ π² ħ²)`. To compare
with MR-17's degenerate (Thomas–Fermi) screening length `specTF` (stoodfast
`ThomasFermi`, written at `μ = k T η`), the chemical potential is identified with the
Fermi energy by the explicit hypothesis `hFermi : k T η = ħ² k_F²/(2m)`.

Proved:
* `lindhard_tendsto_one_zero`: `F(z) → 1` as `z → 0⁺` (via the vendored bound
  `lindhard_multiplier_bound` on the inverse-multiplier defect).
* `specTF_sq_mul_thomasFermiWavevectorSq`: under `hFermi`, `λ_TF² · k_TF² = 1`, so the
  `k_TF` in the Lindhard prefactor is MR-17's inverse degenerate screening length.
* `lindhardDielectric_thomasFermi_limit`: `(ε(q) − 1) q² → k_TF²` as `q → 0⁺`, and
  `lindhardDielectric_screeningLength_limit`: `(ε(q) − 1) q² λ_TF² → 1`, i.e.
  `ε(q) ≈ 1 + k_TF²/q²` at long wavelength in the ratio sense.
* `lindhard_continuousAt_one`: `F` is continuous at `z = 1`.
* `lindhard_hasDerivAt`: for `z > 0`, `z ≠ 1`, `F` has derivative
  `lindhardDeriv z = 1/(2z) − (1 + z²)/(4z²) · (log(1 + z) − log(1 − z))`
  (Mathlib's `log` is `log |·|`, so this covers both `(0,1)` and `(1,∞)`).
* `deriv_lindhard_tendsto_atBot`: `F'(z) → −∞` as `z → 1`, `z ≠ 1` (from both sides),
  and `abs_deriv_lindhard_tendsto_atTop`: `|F'(z)| → ∞` there (the logarithmic
  singularity behind the Kohn anomaly).

Proof sketch: (i) `|1/F − (1 + z²/3 + 8z⁴/45)| ≤ 256 z⁶` squeezes `1/F → 1`. (ii) For
`z > 0` rewrite `F` with `log(1+z) − log(1−z)`; near `z = 1` the singular part is
`(1+z)/(4z) · ((1−z) log(1−z))`, continuous since `x log x` is. Differentiate the closed
form; `−log(1 − z) → +∞` while the coefficient `(1+z²)/(4z²) → 1/2`.

Not covered: the dynamic (frequency-dependent) Lindhard function, finite temperature,
the phonon dispersion itself (the Kohn anomaly is only the singular slope of `F`), and a
derivation of `ε(q)` from RPA in the first part (`ε(q)` is a definition there; the appended section
at the end of this file derives it from the response integral over the Fermi sea). The identification of `μ`
with `E_F` is a hypothesis, not MR-17's `η → ∞` limit.
Sources to be checked (the DF-24 bibliography already holds `lindhard1954properties`).
Catalogue id: MR-44 (extension of MR-17; related DF-24).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Set
open DFT.Continuum.HEG.LinearResponse (lindhard defect gradientMultiplier
  lindhard_multiplier_bound)

namespace Coelestis.MaterialsResponse

/-- Closed-form derivative of the Lindhard function away from `z = 0` and `z = 1`. -/
def lindhardDeriv (z : ℝ) : ℝ :=
  1 / (2 * z) - (1 + z ^ 2) / (4 * z ^ 2) * (Real.log (1 + z) - Real.log (1 - z))

/-- Thomas–Fermi wavevector squared of a degenerate parabolic band (spin 2, one valley):
`k_TF² = e² m k_F/(ε_r ε₀ π² ħ²)`. -/
def thomasFermiWavevectorSq (eps_r eps0 e m hbar kF : ℝ) : ℝ :=
  e ^ 2 * m * kF / (eps_r * eps0 * Real.pi ^ 2 * hbar ^ 2)

/-- Static Lindhard (RPA) dielectric function relative to the background:
`ε(q) = 1 + (k_TF²/q²) F(q/(2k_F))`. -/
def lindhardDielectric (eps_r eps0 e m hbar kF q : ℝ) : ℝ :=
  1 + thomasFermiWavevectorSq eps_r eps0 e m hbar kF / q ^ 2 * lindhard (q / (2 * kF))

/-- For `z > 0` the Lindhard function in the form `1/2 + (1 − z²)/(4z)(log(1+z) − log(1−z))`
(including `z = 1`, where both sides are `1/2`). -/
theorem lindhard_eq_log_sub {z : ℝ} (hz : 0 < z) :
    lindhard z = 1 / 2 + (1 - z ^ 2) / (4 * z) * (Real.log (1 + z) - Real.log (1 - z)) := by
  by_cases h1 : z = 1
  · subst h1
    norm_num [lindhard]
  · have hp : (1 + z) ≠ 0 := (by linarith : (0 : ℝ) < 1 + z).ne'
    have hm : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [lindhard, if_neg hz.ne', if_neg h1, Real.log_abs, Real.log_div hp hm]

/-- **Thomas–Fermi limit.** `F(z) → 1` as `z → 0⁺`. -/
theorem lindhard_tendsto_one_zero : Tendsto lindhard (𝓝[>] 0) (𝓝 1) := by
  have hg : Tendsto (fun z : ℝ => 256 * z ^ 6) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ => 256 * z ^ 6) := by fun_prop
    have h0 : Tendsto (fun z : ℝ => 256 * z ^ 6) (𝓝 0) (𝓝 (256 * 0 ^ 6)) := hc.tendsto 0
    rw [show (256 : ℝ) * 0 ^ 6 = 0 by norm_num] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hD : Tendsto defect (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : 0 < z := hz
    rw [Real.norm_eq_abs]
    exact (lindhard_multiplier_bound hz'.le).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hG : Tendsto gradientMultiplier (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous gradientMultiplier := by
      show Continuous (fun z : ℝ => 1 + z ^ 2 / 3 + 8 * z ^ 4 / 45)
      fun_prop
    have h0 : Tendsto gradientMultiplier (𝓝 0) (𝓝 (gradientMultiplier 0)) := hc.tendsto 0
    rw [show gradientMultiplier 0 = 1 by norm_num [gradientMultiplier]] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  have hInv : Tendsto (fun z => (lindhard z)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h := hD.add hG
    rw [zero_add] at h
    refine h.congr fun z => ?_
    simp only [defect, sub_add_cancel]
  have h := hInv.inv₀ one_ne_zero
  simpa using h

/-- Gluing to MR-17: with the chemical potential identified with the Fermi energy,
`k T η = ħ² k_F²/(2m)`, the degenerate screening length `specTF` satisfies
`λ_TF² · k_TF² = 1`. -/
theorem specTF_sq_mul_thomasFermiWavevectorSq {eps_r eps0 e m hbar k T η kF : ℝ}
    (hε : 0 < eps_r * eps0) (he : e ≠ 0) (hm : 0 < m) (hh : 0 < hbar) (hkF : 0 < kF)
    (hFermi : k * T * η = hbar ^ 2 * kF ^ 2 / (2 * m)) :
    Stoodfast.Materials.ThomasFermi.specTF eps_r eps0 e m hbar k T η ^ 2 *
      thomasFermiWavevectorSq eps_r eps0 e m hbar kF = 1 := by
  have hroot : Real.sqrt (2 * m * k * T * η) = hbar * kF := by
    have h2 : 2 * m * k * T * η = (hbar * kF) ^ 2 := by
      have h2m : 2 * m ≠ 0 := by positivity
      rw [show 2 * m * k * T * η = k * T * η * (2 * m) by ring, hFermi,
        div_mul_cancel₀ _ h2m, mul_pow]
    rw [h2, Real.sqrt_sq (mul_pos hh hkF).le]
  have harg : 0 ≤ eps_r * eps0 * Real.pi ^ 2 * hbar ^ 3 /
      (e ^ 2 * m * Real.sqrt (2 * m * k * T * η)) := by
    rw [hroot]
    apply div_nonneg
    · exact (mul_pos (mul_pos hε (pow_pos Real.pi_pos 2)) (pow_pos hh 3)).le
    · positivity
  have hden : e ^ 2 * m * (hbar * kF) * (eps_r * eps0 * Real.pi ^ 2 * hbar ^ 2) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he) hm.ne') (mul_pos hh hkF).ne'
    · exact mul_ne_zero (mul_ne_zero hε.ne' (pow_ne_zero 2 Real.pi_ne_zero))
        (pow_ne_zero 2 hh.ne')
  unfold Stoodfast.Materials.ThomasFermi.specTF thomasFermiWavevectorSq
  rw [Real.sq_sqrt harg, hroot, div_mul_div_comm, div_eq_one_iff_eq hden]
  ring

/-- Long-wavelength limit of the Lindhard dielectric function:
`(ε(q) − 1) q² → k_TF²` as `q → 0⁺`. -/
theorem lindhardDielectric_thomasFermi_limit {eps_r eps0 e m hbar kF : ℝ} (hkF : 0 < kF) :
    Tendsto (fun q => (lindhardDielectric eps_r eps0 e m hbar kF q - 1) * q ^ 2) (𝓝[>] 0)
      (𝓝 (thomasFermiWavevectorSq eps_r eps0 e m hbar kF)) := by
  have hmap : Tendsto (fun q : ℝ => q / (2 * kF)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun q : ℝ => q / (2 * kF)) := by fun_prop
      have h0 : Tendsto (fun q : ℝ => q / (2 * kF)) (𝓝 0) (𝓝 (0 / (2 * kF))) := hc.tendsto 0
      rw [zero_div] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp hq) (by positivity))
  have hF := (lindhard_tendsto_one_zero.comp hmap).const_mul
    (thomasFermiWavevectorSq eps_r eps0 e m hbar kF)
  rw [mul_one] at hF
  refine hF.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 (Set.mem_Ioi.mp hq).ne'
  simp only [Function.comp_apply, lindhardDielectric]
  set K := thomasFermiWavevectorSq eps_r eps0 e m hbar kF
  set L := lindhard (q / (2 * kF))
  rw [show (1 + K / q ^ 2 * L - 1) * q ^ 2 = K * L * (q ^ 2 / q ^ 2) by ring,
    div_self hq2, mul_one]

/-- In MR-17's notation: `(ε(q) − 1) q² λ_TF² → 1` as `q → 0⁺`, i.e.
`ε(q) − 1 ~ 1/(q² λ_TF²) = k_TF²/q²`. -/
theorem lindhardDielectric_screeningLength_limit {eps_r eps0 e m hbar k T η kF : ℝ}
    (hε : 0 < eps_r * eps0) (he : e ≠ 0) (hm : 0 < m) (hh : 0 < hbar) (hkF : 0 < kF)
    (hFermi : k * T * η = hbar ^ 2 * kF ^ 2 / (2 * m)) :
    Tendsto (fun q => (lindhardDielectric eps_r eps0 e m hbar kF q - 1) * q ^ 2 *
        Stoodfast.Materials.ThomasFermi.specTF eps_r eps0 e m hbar k T η ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  have h := (lindhardDielectric_thomasFermi_limit (eps_r := eps_r) (eps0 := eps0) (e := e)
    (m := m) (hbar := hbar) hkF).mul_const
      (Stoodfast.Materials.ThomasFermi.specTF eps_r eps0 e m hbar k T η ^ 2)
  have hval : thomasFermiWavevectorSq eps_r eps0 e m hbar kF *
      Stoodfast.Materials.ThomasFermi.specTF eps_r eps0 e m hbar k T η ^ 2 = 1 := by
    rw [mul_comm]
    exact specTF_sq_mul_thomasFermiWavevectorSq hε he hm hh hkF hFermi
  rw [hval] at h
  exact h

/-- **Continuity at the Kohn point.** The Lindhard function is continuous at `z = 1`. -/
theorem lindhard_continuousAt_one : ContinuousAt lindhard 1 := by
  have hA : ContinuousAt (fun z : ℝ => 1 / 2 + (1 - z ^ 2) / (4 * z) * Real.log (1 + z)) 1 := by
    fun_prop (disch := norm_num)
  have hC : ContinuousAt (fun z : ℝ => (1 + z) / (4 * z)) 1 := by
    fun_prop (disch := norm_num)
  have hsub : Continuous (fun z : ℝ => 1 - z) := by fun_prop
  have hM : ContinuousAt (fun z : ℝ => (1 - z) * Real.log (1 - z)) 1 :=
    (Real.continuous_mul_log.comp hsub).continuousAt
  have hB : ContinuousAt (fun z : ℝ => 1 / 2 + (1 - z ^ 2) / (4 * z) * Real.log (1 + z)
      - (1 + z) / (4 * z) * ((1 - z) * Real.log (1 - z))) 1 := hA.fun_sub (hC.fun_mul hM)
  refine hB.congr ?_
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with z hz
  rw [lindhard_eq_log_sub hz]
  ring

/-- **Derivative away from the Kohn point.** For `z > 0`, `z ≠ 1`, the Lindhard function
has derivative `lindhardDeriv z`. -/
theorem lindhard_hasDerivAt {z : ℝ} (hz : 0 < z) (h1 : z ≠ 1) :
    HasDerivAt lindhard (lindhardDeriv z) z := by
  have hz0 : z ≠ 0 := hz.ne'
  have hp : (1 + z) ≠ 0 := (by linarith : (0 : ℝ) < 1 + z).ne'
  have hm : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h4 : (4 * z) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub 1
  have hden : HasDerivAt (fun y : ℝ => 4 * y) 4 z := by
    simpa using (hasDerivAt_id z).const_mul 4
  have hA : HasDerivAt (fun y : ℝ => (1 - y ^ 2) / (4 * y))
      ((-(2 * z) * (4 * z) - (1 - z ^ 2) * 4) / (4 * z) ^ 2) z :=
    hnum.fun_div hden h4
  have hplus : HasDerivAt (fun y : ℝ => 1 + y) 1 z := by
    simpa using (hasDerivAt_id z).const_add 1
  have hminus : HasDerivAt (fun y : ℝ => 1 - y) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have hL : HasDerivAt (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y))
      (1 / (1 + z) - (-1) / (1 - z)) z :=
    (hplus.log hp).fun_sub (hminus.log hm)
  have hF : HasDerivAt
      (fun y : ℝ => 1 / 2 + (1 - y ^ 2) / (4 * y) * (Real.log (1 + y) - Real.log (1 - y)))
      ((-(2 * z) * (4 * z) - (1 - z ^ 2) * 4) / (4 * z) ^ 2 *
          (Real.log (1 + z) - Real.log (1 - z)) +
        (1 - z ^ 2) / (4 * z) * (1 / (1 + z) - (-1) / (1 - z))) z :=
    (hA.fun_mul hL).const_add (1 / 2)
  have hev : lindhard =ᶠ[𝓝 z]
      fun y : ℝ => 1 / 2 + (1 - y ^ 2) / (4 * y) * (Real.log (1 + y) - Real.log (1 - y)) := by
    filter_upwards [lt_mem_nhds hz] with y hy
    exact lindhard_eq_log_sub hy
  refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold lindhardDeriv
  field_simp
  ring

/-- The closed-form derivative tends to `−∞` at the Kohn point, from both sides. -/
theorem lindhardDeriv_tendsto_atBot : Tendsto lindhardDeriv (𝓝[≠] 1) atBot := by
  have hlog : Tendsto (fun z : ℝ => Real.log (1 - z)) (𝓝[≠] 1) atBot := by
    have hmap : Tendsto (fun z : ℝ => 1 - z) (𝓝[≠] 1) (𝓝[≠] 0) := by
      have h := ((hasDerivAt_id (1 : ℝ)).const_sub 1).tendsto_nhdsNE (by norm_num)
      simpa using h
    exact Real.tendsto_log_nhdsNE_zero.comp hmap
  have hL1 : Tendsto (fun z : ℝ => Real.log (1 + z)) (𝓝[≠] 1) (𝓝 (Real.log (1 + 1))) := by
    have h : ContinuousAt (fun z : ℝ => Real.log (1 + z)) 1 := by fun_prop (disch := norm_num)
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto
  have hL : Tendsto (fun z : ℝ => Real.log (1 + z) - Real.log (1 - z)) (𝓝[≠] 1) atTop := by
    refine (hL1.add_atTop (tendsto_neg_atBot_atTop.comp hlog)).congr fun z => ?_
    simp only [Function.comp_apply, sub_eq_add_neg]
  have hc : Tendsto (fun z : ℝ => (1 + z ^ 2) / (4 * z ^ 2)) (𝓝[≠] 1)
      (𝓝 ((1 + 1 ^ 2) / (4 * 1 ^ 2))) := by
    have h : ContinuousAt (fun z : ℝ => (1 + z ^ 2) / (4 * z ^ 2)) 1 := by
      fun_prop (disch := norm_num)
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto
  have hcpos : (0 : ℝ) < (1 + 1 ^ 2) / (4 * 1 ^ 2) := by norm_num
  have hq : Tendsto (fun z : ℝ => 1 / (2 * z)) (𝓝[≠] 1) (𝓝 (1 / (2 * 1))) := by
    have h : ContinuousAt (fun z : ℝ => 1 / (2 * z)) 1 := by fun_prop (disch := norm_num)
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto
  refine (hq.add_atBot (tendsto_neg_atTop_atBot.comp (hc.pos_mul_atTop hcpos hL))).congr
    fun z => ?_
  simp only [Function.comp_apply, lindhardDeriv, sub_eq_add_neg]

/-- Near the Kohn point (but off it) the derivative of `lindhard` is `lindhardDeriv`. -/
theorem deriv_lindhard_eventuallyEq : deriv lindhard =ᶠ[𝓝[≠] 1] lindhardDeriv := by
  have hpos : ∀ᶠ z in 𝓝[≠] (1 : ℝ), 0 < z :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num))
  filter_upwards [hpos, self_mem_nhdsWithin] with z hz hne
  exact (lindhard_hasDerivAt hz (by simpa using hne)).deriv

/-- **Kohn singularity.** `F'(z) → −∞` as `z → 1`, `z ≠ 1`. -/
theorem deriv_lindhard_tendsto_atBot : Tendsto (deriv lindhard) (𝓝[≠] 1) atBot :=
  Filter.Tendsto.congr' deriv_lindhard_eventuallyEq.symm lindhardDeriv_tendsto_atBot

/-- **Kohn singularity.** `|F'(z)| → ∞` as `z → 1`, `z ≠ 1` (from each side). -/
theorem abs_deriv_lindhard_tendsto_atTop :
    Tendsto (fun z => |deriv lindhard z|) (𝓝[≠] 1) atTop :=
  tendsto_abs_atBot_atTop.comp deriv_lindhard_tendsto_atBot

end Coelestis.MaterialsResponse

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Lindhard's static dielectric function derived from the response integral (MR-44 restore)

Setting: the free electron gas at zero temperature, spin degeneracy 2, band energy
`ε_k = ħ²|k|²/(2m)` and Fermi sea `|k| < k_F` on `ℝ³ = ℝ × ℝ × ℝ` with Lebesgue measure. For a
wavevector of size `q > 0` along the `x` axis the static independent-electron response is
`χ₀(q) = 2/(2π)³ ∫ (n_k − n_{k+q})/(ε_k − ε_{k+q}) d³k` (`staticLindhardResponse`), a genuine
Lebesgue integral: the integrand has one sign and needs no principal value. The static RPA
dielectric function is `ε(q) = 1 − e² χ₀(q)/(ε_r ε₀ q²)` (`rpaStaticDielectric`).

Proved: `χ₀(q) = −(m k_F/(π² ħ²)) F(q/(2k_F))` (`staticLindhardResponse_eq`), hence
`ε(q) = 1 + (k_TF²/q²) F(q/(2k_F))`, the `lindhardDielectric` of this file
(`rpaStaticDielectric_eq_lindhardDielectric`), for every `q > 0`, including `q = 2k_F`.

Proof sketch: write `k = (t, p)` with `p` transverse. For fixed `t` both occupations are discs
in `p` (radii² `k_F² − t²` and `k_F² − (t + q)²`), nested, with area `π max(·, 0)` (Mathlib's
complex-plane ball volume), and the energy denominator depends only on `t`. Fubini reduces
`χ₀` to `∫ [max(k_F² − t², 0) − max(k_F² − (t + q)², 0)]/(2t + q) dt`, a bounded integrand
supported in `[−k_F − q, k_F]`. On each of three subintervals (split differently for
`q < 2k_F`, `q = 2k_F`, `q > 2k_F`) the integrand is `q` or a rational function with an explicit
logarithmic antiderivative; the fundamental theorem of calculus gives
`2 k_F q F(q/(2k_F))`.

Version: the wavevector lies along the `x` axis (isotropy of the free gas is not formalized).
Not covered: the dynamic (frequency-dependent) Lindhard function and finite temperature.
-/

namespace Coelestis.MaterialsResponse

open MeasureTheory

/-- Free-electron band energy `ħ²|k|²/(2m)` at the wavevector `k = (k_x, k_y, k_z)`. -/
def freeElectronEnergy (hbar m : ℝ) (k : ℝ × ℝ × ℝ) : ℝ :=
  hbar ^ 2 * (k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2) / (2 * m)

/-- Zero-temperature occupation of the Fermi sea: `1` for `|k| < k_F`, else `0`. -/
def fermiSeaOccupation (kF : ℝ) (k : ℝ × ℝ × ℝ) : ℝ :=
  if k.1 ^ 2 + k.2.1 ^ 2 + k.2.2 ^ 2 < kF ^ 2 then 1 else 0

/-- Static Lindhard (independent-electron) density response of the free electron gas at zero
temperature, with spin degeneracy 2, for a wavevector of size `q` along the `x` axis:
`χ₀(q) = 2/(2π)³ ∫ (n_k − n_{k+q})/(ε_k − ε_{k+q}) d³k`. The integrand is a Lebesgue integrand
(no principal value): it vanishes where `ε_k = ε_{k+q}`, because the occupations then agree. -/
def staticLindhardResponse (hbar m kF q : ℝ) : ℝ :=
  2 / (2 * Real.pi) ^ 3 * ∫ k : ℝ × ℝ × ℝ,
    (fermiSeaOccupation kF k - fermiSeaOccupation kF (k + (q, 0, 0))) /
      (freeElectronEnergy hbar m k - freeElectronEnergy hbar m (k + (q, 0, 0)))

/-- Static RPA dielectric function `ε(q) = 1 − e² χ₀(q)/(ε_r ε₀ q²)` (Coulomb potential
`e²/(ε_r ε₀ q²)`). -/
def rpaStaticDielectric (eps_r eps0 e m hbar kF q : ℝ) : ℝ :=
  1 - e ^ 2 / (eps_r * eps0 * q ^ 2) * staticLindhardResponse hbar m kF q

/-- Transverse-integrated Lindhard integrand along the field axis (divided by `π`). -/
private def lindhardSlice (kF q t : ℝ) : ℝ :=
  (max (kF ^ 2 - t ^ 2) 0 - max (kF ^ 2 - (t + q) ^ 2) 0) / (2 * t + q)

private def sliceAF (kF q t : ℝ) : ℝ :=
  (kF ^ 2 - q ^ 2 / 4) / 2 * Real.log (2 * t + q) - t ^ 2 / 4 + q * t / 4

private def sliceBF (kF q t : ℝ) : ℝ :=
  -((kF ^ 2 - q ^ 2 / 4) / 2 * Real.log (2 * t + q)) + (t + q) ^ 2 / 4 + q * (t + q) / 4

private lemma hasDerivAt_log_lin {q t : ℝ} (hne : 2 * t + q ≠ 0) :
    HasDerivAt (fun t => Real.log (2 * t + q)) (2 / (2 * t + q)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t + q) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).add_const q
  exact h1.log hne

private lemma hasDerivAt_sliceAF (kF q : ℝ) {t : ℝ} (hne : 2 * t + q ≠ 0) :
    HasDerivAt (sliceAF kF q) ((kF ^ 2 - t ^ 2) / (2 * t + q)) t := by
  have h := (((hasDerivAt_log_lin hne).const_mul ((kF ^ 2 - q ^ 2 / 4) / 2)).sub
    ((hasDerivAt_pow 2 t).div_const 4)).add ((hasDerivAt_id t).const_mul (q / 4))
  convert h using 1
  · funext x; simp only [sliceAF, Pi.add_apply, Pi.sub_apply, id]; ring
  · have hw : (2 * t + q) * (2 * t + q)⁻¹ = 1 := mul_inv_cancel₀ hne
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    linear_combination (-(2 * t - q) / 4) * hw

private lemma hasDerivAt_sliceBF (kF q : ℝ) {t : ℝ} (hne : 2 * t + q ≠ 0) :
    HasDerivAt (sliceBF kF q) (-(kF ^ 2 - (t + q) ^ 2) / (2 * t + q)) t := by
  have h := ((((hasDerivAt_log_lin hne).const_mul ((kF ^ 2 - q ^ 2 / 4) / 2)).neg).add
    (((hasDerivAt_id t).add_const q).pow 2 |>.div_const 4)).add
    (((hasDerivAt_id t).add_const q).const_mul (q / 4))
  convert h using 1
  · funext x; simp only [sliceBF, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id]; ring
  · have hw : (2 * t + q) * (2 * t + q)⁻¹ = 1 := mul_inv_cancel₀ hne
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, id]
    linear_combination ((2 * t + 3 * q) / 4) * hw

private lemma integral_sliceP {kF q a b : ℝ} (hne : ∀ x ∈ uIcc a b, 2 * x + q ≠ 0) :
    ∫ x in a..b, (kF ^ 2 - x ^ 2) / (2 * x + q) = sliceAF kF q b - sliceAF kF q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_sliceAF kF q (hne x hx))
    (ContinuousOn.intervalIntegrable (ContinuousOn.div
      (continuous_const.sub (continuous_pow 2)).continuousOn
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn hne))

private lemma integral_sliceQ {kF q a b : ℝ} (hne : ∀ x ∈ uIcc a b, 2 * x + q ≠ 0) :
    ∫ x in a..b, -(kF ^ 2 - (x + q) ^ 2) / (2 * x + q) = sliceBF kF q b - sliceBF kF q a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_sliceBF kF q (hne x hx))
    (ContinuousOn.intervalIntegrable (ContinuousOn.div
      (continuous_const.sub ((continuous_id.add continuous_const).pow 2)).neg.continuousOn
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn hne))

private lemma piece_congr {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (c : ℝ)
    (h : ∀ x ∈ Ioo a b, x ≠ c → f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume b, Measure.ae_ne volume c] with x hxb hxc hx
  rw [uIoc_of_le hab] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩ hxc

private lemma lindhardSlice_measurable (kF q : ℝ) : Measurable (lindhardSlice kF q) := by
  unfold lindhardSlice
  exact Measurable.div
    ((((continuous_const.sub (continuous_pow 2)).max continuous_const).sub
      ((continuous_const.sub ((continuous_id.add continuous_const).pow 2)).max
        continuous_const)).measurable)
    ((continuous_const.mul continuous_id).add continuous_const).measurable

private lemma abs_lindhardSlice_le {kF q : ℝ} (hq : 0 < q) (t : ℝ) :
    |lindhardSlice kF q t| ≤ q := by
  unfold lindhardSlice
  rcases eq_or_ne (2 * t + q) 0 with h0 | h0
  · rw [h0, div_zero, abs_zero]; exact hq.le
  rw [abs_div, div_le_iff₀ (abs_pos.mpr h0)]
  calc |max (kF ^ 2 - t ^ 2) 0 - max (kF ^ 2 - (t + q) ^ 2) 0|
      ≤ |(kF ^ 2 - t ^ 2) - (kF ^ 2 - (t + q) ^ 2)| := abs_max_sub_max_le_abs _ _ _
    _ = q * |2 * t + q| := by
        rw [show (kF ^ 2 - t ^ 2) - (kF ^ 2 - (t + q) ^ 2) = q * (2 * t + q) by ring, abs_mul,
          abs_of_pos hq]

private lemma lindhardSlice_eq_zero {kF q t : ℝ} (hkF : 0 < kF) (hq : 0 < q)
    (ht : t ∉ Icc (-kF - q) kF) : lindhardSlice kF q t = 0 := by
  unfold lindhardSlice
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]; simp
  · rw [max_eq_right (by nlinarith), max_eq_right (by nlinarith)]; simp

private lemma lindhardSlice_integrable {kF q : ℝ} (hkF : 0 < kF) (hq : 0 < q) :
    Integrable (lindhardSlice kF q) := by
  refine (integrableOn_iff_integrable_of_support_subset (s := Icc (-kF - q) kF) ?_).1 ?_
  · intro t ht
    by_contra hnot
    exact ht (lindhardSlice_eq_zero hkF hq hnot)
  · refine ((continuous_const : Continuous fun _ : ℝ => q).integrableOn_Icc).mono'
      (lindhardSlice_measurable kF q).aestronglyMeasurable ?_
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]; exact abs_lindhardSlice_le hq t

private lemma lindhardSlice_integral_eq_interval {kF q : ℝ} (hkF : 0 < kF) (hq : 0 < q) :
    ∫ t, lindhardSlice kF q t = ∫ t in (-kF - q)..kF, lindhardSlice kF q t := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => lindhardSlice_eq_zero hkF hq ht)]

private lemma log_one_add_sub_log_one_sub {kF q : ℝ} (hkF : 0 < kF) (hq : 0 < q)
    (hne : 2 * kF - q ≠ 0) :
    Real.log (1 + q / (2 * kF)) - Real.log (1 - q / (2 * kF)) =
      Real.log (2 * kF + q) - Real.log (2 * kF - q) := by
  have h2 : (2 * kF) ≠ 0 := by positivity
  rw [show 1 + q / (2 * kF) = (2 * kF + q) / (2 * kF) by field_simp,
    show 1 - q / (2 * kF) = (2 * kF - q) / (2 * kF) by field_simp,
    Real.log_div (by positivity) h2, Real.log_div hne h2]
  ring

/-- **The axial Lindhard integral.** -/
private lemma lindhardSlice_integral {kF q : ℝ} (hkF : 0 < kF) (hq : 0 < q) :
    ∫ t, lindhardSlice kF q t = 2 * kF * q * lindhard (q / (2 * kF)) := by
  have hint := lindhardSlice_integrable hkF hq
  have hII : ∀ a b, IntervalIntegrable (lindhardSlice kF q) volume a b :=
    fun a b => hint.intervalIntegrable
  rw [lindhardSlice_integral_eq_interval hkF hq, lindhard_eq_log_sub (by positivity)]
  rcases lt_trichotomy q (2 * kF) with hlt | heq | hgt
  · -- `q < 2 k_F`: the pieces `[-k_F - q, -k_F]`, `[-k_F, k_F - q]`, `[k_F - q, k_F]`.
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII (-kF - q) (-kF)) (hII (-kF) kF),
      ← intervalIntegral.integral_add_adjacent_intervals (hII (-kF) (kF - q)) (hII (kF - q) kF),
      ← add_assoc]
    have e1 : ∫ t in (-kF - q)..(-kF), lindhardSlice kF q t =
        ∫ t in (-kF - q)..(-kF), -(kF ^ 2 - (t + q) ^ 2) / (2 * t + q) := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      rw [max_eq_right (by nlinarith [hx.1, hx.2]),
        max_eq_left (by nlinarith [hx.1, hx.2])]
      ring
    have e2 : ∫ t in (-kF)..(kF - q), lindhardSlice kF q t = ∫ _ in (-kF)..(kF - q), q := by
      refine piece_congr (by linarith) (-q / 2) fun x hx hxc => ?_
      unfold lindhardSlice
      have hne : 2 * x + q ≠ 0 := fun h => hxc (by linarith)
      rw [max_eq_left (by nlinarith [hx.1, hx.2]), max_eq_left (by nlinarith [hx.1, hx.2]),
        div_eq_iff hne]
      ring
    have e3 : ∫ t in (kF - q)..kF, lindhardSlice kF q t =
        ∫ t in (kF - q)..kF, (kF ^ 2 - t ^ 2) / (2 * t + q) := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      rw [max_eq_left (by nlinarith [hx.1, hx.2]), max_eq_right (by nlinarith [hx.1, hx.2])]
      ring
    rw [e1, e2, e3, intervalIntegral.integral_const,
      integral_sliceQ (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; nlinarith [hx.1, hx.2]),
      integral_sliceP (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; nlinarith [hx.1, hx.2]),
      log_one_add_sub_log_one_sub hkF hq (by linarith)]
    have l1 : Real.log (2 * -kF + q) = Real.log (2 * kF - q) := by
      rw [show 2 * -kF + q = -(2 * kF - q) by ring, Real.log_neg_eq_log]
    have l2 : Real.log (2 * (-kF - q) + q) = Real.log (2 * kF + q) := by
      rw [show 2 * (-kF - q) + q = -(2 * kF + q) by ring, Real.log_neg_eq_log]
    have l3 : Real.log (2 * (kF - q) + q) = Real.log (2 * kF - q) := by ring_nf
    simp only [sliceAF, sliceBF, smul_eq_mul]
    rw [l1, l2, l3]
    field_simp
    ring
  · -- `q = 2 k_F`.
    subst heq
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII (-kF - 2 * kF) (-kF))
      (hII (-kF) kF)]
    have e1 : ∫ t in (-kF - 2 * kF)..(-kF), lindhardSlice kF (2 * kF) t =
        ∫ t in (-kF - 2 * kF)..(-kF), (t + 3 * kF) / 2 := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      have hne : 2 * x + 2 * kF ≠ 0 := by nlinarith [hx.2]
      rw [max_eq_right (by nlinarith [hx.1, hx.2]),
        max_eq_left (by nlinarith [hx.1, hx.2]), div_eq_iff hne]
      ring
    have e2 : ∫ t in (-kF)..kF, lindhardSlice kF (2 * kF) t = ∫ t in (-kF)..kF, (kF - t) / 2 := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      have hne : 2 * x + 2 * kF ≠ 0 := by nlinarith [hx.1]
      rw [max_eq_left (by nlinarith [hx.1, hx.2]), max_eq_right (by nlinarith [hx.1, hx.2]),
        div_eq_iff hne]
      ring
    rw [e1, e2]
    have i1 : ∫ t in (-kF - 2 * kF)..(-kF), (t + 3 * kF) / 2 = kF ^ 2 := by
      have hc : Continuous fun t : ℝ => (t + 3 * kF) / 2 :=
        (continuous_id.add continuous_const).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (t + 3 * kF) ^ 2 / 4)
        (f' := fun t => (t + 3 * kF) / 2)
        (fun x _ => by
          have := (((hasDerivAt_id x).add_const (3 * kF)).pow 2).div_const 4
          refine this.congr_deriv ?_
          simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_one, id]
          ring)
        (hc.intervalIntegrable _ _)]
      ring
    have i2 : ∫ t in (-kF)..kF, (kF - t) / 2 = kF ^ 2 := by
      have hc : Continuous fun t : ℝ => (kF - t) / 2 :=
        (continuous_const.sub continuous_id).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(kF - t) ^ 2 / 4)
        (f' := fun t => (kF - t) / 2)
        (fun x _ => by
          have := ((((hasDerivAt_id x).const_sub kF).pow 2).div_const 4).neg
          convert this using 1
          · funext y; simp only [Pi.neg_apply, Pi.pow_apply, id]; ring
          · simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, id]
            ring)
        (hc.intervalIntegrable _ _)]
      ring
    rw [i1, i2, show 2 * kF / (2 * kF) = (1 : ℝ) by field_simp]
    norm_num
    ring
  · -- `q > 2 k_F`: the pieces `[-k_F - q, k_F - q]`, `[k_F - q, -k_F]`, `[-k_F, k_F]`.
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII (-kF - q) (kF - q)) (hII (kF - q) kF),
      ← intervalIntegral.integral_add_adjacent_intervals (hII (kF - q) (-kF)) (hII (-kF) kF),
      ← add_assoc]
    have e1 : ∫ t in (-kF - q)..(kF - q), lindhardSlice kF q t =
        ∫ t in (-kF - q)..(kF - q), -(kF ^ 2 - (t + q) ^ 2) / (2 * t + q) := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      rw [max_eq_right (by nlinarith [hx.1, hx.2]),
        max_eq_left (by nlinarith [hx.1, hx.2])]
      ring
    have e2 : ∫ t in (kF - q)..(-kF), lindhardSlice kF q t = ∫ _ in (kF - q)..(-kF), (0 : ℝ) := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      rw [max_eq_right (by nlinarith [hx.1, hx.2]), max_eq_right (by nlinarith [hx.1, hx.2])]
      simp
    have e3 : ∫ t in (-kF)..kF, lindhardSlice kF q t =
        ∫ t in (-kF)..kF, (kF ^ 2 - t ^ 2) / (2 * t + q) := by
      refine piece_congr (by linarith) 0 fun x hx _ => ?_
      unfold lindhardSlice
      rw [max_eq_left (by nlinarith [hx.1, hx.2]), max_eq_right (by nlinarith [hx.1, hx.2])]
      ring
    rw [e1, e2, e3, intervalIntegral.integral_zero,
      integral_sliceQ (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; nlinarith [hx.1, hx.2]),
      integral_sliceP (fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; nlinarith [hx.1, hx.2]),
      log_one_add_sub_log_one_sub hkF hq (by linarith)]
    have l1 : Real.log (2 * -kF + q) = Real.log (2 * kF - q) := by
      rw [show 2 * -kF + q = -(2 * kF - q) by ring, Real.log_neg_eq_log]
    have l2 : Real.log (2 * (-kF - q) + q) = Real.log (2 * kF + q) := by
      rw [show 2 * (-kF - q) + q = -(2 * kF + q) by ring, Real.log_neg_eq_log]
    have l3 : Real.log (2 * (kF - q) + q) = Real.log (2 * kF - q) := by ring_nf
    simp only [sliceAF, sliceBF]
    rw [l1, l2, l3]
    field_simp
    ring

/-- Area of the disc `{p | p.1² + p.2² < s}` in the plane: `π max s 0`. -/
private lemma disc_volume_real (s : ℝ) :
    volume.real {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} = Real.pi * max s 0 := by
  rcases le_or_gt s 0 with hs | hs
  · have hempty : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [hempty, max_eq_right hs]
    simp
  · have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hpre : Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} =
        Metric.ball (0 : ℂ) (Real.sqrt s) := by
      ext z
      simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_ofPred_eq,
        Metric.mem_ball, dist_zero_right]
      rw [Real.lt_sqrt (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have h := Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet
    rw [hpre, Complex.volume_ball] at h
    rw [measureReal_def, ← h, max_eq_left hs.le]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg s),
      Real.sq_sqrt hs.le]
    simp [mul_comm]


/-- Indicator of the disc `p.1² + p.2² < s` in the transverse plane. -/
private def discInd (s : ℝ) (p : ℝ × ℝ) : ℝ := if p.1 ^ 2 + p.2 ^ 2 < s then 1 else 0

private lemma discSet_measurable (s : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} :=
  measurableSet_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable
    measurable_const

private lemma discInd_eq_indicator (s : ℝ) :
    discInd s = Set.indicator {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} 1 := by
  funext p
  simp only [discInd, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

private lemma discInd_integrable (s : ℝ) : Integrable (discInd s) := by
  have hfin : volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} ≠ ⊤ := by
    rcases le_or_gt s 0 with hs | hs
    · have hempty : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      rw [hempty]; simp
    · have hpre : Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s} =
          Metric.ball (0 : ℂ) (Real.sqrt s) := by
        ext z
        simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_ofPred_eq,
          Metric.mem_ball, dist_zero_right]
        rw [Real.lt_sqrt (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage
        (discSet_measurable s).nullMeasurableSet, hpre]
      exact measure_ball_lt_top.ne
  rw [discInd_eq_indicator, integrable_indicator_iff (discSet_measurable s)]
  exact integrableOn_const hfin

private lemma discInd_integral (s : ℝ) : ∫ p, discInd s p = Real.pi * max s 0 := by
  rw [discInd_eq_indicator, integral_indicator_one (discSet_measurable s), disc_volume_real]

/-- `∫ ‖c g‖ = |∫ c g|` for a nonnegative `g`. -/
private lemma integral_norm_const_mul {g : ℝ × ℝ → ℝ} (c : ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∫ p, ‖c * g p‖ = |∫ p, c * g p| := by
  have habs : ∀ p, ‖c * g p‖ = |c| * g p := fun p => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg p)]
  simp_rw [habs]
  rw [integral_const_mul, integral_const_mul, abs_mul, abs_of_nonneg (integral_nonneg hg)]

/-- The response integrand, in slice coordinates `k = (t, p)`. -/
private def responseSlice (C kF q t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (discInd (kF ^ 2 - t ^ 2) p - discInd (kF ^ 2 - (t + q) ^ 2) p) / (C * (t ^ 2 - (t + q) ^ 2))

private lemma responseSlice_integral (C kF q t : ℝ) :
    ∫ p, responseSlice C kF q t p = -(Real.pi / (C * q)) * lindhardSlice kF q t := by
  unfold responseSlice lindhardSlice
  rw [integral_div, integral_sub (discInd_integrable _) (discInd_integrable _), discInd_integral,
    discInd_integral, show C * (t ^ 2 - (t + q) ^ 2) = (2 * t + q) * -(C * q) by ring, ← div_div]
  ring

private lemma responseSlice_norm_integral (C kF q t : ℝ) :
    ∫ p, ‖responseSlice C kF q t p‖ = |∫ p, responseSlice C kF q t p| := by
  set K := C * (t ^ 2 - (t + q) ^ 2)
  rcases le_total (kF ^ 2 - t ^ 2) (kF ^ 2 - (t + q) ^ 2) with hab | hab
  · have hfg : ∀ p, responseSlice C kF q t p =
        -K⁻¹ * (discInd (kF ^ 2 - (t + q) ^ 2) p - discInd (kF ^ 2 - t ^ 2) p) := fun p => by
      unfold responseSlice; rw [div_eq_inv_mul]; ring
    have hg : ∀ p, 0 ≤ discInd (kF ^ 2 - (t + q) ^ 2) p - discInd (kF ^ 2 - t ^ 2) p := by
      intro p; unfold discInd; split_ifs with h1 h2 h2 <;> first | exact absurd (lt_of_lt_of_le h2 hab) h1 | norm_num
    simp_rw [hfg]
    exact integral_norm_const_mul _ hg
  · have hfg : ∀ p, responseSlice C kF q t p =
        K⁻¹ * (discInd (kF ^ 2 - t ^ 2) p - discInd (kF ^ 2 - (t + q) ^ 2) p) := fun p => by
      unfold responseSlice; rw [div_eq_inv_mul]
    have hg : ∀ p, 0 ≤ discInd (kF ^ 2 - t ^ 2) p - discInd (kF ^ 2 - (t + q) ^ 2) p := by
      intro p; unfold discInd; split_ifs with h1 h2 h2 <;> first | exact absurd (lt_of_lt_of_le h2 hab) h1 | norm_num
    simp_rw [hfg]
    exact integral_norm_const_mul _ hg

private lemma response_integrand_eq (hbar m kF q : ℝ) :
    (fun k : ℝ × ℝ × ℝ =>
      (fermiSeaOccupation kF k - fermiSeaOccupation kF (k + (q, 0, 0))) /
        (freeElectronEnergy hbar m k - freeElectronEnergy hbar m (k + (q, 0, 0)))) =
      fun k => responseSlice (hbar ^ 2 / (2 * m)) kF q k.1 k.2 := by
  funext k
  obtain ⟨t, y, z⟩ := k
  have hocc : ∀ s : ℝ, fermiSeaOccupation kF (s, y, z) = discInd (kF ^ 2 - s ^ 2) (y, z) := by
    intro s
    unfold fermiSeaOccupation discInd
    simp only
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
  simp only [Prod.mk_add_mk, add_zero]
  rw [hocc, hocc, responseSlice]
  congr 1
  unfold freeElectronEnergy
  ring

private lemma responseSlice_measurable (C kF q : ℝ) :
    Measurable fun k : ℝ × ℝ × ℝ => responseSlice C kF q k.1 k.2 := by
  unfold responseSlice discInd
  have hT : Continuous fun k : ℝ × ℝ × ℝ => k.2.1 ^ 2 + k.2.2 ^ 2 :=
    (continuous_snd.fst.pow 2).add (continuous_snd.snd.pow 2)
  refine Measurable.div (Measurable.sub ?_ ?_) ?_
  · exact Measurable.ite (measurableSet_lt hT.measurable
      (continuous_const.sub (continuous_fst.pow 2)).measurable) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_lt hT.measurable
      (continuous_const.sub ((continuous_fst.add continuous_const).pow 2)).measurable)
      measurable_const measurable_const
  · exact (continuous_const.mul ((continuous_fst.pow 2).sub
      ((continuous_fst.add continuous_const).pow 2))).measurable

/-- **Static Lindhard response.** For the free electron gas at zero temperature,
`χ₀(q) = −(m k_F/(π² ħ²)) F(q/(2k_F))`. -/
theorem staticLindhardResponse_eq {hbar m kF q : ℝ} (hhbar : hbar ≠ 0) (hm : m ≠ 0)
    (hkF : 0 < kF) (hq : 0 < q) :
    staticLindhardResponse hbar m kF q =
      -(m * kF / (Real.pi ^ 2 * hbar ^ 2)) * lindhard (q / (2 * kF)) := by
  set C := hbar ^ 2 / (2 * m) with hC
  have hint : Integrable (fun k : ℝ × ℝ × ℝ => responseSlice C kF q k.1 k.2) := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff (responseSlice_measurable C kF q).aestronglyMeasurable).2
      ⟨ae_of_all _ fun t => ?_, ?_⟩
    · exact ((discInd_integrable _).sub (discInd_integrable _)).div_const _
    · simp_rw [responseSlice_norm_integral, responseSlice_integral]
      exact ((lindhardSlice_integrable hkF hq).const_mul _).abs
  unfold staticLindhardResponse
  rw [response_integrand_eq, Measure.volume_eq_prod, integral_prod _
    (by rw [← Measure.volume_eq_prod]; exact hint)]
  simp only
  simp_rw [responseSlice_integral]
  rw [integral_const_mul, lindhardSlice_integral hkF hq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Lindhard's static dielectric function.** The static RPA dielectric function of the free
electron gas is `1 + (k_TF²/q²) F(q/(2k_F))`. -/
theorem rpaStaticDielectric_eq_lindhardDielectric {eps_r eps0 e m hbar kF q : ℝ}
    (hhbar : hbar ≠ 0) (hm : m ≠ 0) (hkF : 0 < kF) (hq : 0 < q) :
    rpaStaticDielectric eps_r eps0 e m hbar kF q = lindhardDielectric eps_r eps0 e m hbar kF q := by
  unfold rpaStaticDielectric lindhardDielectric thomasFermiWavevectorSq
  rw [staticLindhardResponse_eq hhbar hm hkF hq]
  ring

end Coelestis.MaterialsResponse
