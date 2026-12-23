import DFT.Continuum.HEG.Lindhard
import Stoodfast.Materials.ThomasFermi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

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
derivation of `ε(q)` from RPA; `ε(q)` is a definition here. The identification of `μ`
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
