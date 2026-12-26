import Coelestis.AMOPhysics.HeliumVariationalCharge
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# AM-56 · One-electron integrals of the hydrogenic 1s trial orbital

**What changes against AM-56.** AM-56 (`HeliumVariationalCharge`) takes the trial energy
`ζ² − 2Zζ + (5/8)ζ` of the helium-like product state as a model input. Here the one-electron
parts of that expression are evaluated in `ℝ³`. For the 1s orbital
`ψ_ζ(x) = √(ζ³/π) e^{−ζ|x|}` with charge `ζ > 0` (Hartree units, infinite nuclear mass):
* `hydrogenic1s_normalized`: `∫ ψ_ζ² = 1`;
* `hydrogenic1s_nuclear`: the nuclear attraction is `∫ ψ_ζ² (−Z/|x|) = −Zζ`;
* `hydrogenic1s_kinetic`: the kinetic energy in quadratic-form (gradient) form is
  `½ ∫ |∇ψ_ζ|² = ζ²/2`;
* `helium_trial_energy_one_electron`: two electrons give `2(ζ²/2) + 2(−Zζ) = ζ² − 2Zζ`, the first
  two terms of the AM-56 trial energy. The electron-repulsion term `(5/8)ζ` is the remaining input.

**Setting.** Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure. The kinetic energy is
the quadratic form `½ ∫ |∇ψ|²` of `−½Δ`, which avoids the cusp of `ψ_ζ` at the nucleus. The
gradient is the Fréchet derivative, defined everywhere except the null set `{0}`.

**Proof sketch.** All three integrands are radial. Mathlib's polar formula
`∫ f(|x|) dx = 3 · vol(B₁) · ∫₀^∞ r² f(r) dr`, with `vol(B₁) = 4π/3`, reduces them to Euler
integrals `∫₀^∞ r^{a−1} e^{−2ζr} dr = Γ(a)/(2ζ)^a`. Away from the origin the norm has a derivative
of operator norm one, so `|∇ψ_ζ| = ζ ψ_ζ`.

**Not covered.** The electron-repulsion integral `∫∫ ψ_ζ(1)² ψ_ζ(2)²/|r₁ − r₂| = 5ζ/8` (Newton's
shell theorem and a double radial integral). Also not covered: the six-dimensional separation of
the product-state expectation into these one-electron pieces (Fubini with the normalization), and
the variational principle.

Catalogue id: AM-56. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Hydrogenic 1s orbital `ψ_ζ(x) = √(ζ³/π) e^{−ζ|x|}` with effective charge `ζ` in `ℝ³`. -/
noncomputable def hydrogenic1s (ζ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(ζ ^ 3 / π) * Real.exp (-ζ * ‖x‖)

/-- Polar formula in `ℝ³`: `∫ f(|x|) dx = 4π ∫₀^∞ r² f(r) dr`. -/
private theorem am56_polar (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * π * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  rw [integral_fun_norm_addHaar volume f]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hdim, hball]
  simp only [smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-- Euler integral `∫₀^∞ r^k e^{−b r} dr = k!/b^{k+1}` for natural `k` and `b > 0`. -/
private theorem am56_euler (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)) = k.factorial / b ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hb
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)) =
      ∫ y in Ioi (0 : ℝ), y ^ ((k : ℝ) + 1 - 1) * Real.exp (-(b * y)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial]
  rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [one_div, inv_pow]
  ring

private theorem am56_sq (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3)) :
    hydrogenic1s ζ x ^ 2 = ζ ^ 3 / π * Real.exp (-(2 * ζ * ‖x‖)) := by
  unfold hydrogenic1s
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- **Normalization.** `∫ ψ_ζ² = 1` for `ζ > 0`. -/
theorem hydrogenic1s_normalized (ζ : ℝ) (hζ : 0 < ζ) :
    ∫ x, hydrogenic1s ζ x ^ 2 = 1 := by
  have hfun : (fun x => hydrogenic1s ζ x ^ 2) =
      fun x : EuclideanSpace ℝ (Fin 3) =>
        (fun y : ℝ => ζ ^ 3 / π * Real.exp (-(2 * ζ * y))) ‖x‖ :=
    funext (am56_sq ζ hζ)
  rw [hfun]
  refine (am56_polar (fun y : ℝ => ζ ^ 3 / π * Real.exp (-(2 * ζ * y)))).trans ?_
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ 2 * (ζ ^ 3 / π * Real.exp (-(2 * ζ * y))) =
      ζ ^ 3 / π * ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.exp (-((2 * ζ) * y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    ring_nf
  rw [hcongr, am56_euler 2 (by positivity)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num [Nat.factorial]
  ring

/-- **Nuclear attraction.** `∫ ψ_ζ² (−Z/|x|) = −Zζ` for `ζ > 0`. -/
theorem hydrogenic1s_nuclear (ζ Z : ℝ) (hζ : 0 < ζ) :
    ∫ x, hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖) = -Z * ζ := by
  have hfun : (fun x => hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖)) =
      fun x : EuclideanSpace ℝ (Fin 3) =>
        (fun y : ℝ => ζ ^ 3 / π * Real.exp (-(2 * ζ * y)) * (-Z / y)) ‖x‖ := by
    funext x
    rw [am56_sq ζ hζ]
  rw [hfun]
  refine (am56_polar (fun y : ℝ => ζ ^ 3 / π * Real.exp (-(2 * ζ * y)) * (-Z / y))).trans ?_
  have hcongr : ∫ y in Ioi (0 : ℝ), y ^ 2 * (ζ ^ 3 / π * Real.exp (-(2 * ζ * y)) * (-Z / y)) =
      ζ ^ 3 / π * (-Z) * ∫ y in Ioi (0 : ℝ), y ^ 1 * Real.exp (-((2 * ζ) * y)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp
  rw [hcongr, am56_euler 1 (by positivity)]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num [Nat.factorial]
  ring

/-- Away from the nucleus, `|∇ψ_ζ| = ζ ψ_ζ`. -/
private theorem am56_grad_norm (ζ : ℝ) (hζ : 0 < ζ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) : ‖fderiv ℝ (hydrogenic1s ζ) x‖ = ζ * hydrogenic1s ζ x := by
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) x :=
    (contDiffAt_norm ℝ hx (n := 1)).differentiableAt (by norm_num)
  have hn : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) x) x := hdiff.hasFDerivAt
  have hψ : HasFDerivAt (hydrogenic1s ζ)
      (√(ζ ^ 3 / π) • (Real.exp (-ζ * ‖x‖) •
        ((-ζ) • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) x))) x := by
    have h1 := (hn.const_mul (-ζ)).exp
    have h2 := h1.const_mul (√(ζ ^ 3 / π))
    exact h2
  rw [hψ.fderiv, norm_smul, norm_smul, norm_smul, norm_fderiv_norm hdiff]
  unfold hydrogenic1s
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _), abs_neg,
    abs_of_pos hζ]
  ring

/-- **Kinetic energy.** The quadratic form `½ ∫ |∇ψ_ζ|²` of `−½Δ` is `ζ²/2` for `ζ > 0`. -/
theorem hydrogenic1s_kinetic (ζ : ℝ) (hζ : 0 < ζ) :
    1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2 = ζ ^ 2 / 2 := by
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
      ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2 = ζ ^ 2 * hydrogenic1s ζ x ^ 2 := by
    have h0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    rw [am56_grad_norm ζ hζ x hx]
    ring
  rw [integral_congr_ae hae, integral_const_mul, hydrogenic1s_normalized ζ hζ]
  ring

/-- **One-electron part of the helium trial energy.** Two electrons in `ψ_ζ` contribute kinetic
`2 · ζ²/2` and nuclear attraction `2 · (−Zζ)`. Adding the electron repulsion `(5/8)ζ` (an
input here) gives the AM-56 model energy `ζ² − 2Zζ + (5/8)ζ`. -/
theorem helium_trial_energy_one_electron (Z ζ : ℝ) (hζ : 0 < ζ) :
    2 * (1 / 2 * ∫ x, ‖fderiv ℝ (hydrogenic1s ζ) x‖ ^ 2) +
        2 * (∫ x, hydrogenic1s ζ x ^ 2 * (-Z / ‖x‖)) + 5 / 8 * ζ =
      heliumTrialEnergy Z ζ := by
  rw [hydrogenic1s_kinetic ζ hζ, hydrogenic1s_nuclear ζ Z hζ, heliumTrialEnergy]
  ring

end Coelestis.AMOPhysics
