import Coelestis.Nonequilibrium.OrnsteinUhlenbeck
import BrownianMotion.Gaussian.BrownianMotion

/-!
# Tests for NE-07 · Ornstein–Uhlenbeck process

1. **The hypotheses can hold together**: for every `γ`, `D` (with `γ > 0` where `D/γ` appears) the
   explicit solutions `m(t) = m₀ e^{−γt}`, `Σ(t) = D/γ + (Σ₀ − D/γ) e^{−2γt}` satisfy the moment
   equations on `t ≥ 0`, and `C(t) = (D/γ) e^{−γ|t|}` satisfies all three autocorrelation
   hypotheses (even, `C(0) = D/γ`, one-sided regression equation at `t = 0`).
2. **Known answers**: for `γ = 2`, `D = 1` the stationary variance is `1/2`, and a variance started
   at `1/2` stays there; for `γ = D = 1` the stationary density at the origin is `1/√(2π)`.
3. **Known answer (Maxwell)**: with `D = γ k_B T / M` the stationary variance is `k_B T / M`.
-/

namespace Coelestis.Nonequilibrium.Test

open Real Set

/-- Test 1a: the exponential mean solves the mean equation. -/
private theorem mean_witness (γ m₀ : ℝ) :
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => m₀ * Real.exp (-γ * s))
      (-γ * (fun s => m₀ * Real.exp (-γ * s)) t) (Ici 0) t := by
  intro t _
  have := (((hasDerivAt_id t).const_mul (-γ)).exp.const_mul m₀).hasDerivWithinAt (s := Ici 0)
  simp only [id_eq, mul_one] at this
  convert this using 1
  ring

/-- Test 1b: the relaxing variance solves the variance equation. -/
private theorem variance_witness {γ : ℝ} (hγ : 0 < γ) (D S₀ : ℝ) :
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => D / γ + (S₀ - D / γ) * Real.exp (-2 * γ * s))
      (-2 * γ * (fun s => D / γ + (S₀ - D / γ) * Real.exp (-2 * γ * s)) t + 2 * D) (Ici 0) t := by
  intro t _
  have := ((((hasDerivAt_id t).const_mul (-2 * γ)).exp.const_mul (S₀ - D / γ)).const_add
    (D / γ)).hasDerivWithinAt (s := Ici 0)
  simp only [id_eq, mul_one] at this
  convert this using 1
  field_simp
  ring

/-- Test 1c: `C(t) = (D/γ) e^{−γ|t|}` satisfies every hypothesis of
`ou_stationary_autocorrelation`. -/
private theorem autocorrelation_witness {γ D : ℝ} :
    (∀ t, (fun s => D / γ * Real.exp (-γ * |s|)) (-t) = (fun s => D / γ * Real.exp (-γ * |s|)) t) ∧
    (fun s => D / γ * Real.exp (-γ * |s|)) 0 = D / γ ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => D / γ * Real.exp (-γ * |s|))
      (-γ * (fun s => D / γ * Real.exp (-γ * |s|)) t) (Ici 0) t := by
  refine ⟨fun t => by simp [abs_neg], by simp, fun t ht => ?_⟩
  have h := (((hasDerivAt_id t).const_mul (-γ)).exp.const_mul (D / γ)).hasDerivWithinAt
    (s := Ici 0)
  have h' : HasDerivWithinAt (fun s => D / γ * Real.exp (-γ * |s|))
      (D / γ * (Real.exp (-γ * id t) * (-γ * 1))) (Ici 0) t :=
    h.congr (fun s hs => by simp [abs_of_nonneg (mem_Ici.mp hs)]) (by simp [abs_of_nonneg ht])
  convert h' using 1
  simp [abs_of_nonneg ht]; ring

/-- All hypotheses of the autocorrelation theorem hold together with `γ = 1`, `D = 2`, and the
theorem returns the witness itself. -/
example (t : ℝ) : (fun s : ℝ => 2 / 1 * Real.exp (-1 * |s|)) t = 2 / 1 * Real.exp (-1 * |t|) :=
  ou_stationary_autocorrelation (γ := 1) (D := 2) one_pos autocorrelation_witness.1
    autocorrelation_witness.2.1 autocorrelation_witness.2.2 t

/-- Test 2a: for `γ = 2`, `D = 1` every variance solution tends to `1/2`. -/
example (S₀ : ℝ) :
    Filter.Tendsto (fun s => 1 / 2 + (S₀ - 1 / 2) * Real.exp (-2 * 2 * s)) Filter.atTop
      (nhds (1 / 2)) :=
  ou_variance_tendsto (D := 1) two_pos (by simpa using variance_witness (γ := 2) two_pos 1 S₀)

/-- Test 2b: the stationary-variance criterion: starting at `1/2` the variance stays at `1/2`. -/
example : ∀ t, 0 ≤ t → (fun s => (1 : ℝ) / 2 + (1 / 2 - 1 / 2) * Real.exp (-2 * 2 * s)) t =
    (fun s => (1 : ℝ) / 2 + (1 / 2 - 1 / 2) * Real.exp (-2 * 2 * s)) 0 :=
  (ou_variance_stationary_iff (D := 1) two_pos
    (by simpa using variance_witness (γ := 2) two_pos 1 (1 / 2))).mpr (by norm_num)

/-- Test 2c: the stationary density for `γ = D = 1` at `x = 0` is `1/√(2π)`. -/
example : ouStationaryDensity 1 1 0 = 1 / Real.sqrt (2 * π) := by
  simp [ouStationaryDensity]

/-- Test 2d: the stationary variance for `γ = 2`, `D = 1` is `1/2`. -/
example : ∫ x, x ^ 2 * ouStationaryDensity 2 1 x = 1 / 2 :=
  ouStationaryDensity_variance two_pos one_pos

/-- Test 3: with `D = γ k_B T / M` the stationary variance `D/γ` is the Maxwell value
`k_B T / M`. -/
example {γ kT M : ℝ} (hγ : 0 < γ) (hM : 0 < M) (hkT : 0 < kT) :
    ∫ v, v ^ 2 * ouStationaryDensity γ (γ * kT / M) v = kT / M := by
  rw [ouStationaryDensity_variance hγ (by positivity)]
  field_simp

/-! ### Tests for the Wiener-integral process (NE-07.13–NE-07.17)

4. **The hypotheses can hold together**: the canonical Brownian motion `brownian` on
   `(ℝ≥0 → ℝ, gaussianLimit)` of the vendored brownian-motion library is pre-Brownian, and
   `ouKernel_memLp` supplies the `L²` representative; for `γ = D = 1` the law of `x(t)` is
   `N(0, 1 − e^{−2t})`.
5. **Known answers**: the kernel at `t = 0` vanishes (the process starts at `x(0) = 0`), and for
   `γ = D = 1` the variance `Cov(x(t), x(t))` is `1 − e^{−2t}`.
Written by Claude Opus 5.5 medium.
-/

section Process

open MeasureTheory ProbabilityTheory StochasticCalculus
open scoped NNReal

/-- Test 4: non-vacuity with the canonical Brownian motion; the law of `x(t)` for `γ = D = 1`. -/
example (t : ℝ≥0) :
    gaussianLimit.map (fun ω => Real.sqrt (2 * 1) *
      wienerIntegral isBrownianReal_brownian.toIsPreBrownianReal
        (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω) =
      gaussianReal 0 (1 / 1 * (1 - Real.exp (-(2 * 1 * t)))).toNNReal :=
  ouWiener_map_eq_gaussianReal _ one_pos zero_le_one t _ (MemLp.coeFn_toLp _)

/-- Test 5a: the kernel at `t = 0` vanishes, so the process starts at `0`. -/
example (γ : ℝ) (s : ℝ≥0) : ouKernel γ 0 s = 0 := by
  simp [ouKernel]

/-- Test 5b: for `γ = D = 1` the variance of `x(t)` is `1 − e^{−2t}`. -/
example (t : ℝ≥0) :
    cov[fun ω => Real.sqrt (2 * 1) * wienerIntegral isBrownianReal_brownian.toIsPreBrownianReal
          (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω,
        fun ω => Real.sqrt (2 * 1) * wienerIntegral isBrownianReal_brownian.toIsPreBrownianReal
          (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω; gaussianLimit] =
      1 - Real.exp (-(2 * (t : ℝ))) := by
  rw [ouWiener_covariance _ one_pos zero_le_one t t _ _ (MemLp.coeFn_toLp _)
    (MemLp.coeFn_toLp _)]
  rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero]
  ring_nf

end Process

-- ==== appended: R-GR09-GR20-NE07 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### Tests for the stationary process (NE-07.18–NE-07.19)

6. **The hypotheses can hold together**: on `ℝ × (ℝ≥0 → ℝ)` with the product of `N(0, 1)` and the
   Gaussian projective limit, the second coordinate is a measurable pre-Brownian motion and the
   first coordinate is an independent `N(0, D/γ)` initial value for `γ = D = 1`.
7. **Known answers**: for `γ = D = 1` the law of `x(t)` is `N(0, 1)` at every `t`, and
   `Cov(x(s), x(t)) = e^{−|t−s|}`; at equal times the variance is `1`.
Written by Claude Opus 5.5 medium.
-/

section Stationary

open MeasureTheory ProbabilityTheory StochasticCalculus
open scoped NNReal

private noncomputable abbrev statP : Measure (ℝ × (ℝ≥0 → ℝ)) :=
  (gaussianReal 0 1).prod gaussianLimit

private def statB (t : ℝ≥0) (ω : ℝ × (ℝ≥0 → ℝ)) : ℝ := ω.2 t

private lemma statB_meas (t : ℝ≥0) : Measurable (statB t) :=
  (measurable_pi_apply t).comp measurable_snd

private lemma statB_pre : IsPreBrownianReal statB statP := by
  refine HasLaw.IsPreBrownianReal ⟨measurable_snd.aemeasurable, ?_⟩
  have h : (fun ω : ℝ × (ℝ≥0 → ℝ) => (statB · ω)) = Prod.snd := rfl
  rw [h, Measure.map_snd_prod]
  simp

private lemma statX_law : HasLaw (fun ω : ℝ × (ℝ≥0 → ℝ) => ω.1)
    (gaussianReal 0 (1 / 1 : ℝ).toNNReal) statP := by
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  have h : (fun ω : ℝ × (ℝ≥0 → ℝ) => ω.1) = Prod.fst := rfl
  rw [h, Measure.map_fst_prod]
  simp

private lemma statX_indep :
    IndepFun (fun ω : ℝ × (ℝ≥0 → ℝ) => ω.1) (fun ω t => statB t ω) statP :=
  indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- Test 6 and 7a: the stationary law `N(0, 1)` at every time for `γ = D = 1`. -/
example (t : ℝ≥0) :
    statP.map (fun ω => Real.exp (-(1 * t)) * ω.1 + Real.sqrt (2 * 1) *
      wienerIntegral statB_pre (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω) =
      gaussianReal 0 (1 / 1 : ℝ).toNNReal :=
  ouStationary_map_eq_gaussianReal statB_pre statB_meas one_pos zero_le_one statX_law
    statX_indep t _ (MemLp.coeFn_toLp _)

/-- Test 7b: the stationary covariance `e^{−|t−s|}` for `γ = D = 1`. -/
example (s t : ℝ≥0) :
    cov[fun ω => Real.exp (-(1 * s)) * ω.1 + Real.sqrt (2 * 1) *
          wienerIntegral statB_pre (MemLp.toLp (ouKernel 1 s) (ouKernel_memLp 1 s)) ω,
        fun ω => Real.exp (-(1 * t)) * ω.1 + Real.sqrt (2 * 1) *
          wienerIntegral statB_pre (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω; statP] =
      Real.exp (-|(t : ℝ) - s|) := by
  rw [ouStationary_covariance statB_pre statB_meas one_pos zero_le_one statX_law statX_indep s t
    _ _ (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
  simp

/-- Test 7c: at equal times the stationary variance is `D/γ = 1`. -/
example (t : ℝ≥0) :
    cov[fun ω => Real.exp (-(1 * t)) * ω.1 + Real.sqrt (2 * 1) *
          wienerIntegral statB_pre (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω,
        fun ω => Real.exp (-(1 * t)) * ω.1 + Real.sqrt (2 * 1) *
          wienerIntegral statB_pre (MemLp.toLp (ouKernel 1 t) (ouKernel_memLp 1 t)) ω; statP] =
      1 := by
  rw [ouStationary_covariance statB_pre statB_meas one_pos zero_le_one statX_law statX_indep t t
    _ _ (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)]
  simp

end Stationary

end Coelestis.Nonequilibrium.Test
