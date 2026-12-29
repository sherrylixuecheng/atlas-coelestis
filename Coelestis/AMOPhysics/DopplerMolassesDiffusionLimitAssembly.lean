import Coelestis.AMOPhysics.DopplerBlochJump
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# AM-14 · Diffusion generator from velocity-dependent optical-molasses recoil

Consider one axial momentum coordinate of a two-level atom in six
independent beams. The isolated-beam rates follow the weak-saturation
formula with its exact dependence on Doppler detuning. The emission law
is finite, nonnegative, normalized, axially centered, and has axial
second moment one third. The physical parameters are positive and the
detuning is red.

Scale each recoil by `ε`, let the rates sample the velocity at
`ε p/M`, and accelerate the generator by `ε⁻²`. On every real
`C²` test at each fixed momentum, the limit as `ε → 0+` is the
Ornstein–Uhlenbeck generator with drift `−(β/M)p` and diffusion
`2R(ℏk)²`. The first derivative term uses the exact force derivative
at rest. The second derivative term uses the finite recoil second moment.
A Taylor remainder gives convergence on general tests. This concerns
generator convergence, with independent beams and weak saturation
retained. Construction and convergence of stochastic processes are
separate.
Catalogue id: AM-14.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The exact velocity-dependent rate in the weak-saturation model.
The scaled momentum argument in the Doppler detuning is `ε p/M`. -/
noncomputable def molassesExactBeamRate (Γ k s δ M ε p : ℝ) (b : Fin 6) : ℝ :=
  beamScatteringRate Γ s (δ - k * molassesBeamAxial b * (ε * p / M))

/-- The nonlinear rate stays positive on the whole momentum axis. -/
theorem molasses_exact_beam_rate_pos (Γ k s δ M ε p : ℝ) (b : Fin 6)
    (hLinewidth : 0 < Γ) (hIntensity : 0 < s) :
    0 < molassesExactBeamRate Γ k s δ M ε p b := by
  unfold molassesExactBeamRate beamScatteringRate
  positivity

private lemma quadratic_recoil_taylor (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (p c : ℝ) :
    Tendsto (fun ε => (f (p + ε * c) - f p - ε * c * deriv f p) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (c ^ 2 * (deriv (deriv f) p / 2))) := by
  have hPoly (q : ℝ) : taylorWithinEval f 2 univ p q =
      f p + (q - p) * deriv f p + (q - p) ^ 2 * (deriv (deriv f) p / 2) := by
    rw [taylorWithinEval_succ f 1 univ p q, taylorWithinEval_succ f 0 univ p q]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul]
    <;> ring
  have hTaylor : Tendsto
      (fun q => (f q - taylorWithinEval f 2 univ p q) / (q - p) ^ 2)
      (𝓝 p) (𝓝 0) := by
    simpa only [nhdsWithin_univ] using
      Real.taylor_tendsto (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ p) hf.contDiffOn
  let q (ε : ℝ) := p + ε * c
  have hCont : Continuous q := continuous_const.add (continuous_id.mul_const c)
  have hShift : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have h := (hCont.continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa only [q, zero_mul, add_zero] using h
  have hRemainder :
      Tendsto (fun ε => c ^ 2 * ((f (q ε) - taylorWithinEval f 2 univ p (q ε)) /
        (q ε - p) ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hTaylor.comp hShift).const_mul (c ^ 2)
  have hAdjusted := hRemainder.add_const (c ^ 2 * (deriv (deriv f) p / 2))
  rw [zero_add] at hAdjusted
  apply hAdjusted.congr'
  have hNear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hNear] with ε hε
  have hεpos : 0 < ε := hε
  by_cases hc : c = 0
  · simp [q, hc]
  · rw [hPoly, show q ε - p = ε * c by dsimp [q]; ring]
    dsimp only [q]
    field_simp [hεpos.ne', hc]
    ring

private lemma molasses_mean_kick {ι : Type*} [Fintype ι] (ℏ k a : ℝ)
    (w u : ι → ℝ) (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0) :
    ∑ j, w j * (ℏ * k * a + ℏ * k * u j) = ℏ * k * a := by
  calc
    _ = (ℏ * k * a) * (∑ j, w j) + (ℏ * k) * (∑ j, w j * u j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hSum, hMean]; ring

private lemma molasses_exact_drift (ℏ Γ k s δ M ε p : ℝ) :
    (∑ b : Fin 6, molassesExactBeamRate Γ k s δ M ε p b * (ℏ * k * molassesBeamAxial b)) =
      dopplerForce ℏ Γ k s δ (ε * p / M) := by
  rw [dopplerForce_eq_rate_difference]
  simp only [molassesExactBeamRate, Fin.sum_univ_succ, Fin.sum_univ_zero, molassesBeamAxial,
    Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_zero, zero_mul, add_zero,
    mul_neg, neg_mul, sub_neg_eq_add]
  ring

private lemma molasses_drift_limit (ℏ Γ k s δ M p : ℝ) (hLinewidth : 0 < Γ) :
    Tendsto (fun ε => dopplerForce ℏ Γ k s δ (ε * p / M) / ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(dopplerFriction ℏ Γ k s δ / M) * p)) := by
  obtain ⟨hRest, hDeriv⟩ := doppler_force_linearization ℏ Γ k s δ hLinewidth
  have hVelocity : HasDerivAt (fun ε : ℝ => ε * p / M) (p / M) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const p).div_const M)
  have hForce : HasDerivAt (fun ε => dopplerForce ℏ Γ k s δ (ε * p / M))
      (-(dopplerFriction ℏ Γ k s δ) * (p / M)) 0 :=
    hDeriv.comp_of_eq 0 hVelocity (by simp)
  have hScale : -(dopplerFriction ℏ Γ k s δ) * (p / M) =
      -(dopplerFriction ℏ Γ k s δ / M) * p := by ring
  simpa only [zero_add, zero_mul, zero_div, hRest, sub_zero, smul_eq_mul, ← div_eq_inv_mul, hScale]
    using hForce.tendsto_slope_zero_right

/-- The actual rescaled recoil generator on a fixed twice continuously
differentiable test converges at each momentum to the axial diffusion
generator with the computed drift and diffusion coefficients. -/
theorem molasses_jump_generator_diffusion_limit {ι : Type*} [Fintype ι]
    (ℏ Γ k s δ M p : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M) (hWeight : ∀ j, 0 ≤ w j)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0)
    (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3) (hf : ContDiff ℝ 2 f) :
    Tendsto
      (fun ε => molassesJumpGenerator (molassesExactBeamRate Γ k s δ M ε)
        (ε * ℏ) k w u f p / ε ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(dopplerFriction ℏ Γ k s δ / M) * p * deriv f p +
        2 * beamScatteringRate Γ s δ * (ℏ * k) ^ 2 * deriv (deriv f) p)) := by
  let a := molassesBeamAxial
  let R := beamScatteringRate Γ s δ
  let rate (ε : ℝ) (b : Fin 6) := molassesExactBeamRate Γ k s δ M ε p b
  let kick (b : Fin 6) (j : ι) := ℏ * k * a b + ℏ * k * u j
  let remainder (ε : ℝ) (b : Fin 6) (j : ι) :=
    (f (p + ε * kick b j) - f p - ε * kick b j * deriv f p) / ε ^ 2
  let quadratic (ε : ℝ) := ∑ b : Fin 6, rate ε b * ∑ j, w j * remainder ε b j
  have hContinuousRate : Continuous (beamScatteringRate Γ s) := by
    unfold beamScatteringRate
    have hDen : Continuous (fun x : ℝ => 1 + (2 * x / Γ) ^ 2) :=
      continuous_const.add (((continuous_id.const_mul 2).div_const Γ).pow 2)
    exact continuous_const.mul (hDen.inv₀ fun x => by positivity)
  have hRate (b : Fin 6) : Tendsto (fun ε => rate ε b) (𝓝[>] (0 : ℝ)) (𝓝 R) := by
    have hDetuning : Continuous (fun ε : ℝ => δ - k * a b * (ε * p / M)) :=
      continuous_const.sub (((continuous_id.mul_const p).div_const M).const_mul (k * a b))
    have h := ((hContinuousRate.comp hDetuning).continuousAt (x := 0)).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    simpa only [rate, molassesExactBeamRate, a, R, Function.comp_def, zero_mul, zero_div,
      mul_zero, sub_zero] using h
  have hQuadratic : Tendsto quadratic (𝓝[>] (0 : ℝ))
      (𝓝 (∑ b : Fin 6, R * ∑ j, w j * (kick b j ^ 2 * (deriv (deriv f) p / 2)))) := by
    unfold quadratic
    refine tendsto_finsetSum Finset.univ fun b _ => (hRate b).mul ?_
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact (quadratic_recoil_taylor f hf p (kick b j)).const_mul (w j)
  have hCoefficient :
      (∑ b : Fin 6, R * ∑ j, w j * (kick b j ^ 2 * (deriv (deriv f) p / 2))) =
        2 * R * (ℏ * k) ^ 2 * deriv (deriv f) p := by
    let c := deriv (deriv f) p / 2
    have hInner (b : Fin 6) :
        (∑ j, w j * (kick b j ^ 2 * c)) = (∑ j, w j * kick b j ^ 2) * c := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    change (∑ b : Fin 6, R * ∑ j, w j * (kick b j ^ 2 * c)) = _
    calc
      _ = (∑ b : Fin 6, R * ∑ j, w j * kick b j ^ 2) * c := by
        rw [Finset.sum_mul Finset.univ (fun b : Fin 6 => R * ∑ j, w j * kick b j ^ 2) c]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hInner]
        ring
      _ = recoilHeatingRate ℏ k R w u * c := rfl
      _ = _ := by rw [recoil_heating_rate_eq ℏ k R w u hSum hMean hSecond]; dsimp [c]; ring
  rw [hCoefficient] at hQuadratic
  have hExact (ε : ℝ) (hε : 0 < ε) :
      molassesJumpGenerator (molassesExactBeamRate Γ k s δ M ε) (ε * ℏ) k w u f p / ε ^ 2 =
        (dopplerForce ℏ Γ k s δ (ε * p / M) / ε) * deriv f p + quadratic ε := by
    have hInside (b : Fin 6) :
        (∑ j, w j * (f (p + ε * kick b j) - f p)) =
          ε * deriv f p * (ℏ * k * a b) + ε ^ 2 * ∑ j, w j * remainder ε b j := by
      rw [← molasses_mean_kick ℏ k (a b) w u hSum hMean]
      change _ = ε * deriv f p * (∑ j, w j * kick b j) + ε ^ 2 * ∑ j, w j * remainder ε b j
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [remainder]
      field_simp [hε.ne']
      ring
    have hNumerator :
        molassesJumpGenerator (molassesExactBeamRate Γ k s δ M ε) (ε * ℏ) k w u f p =
          ε * deriv f p * (∑ b : Fin 6, rate ε b * (ℏ * k * a b)) + ε ^ 2 * quadratic ε := by
      calc
        _ = ∑ b : Fin 6, rate ε b * (∑ j, w j * (f (p + ε * kick b j) - f p)) := by
          unfold molassesJumpGenerator
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hKick : ε * ℏ * k * a b + ε * ℏ * k * u j = ε * kick b j := by
            dsimp only [kick]
            ring
          change w j * (f (p + (ε * ℏ * k * a b + ε * ℏ * k * u j)) - f p) = _
          rw [hKick]
        _ = ∑ b : Fin 6, rate ε b *
            (ε * deriv f p * (ℏ * k * a b) + ε ^ 2 * ∑ j, w j * remainder ε b j) := by
          simp only [hInside]
        _ = _ := by
          have hFirst := Finset.mul_sum Finset.univ
            (fun b : Fin 6 => rate ε b * (ℏ * k * a b)) (ε * deriv f p)
          have hSecondSum := Finset.mul_sum Finset.univ
            (fun b : Fin 6 => rate ε b * ∑ j, w j * remainder ε b j) (ε ^ 2)
          unfold quadratic
          rw [hFirst, hSecondSum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
    rw [hNumerator]
    change (ε * deriv f p * (∑ b : Fin 6, molassesExactBeamRate Γ k s δ M ε p b *
      (ℏ * k * molassesBeamAxial b)) + ε ^ 2 * quadratic ε) / ε ^ 2 = _
    rw [molasses_exact_drift]
    field_simp [hε.ne']
  have hDrift := (molasses_drift_limit ℏ Γ k s δ M p hLinewidth).mul_const (deriv f p)
  apply (hDrift.add hQuadratic).congr'
  have hNear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact hNear.mono fun ε hε => (hExact ε hε).symm

end Coelestis.AMOPhysics
