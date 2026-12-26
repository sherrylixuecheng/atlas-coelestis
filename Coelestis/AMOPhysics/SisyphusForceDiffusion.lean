import Coelestis.AMOPhysics.SisyphusCoolingBalance
import Coelestis.AMOPhysics.SisyphusMultilevelReduction

/-!
# AM-39 · Force-fluctuation diffusion of lin ⊥ lin Sisyphus cooling from the rate model

**What changes against AM-39.** AM-39 (`SisyphusCoolingBalance`) supplies the retained
force-fluctuation diffusion `sisyphusDiffusion` as a formula: the four-phase average of
`2 ℏ² k² d² s sin⁴θ / Γ`. Here that coefficient is derived from the AM-43 two-population rate
model (`SisyphusMultilevelReduction`). The diffusion is taken in its Green–Kubo form: the time
integral of the stationary autocorrelation of the fluctuating force of the two-state process.

**Setting.** A red-detuned transition with `δ = −d`. Saturation `s = κ = Ω²/(Γ² + 4δ²)`, and the
lin ⊥ lin σ± intensities `(1 ± cos θ)/2` at phase `θ = 2kz`. At fixed `θ` the atom jumps between
the ground sublevels `m = ±1/2`. The AM-43 pumping rates are `γ₊ = sisyphusRateUp` (into `+1/2`)
and `γ₋ = sisyphusRateDown`, so `ṗ₊ = γ₊ (1 − p₊) − γ₋ p₊`. In sublevel `±` the force is
`F± = −∂_z(ℏ U±) = −2k ∂_θ(ℏ U±)`, with the AM-43 light shifts `U± = sisyphusShiftUp/Down`.

**Results.**
* `twoState_relaxation`: every solution of the two-state rate equation relaxes as
  `p(t) = Π + (p(0) − Π) e^{−γt}`, with `γ = γ₊ + γ₋` and `Π = γ₊/γ`.
* `twoState_force_correlation`: let the conditional populations `pU` and `pD` start in `+` and
  in `−`. The stationary force autocorrelation is then
  `C(t) = Σ_j Π_j F_j ⟨F(t) | j⟩ − ⟨F⟩² = (Fp − Fm)² Π(1 − Π) e^{−γt}`. It is integrable on
  `(0, ∞)` with integral `(Fp − Fm)² Π(1 − Π)/γ`.
* `sisyphus_diffusion_from_rate_model`: with the AM-43 lin ⊥ lin rates and light shifts, the
  local integral is `2 ℏ² k² d² s sin⁴θ/Γ`. Its average over the four AM-39 phases
  `θ_j = jπ/4` is `sisyphusDiffusion ℏ k d Γ s`.

**Assumptions.** The jump picture at fixed position (the atom is at rest during a correlation
time) and the Green–Kubo definition of the diffusion coefficient are modelling inputs. The other
diffusion contributions (spontaneous-emission recoil and absorption fluctuations), continuous
wavelength averaging and the Fokker–Planck description are not covered. AM-39 retains only this
term.

Catalogue id: AM-39. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MeasureTheory Set Real

/-- Stationary autocorrelation `⟨δF(t) δF(0)⟩` of the force of a two-state jump process with
forces `Fp`, `Fm`, stationary population `Pst` of `+`, and conditional populations of `+` at
time `t` after starting in `+` (`pU`) or in `−` (`pD`). -/
noncomputable def sisyphusForceCorrelation (Fp Fm Pst : ℝ) (pU pD : ℝ → ℝ) (t : ℝ) : ℝ :=
  Pst * Fp * (Fp * pU t + Fm * (1 - pU t)) + (1 - Pst) * Fm * (Fp * pD t + Fm * (1 - pD t)) -
    (Pst * Fp + (1 - Pst) * Fm) ^ 2

/-- **Relaxation of the two-state rate equation.** Every solution of
`ṗ = γ₊ (1 − p) − γ₋ p` with `γ = γ₊ + γ₋ > 0` is `p(t) = Π + (p(0) − Π) e^{−γt}`,
`Π = γ₊/γ`. -/
theorem twoState_relaxation (γu γd : ℝ) (hγ : 0 < γu + γd) (p : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (γu * (1 - p t) - γd * p t) t) (t : ℝ) :
    p t = γu / (γu + γd) + (p 0 - γu / (γu + γd)) * Real.exp (-(γu + γd) * t) := by
  set γ := γu + γd with hγdef
  set Pst := γu / γ with hPst
  have hγPst : γ * Pst = γu := by rw [hPst]; field_simp
  set q : ℝ → ℝ := fun s => (p s - Pst) * Real.exp (γ * s) with hq
  have hqd (s : ℝ) : HasDerivAt q 0 s := by
    have h1 := (hp s).sub_const Pst
    have h2 : HasDerivAt (fun u => Real.exp (γ * u)) (Real.exp (γ * s) * γ) s := by
      have := ((hasDerivAt_id s).const_mul γ).exp
      simpa [mul_comm] using this
    have h3 := h1.mul h2
    convert h3 using 1
    have : γu * (1 - p s) - γd * p s = γu - γ * p s := by rw [hγdef]; ring
    rw [this, ← hγPst]
    ring
  have hconst : q t = q 0 :=
    is_const_of_deriv_eq_zero (fun s => (hqd s).differentiableAt) (fun s => (hqd s).deriv) t 0
  simp only [hq, mul_zero, Real.exp_zero, mul_one] at hconst
  have hexp : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by
    rw [← Real.exp_add]; simp
  have : p t - Pst = (p 0 - Pst) * Real.exp (-γ * t) := by
    calc p t - Pst = (p t - Pst) * (Real.exp (γ * t) * Real.exp (-γ * t)) := by rw [hexp, mul_one]
      _ = (p 0 - Pst) * Real.exp (-γ * t) := by rw [← mul_assoc, hconst]
  linarith

/-- **Force autocorrelation of the two-state process and its time integral.** For the
conditional populations `pU` (start in `+`) and `pD` (start in `−`) of the rate equation with
`γ = γ₊ + γ₋ > 0` and `Π = γ₊/γ`, the stationary force autocorrelation is
`(Fp − Fm)² Π (1 − Π) e^{−γt}`, integrable on `(0, ∞)`, with integral
`(Fp − Fm)² Π (1 − Π)/γ`. -/
theorem twoState_force_correlation (γu γd Fp Fm : ℝ) (hγ : 0 < γu + γd) (pU pD : ℝ → ℝ)
    (hU : ∀ t, HasDerivAt pU (γu * (1 - pU t) - γd * pU t) t)
    (hD : ∀ t, HasDerivAt pD (γu * (1 - pD t) - γd * pD t) t)
    (hU0 : pU 0 = 1) (hD0 : pD 0 = 0) :
    (∀ t, sisyphusForceCorrelation Fp Fm (γu / (γu + γd)) pU pD t =
        (Fp - Fm) ^ 2 * (γu / (γu + γd)) * (1 - γu / (γu + γd)) *
          Real.exp (-(γu + γd) * t)) ∧
      IntegrableOn (sisyphusForceCorrelation Fp Fm (γu / (γu + γd)) pU pD) (Ioi 0) ∧
      ∫ t in Ioi 0, sisyphusForceCorrelation Fp Fm (γu / (γu + γd)) pU pD t =
        (Fp - Fm) ^ 2 * (γu / (γu + γd)) * (1 - γu / (γu + γd)) / (γu + γd) := by
  set γ := γu + γd with hγdef
  set Pst := γu / γ with hPst
  have hForm (t : ℝ) : sisyphusForceCorrelation Fp Fm Pst pU pD t =
      (Fp - Fm) ^ 2 * Pst * (1 - Pst) * Real.exp (-γ * t) := by
    have hpU := twoState_relaxation γu γd hγ pU hU t
    have hpD := twoState_relaxation γu γd hγ pD hD t
    rw [hU0] at hpU
    rw [hD0] at hpD
    unfold sisyphusForceCorrelation
    rw [hpU, hpD]
    ring
  have hfun : sisyphusForceCorrelation Fp Fm Pst pU pD =
      fun t => (Fp - Fm) ^ 2 * Pst * (1 - Pst) * Real.exp (-γ * t) := funext hForm
  have hneg : -γ < 0 := by linarith
  refine ⟨hForm, ?_, ?_⟩
  · rw [hfun]
    exact (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  · rw [hfun, integral_const_mul, integral_exp_mul_Ioi hneg 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp

/-- The AM-43 lin ⊥ lin light shifts and pumping rates as functions of the phase. -/
private theorem am39_shift_fun (ℏ Γ d Ω s : ℝ) (a b : ℝ → ℂ)
    (hκ : sisyphusKappa Γ (-d) Ω = s)
    (ha : ∀ θ, Complex.normSq (a θ) = (1 + Real.cos θ) / 2)
    (hb : ∀ θ, Complex.normSq (b θ) = (1 - Real.cos θ) / 2) :
    (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ)) =
        (fun φ => ℏ * (-d * s * (2 + Real.cos φ) / 3)) ∧
      (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ)) =
        (fun φ => ℏ * (-d * s * (2 - Real.cos φ) / 3)) := by
  constructor <;> funext φ
  · rw [(sisyphus_linperp_rates_shifts Γ (-d) Ω φ (a φ) (b φ) (ha φ) (hb φ)).2.2.2.1, hκ]
  · rw [(sisyphus_linperp_rates_shifts Γ (-d) Ω φ (a φ) (b φ) (ha φ) (hb φ)).2.2.2.2, hκ]

/-- The local force-fluctuation diffusion at phase `θ`. -/
private theorem am39_local_diffusion (ℏ k d Γ Ω s θ : ℝ) (hΓ : 0 < Γ) (hs : 0 < s)
    (hκ : sisyphusKappa Γ (-d) Ω = s) (a b : ℝ → ℂ)
    (ha : ∀ θ, Complex.normSq (a θ) = (1 + Real.cos θ) / 2)
    (hb : ∀ θ, Complex.normSq (b θ) = (1 - Real.cos θ) / 2) (pU pD : ℝ → ℝ)
    (hU : ∀ t, HasDerivAt pU (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pU t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pU t) t)
    (hD : ∀ t, HasDerivAt pD (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pD t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pD t) t)
    (hU0 : pU 0 = 1) (hD0 : pD 0 = 0) :
    ∫ t in Ioi 0, sisyphusForceCorrelation
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ)) θ)
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ)) θ)
        (sisyphusRateUp Γ (-d) Ω (a θ) /
          (sisyphusRateUp Γ (-d) Ω (a θ) + sisyphusRateDown Γ (-d) Ω (b θ)))
        pU pD t =
      2 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s * (1 - Real.cos θ ^ 2) ^ 2 := by
  obtain ⟨hUp, hDn, hSum, -, -⟩ :=
    sisyphus_linperp_rates_shifts Γ (-d) Ω θ (a θ) (b θ) (ha θ) (hb θ)
  rw [hκ] at hUp hDn hSum
  have hγ : 0 < sisyphusRateUp Γ (-d) Ω (a θ) + sisyphusRateDown Γ (-d) Ω (b θ) := by
    rw [hSum]; positivity
  have hInt := (twoState_force_correlation _ _
    (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ)) θ)
    (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ)) θ)
    hγ pU pD hU hD hU0 hD0).2.2
  rw [hInt]
  obtain ⟨hfU, hfD⟩ := am39_shift_fun ℏ Γ d Ω s a b hκ ha hb
  have hdU : deriv (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ)) θ =
      ℏ * (-d * s * (-Real.sin θ) / 3) := by
    rw [hfU]
    have h := (((Real.hasDerivAt_cos θ).const_add 2).const_mul (-d * s)).div_const 3
    exact ((h.const_mul ℏ).deriv).trans (by ring)
  have hdD : deriv (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ)) θ =
      ℏ * (-d * s * Real.sin θ / 3) := by
    rw [hfD]
    have h := (((Real.hasDerivAt_cos θ).const_sub 2).const_mul (-d * s)).div_const 3
    exact ((h.const_mul ℏ).deriv).trans (by ring)
  rw [hdU, hdD, hSum, hUp]
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  field_simp
  rw [show Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 from hsin] at *
  ring

/-- **The AM-39 diffusion from the AM-43 rate model.** With the AM-43 lin ⊥ lin pumping rates
and light shifts (`δ = −d`, saturation `κ = s`, σ± intensities `(1 ± cos θ)/2`) and the forces
`F± = −2k ∂_θ(ℏ U±)`, let `pU θ` and `pD θ` solve the two-state rate equation at phase `θ` from
`+` and from `−`. The time integral of the stationary force autocorrelation, averaged over the
four AM-39 phases `θ_j = jπ/4`, is the AM-39 diffusion coefficient `sisyphusDiffusion`. -/
theorem sisyphus_diffusion_from_rate_model (ℏ k d Γ Ω s : ℝ) (hΓ : 0 < Γ) (hs : 0 < s)
    (hκ : sisyphusKappa Γ (-d) Ω = s) (a b : ℝ → ℂ)
    (ha : ∀ θ, Complex.normSq (a θ) = (1 + Real.cos θ) / 2)
    (hb : ∀ θ, Complex.normSq (b θ) = (1 - Real.cos θ) / 2) (pU pD : ℝ → ℝ → ℝ)
    (hU : ∀ θ t, HasDerivAt (pU θ) (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pU θ t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pU θ t) t)
    (hD : ∀ θ t, HasDerivAt (pD θ) (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pD θ t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pD θ t) t)
    (hU0 : ∀ θ, pU θ 0 = 1) (hD0 : ∀ θ, pD θ 0 = 0) :
    (∑ j : Fin 4, ∫ t in Ioi 0, sisyphusForceCorrelation
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ))
          (((j : ℕ) : ℝ) * π / 4))
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ))
          (((j : ℕ) : ℝ) * π / 4))
        (sisyphusRateUp Γ (-d) Ω (a (((j : ℕ) : ℝ) * π / 4)) /
          (sisyphusRateUp Γ (-d) Ω (a (((j : ℕ) : ℝ) * π / 4)) +
            sisyphusRateDown Γ (-d) Ω (b (((j : ℕ) : ℝ) * π / 4))))
        (pU (((j : ℕ) : ℝ) * π / 4)) (pD (((j : ℕ) : ℝ) * π / 4)) t) / 4 =
      sisyphusDiffusion ℏ k d Γ s := by
  have hLoc (θ : ℝ) := am39_local_diffusion ℏ k d Γ Ω s θ hΓ hs hκ a b ha hb (pU θ) (pD θ)
    (hU θ) (hD θ) (hU0 θ) (hD0 θ)
  simp only [hLoc]
  have c0 : Real.cos ((0 : ℕ) * π / 4) = 1 := by simp
  have c1 : Real.cos ((1 : ℕ) * π / 4) = √2 / 2 := by
    rw [Nat.cast_one, one_mul, Real.cos_pi_div_four]
  have c2 : Real.cos ((2 : ℕ) * π / 4) = 0 := by
    rw [show ((2 : ℕ) : ℝ) * π / 4 = π / 2 by push_cast; ring, Real.cos_pi_div_two]
  have c3 : Real.cos ((3 : ℕ) * π / 4) = -(√2 / 2) := by
    rw [show ((3 : ℕ) : ℝ) * π / 4 = π - π / 4 by push_cast; ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e3, c0, c1, c2, c3]
  simp only [sisyphusDiffusion, sisyphusPhase, Fin.sum_univ_four]
  simp
  have hh : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [hh]
  ring

end Coelestis.AMOPhysics
