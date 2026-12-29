import Coelestis.AMOPhysics.SisyphusGreenKuboThreshold

/-!
Tests for `Coelestis.AMOPhysics.SisyphusGreenKuboThreshold` (AM-23).

* Non-vacuity: at `ℏ = k = d = Γ = Ω = 1` (so `κ = s = 1/5`) explicit coherences and excited
  matrices satisfy the AM-43 hypotheses `hCoh`, `hExc` at every phase, and the explicit relaxing
  solutions of the two-state rate equation started in `+` and in `−` satisfy `hU`, `hD`, `hU0`,
  `hD0`. All hypotheses therefore hold together.
* Known answer: there `D/A = d s/4 + 5Γ² s/(108 d) = 1/20 + 1/108 = 8/135`
  (dipole diffusion `3/20`, recoil `(1/6)(1/3)/2 = 1/36`, friction `3`), below `ℏΓ/2 = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.AM23GreenKuboTest

open Matrix Complex Real MeasureTheory Set

private noncomputable def wa (θ : ℝ) : ℂ := ((Real.sqrt ((1 + Real.cos θ) / 2) : ℝ) : ℂ)
private noncomputable def wb (θ : ℝ) : ℂ := ((Real.sqrt ((1 - Real.cos θ) / 2) : ℝ) : ℂ)

private lemma wa_normSq (θ : ℝ) : normSq (wa θ) = (1 + Real.cos θ) / 2 := by
  rw [wa, normSq_ofReal, Real.mul_self_sqrt]
  linarith [Real.neg_one_le_cos θ]

private lemma wb_normSq (θ : ℝ) : normSq (wb θ) = (1 - Real.cos θ) / 2 := by
  rw [wb, normSq_ofReal, Real.mul_self_sqrt]
  linarith [Real.cos_le_one θ]

private noncomputable def wρ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![((sisyphusRateUp 1 (-1) 1 (wa θ) /
      (sisyphusRateUp 1 (-1) 1 (wa θ) + sisyphusRateDown 1 (-1) 1 (wb θ)) : ℝ) : ℂ),
    ((sisyphusRateDown 1 (-1) 1 (wb θ) /
      (sisyphusRateUp 1 (-1) 1 (wa θ) + sisyphusRateDown 1 (-1) 1 (wb θ)) : ℝ) : ℂ)]

private noncomputable def wc : ℂ := ((-(1 : ℝ) : ℝ) : ℂ) + I * (((1 : ℝ) : ℂ) / 2)

private lemma wc_ne : wc ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [wc] at this

private noncomputable def weg (θ : ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  (wc⁻¹ * (((1 : ℝ) : ℂ) / 2)) • (sisyphusCoupling (wa θ) (wb θ) * wρ θ)

private noncomputable def wee (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℝ) : ℂ)⁻¹ • (-(I * (((1 : ℝ) : ℂ) / 2)) •
    (sisyphusCoupling (wa θ) (wb θ) * (weg θ)ᴴ - weg θ * (sisyphusCoupling (wa θ) (wb θ))ᴴ))

private lemma w_kappa : sisyphusKappa 1 (-1) 1 = 1 / 5 := by
  norm_num [sisyphusKappa]

/-- The explicit relaxing solution of the two-state rate equation. -/
private noncomputable def relaxSol (γu γd p0 : ℝ) (t : ℝ) : ℝ :=
  γu / (γu + γd) + (p0 - γu / (γu + γd)) * Real.exp (-(γu + γd) * t)

private theorem relaxSol_hasDerivAt (γu γd p0 : ℝ) (hγ : γu + γd ≠ 0) (t : ℝ) :
    HasDerivAt (relaxSol γu γd p0)
      (γu * (1 - relaxSol γu γd p0 t) - γd * relaxSol γu γd p0 t) t := by
  have h := (((hasDerivAt_id t).const_mul (-(γu + γd))).exp.const_mul
    (p0 - γu / (γu + γd))).const_add (γu / (γu + γd))
  convert h using 1
  · funext s; simp [relaxSol]
  · simp only [relaxSol, id]
    field_simp
    ring

private theorem relaxSol_zero (γu γd p0 : ℝ) : relaxSol γu γd p0 0 = p0 := by
  simp [relaxSol]

private theorem rate_sum_ne (θ : ℝ) :
    sisyphusRateUp 1 (-1) 1 (wa θ) + sisyphusRateDown 1 (-1) 1 (wb θ) ≠ 0 := by
  rw [(sisyphus_linperp_rates_shifts 1 (-1) 1 θ (wa θ) (wb θ) (wa_normSq θ)
    (wb_normSq θ)).2.2.1, w_kappa]
  norm_num

private noncomputable def popUp (θ : ℝ) : ℝ → ℝ :=
  relaxSol (sisyphusRateUp 1 (-1) 1 (wa θ)) (sisyphusRateDown 1 (-1) 1 (wb θ)) 1
private noncomputable def popDn (θ : ℝ) : ℝ → ℝ :=
  relaxSol (sisyphusRateUp 1 (-1) 1 (wa θ)) (sisyphusRateDown 1 (-1) 1 (wb θ)) 0

/-- Witness and known answer: all hypotheses hold at `ℏ = k = d = Γ = Ω = 1`, `s = 1/5`;
then `D/A = 8/135 < 1/2`. -/
example : (((∑ j : Fin 4, ∫ t in Ioi 0, sisyphusForceCorrelation
        (-(2 * 1) * deriv (fun φ => 1 * sisyphusShiftUp 1 (-1) 1 (wa φ) (wb φ))
          (((j : ℕ) : ℝ) * π / 4))
        (-(2 * 1) * deriv (fun φ => 1 * sisyphusShiftDown 1 (-1) 1 (wa φ) (wb φ))
          (((j : ℕ) : ℝ) * π / 4))
        (sisyphusRateUp 1 (-1) 1 (wa (((j : ℕ) : ℝ) * π / 4)) /
          (sisyphusRateUp 1 (-1) 1 (wa (((j : ℕ) : ℝ) * π / 4)) +
            sisyphusRateDown 1 (-1) 1 (wb (((j : ℕ) : ℝ) * π / 4))))
        (popUp (((j : ℕ) : ℝ) * π / 4)) (popDn (((j : ℕ) : ℝ) * π / 4)) t) / 4 +
      (∑ j : Fin 4, (1 : ℝ) * (trace (wee (((j : ℕ) : ℝ) * π / 4))).re) / 4 *
        isotropicAxialRecoilMoment (1 * 1) 2 / 2) /
      (-deriv (am39MeanForce 1 1 1 1 (1 / 5)) 0) = 8 / 135) ∧
    (((∑ j : Fin 4, ∫ t in Ioi 0, sisyphusForceCorrelation
        (-(2 * 1) * deriv (fun φ => 1 * sisyphusShiftUp 1 (-1) 1 (wa φ) (wb φ))
          (((j : ℕ) : ℝ) * π / 4))
        (-(2 * 1) * deriv (fun φ => 1 * sisyphusShiftDown 1 (-1) 1 (wa φ) (wb φ))
          (((j : ℕ) : ℝ) * π / 4))
        (sisyphusRateUp 1 (-1) 1 (wa (((j : ℕ) : ℝ) * π / 4)) /
          (sisyphusRateUp 1 (-1) 1 (wa (((j : ℕ) : ℝ) * π / 4)) +
            sisyphusRateDown 1 (-1) 1 (wb (((j : ℕ) : ℝ) * π / 4))))
        (popUp (((j : ℕ) : ℝ) * π / 4)) (popDn (((j : ℕ) : ℝ) * π / 4)) t) / 4 +
      (∑ j : Fin 4, (1 : ℝ) * (trace (wee (((j : ℕ) : ℝ) * π / 4))).re) / 4 *
        isotropicAxialRecoilMoment (1 * 1) 2 / 2) /
      (-deriv (am39MeanForce 1 1 1 1 (1 / 5)) 0) < 1 * 1 / 2) := by
  have h := sisyphus_recoil_threshold_green_kubo 1 1 1 1 1 (1 / 5)
    one_pos one_pos one_pos one_pos (by norm_num) w_kappa wa wb wa_normSq wb_normSq weg wee
    (fun θ => by
      unfold weg wρ
      rw [smul_smul, ← mul_assoc, show ((-(1 : ℝ) : ℝ) : ℂ) + I * (((1 : ℝ) : ℂ) / 2) = wc from rfl,
        mul_inv_cancel₀ wc_ne, one_mul])
    (fun θ => by
      unfold wee
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul])
    popUp popDn
    (fun θ t => relaxSol_hasDerivAt _ _ 1 (rate_sum_ne θ) t)
    (fun θ t => relaxSol_hasDerivAt _ _ 0 (rate_sum_ne θ) t)
    (fun θ => relaxSol_zero _ _ 1) (fun θ => relaxSol_zero _ _ 0)
  simp only at h
  obtain ⟨hEq, hThr⟩ := h
  exact ⟨by rw [hEq]; norm_num, hThr.2 (by norm_num)⟩

end Coelestis.AMOPhysics.AM23GreenKuboTest
