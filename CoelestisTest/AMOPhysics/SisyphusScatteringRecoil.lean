import Coelestis.AMOPhysics.SisyphusScatteringRecoil

/-!
Tests for `Coelestis.AMOPhysics.SisyphusScatteringRecoil` (AM-23).

* A non-vacuity witness: explicit coherences and excited matrices that satisfy the AM-43
  steady-state hypotheses `hCoh` and `hExc` at every phase, for `ℏ = k = d = Γ = Ω = 1`, `s = 1/5`.
* Known answers: the phase-averaged scattering rate is `5Γs/6 = 1/6`, and the derived threshold
  places this point below the Doppler energy `ℏΓ/2`.
* Known answer of the local formula: a σ⁺-only atom (`|a|² = 1`, `|b|² = 0`) in `m = +1/2`
  scatters at `Γκ`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex Real

/-- σ± amplitudes with intensities `(1 ± cos θ)/2`. -/
private noncomputable def wa (θ : ℝ) : ℂ := ((Real.sqrt ((1 + Real.cos θ) / 2) : ℝ) : ℂ)
private noncomputable def wb (θ : ℝ) : ℂ := ((Real.sqrt ((1 - Real.cos θ) / 2) : ℝ) : ℂ)

private lemma wa_normSq (θ : ℝ) : normSq (wa θ) = (1 + Real.cos θ) / 2 := by
  rw [wa, normSq_ofReal, Real.mul_self_sqrt]
  linarith [Real.neg_one_le_cos θ]

private lemma wb_normSq (θ : ℝ) : normSq (wb θ) = (1 - Real.cos θ) / 2 := by
  rw [wb, normSq_ofReal, Real.mul_self_sqrt]
  linarith [Real.cos_le_one θ]

/-- The stationary ground matrix at phase `θ` for `δ = −1`, `Γ = Ω = 1`. -/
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

/-- Witness and known answers: the hypotheses hold together and the phase-averaged scattering
rate is `5Γs/6 = 1/6`; the energy `D/A` lies below `ℏΓ/2 = 1/2`. -/
example :
    (∑ j : Fin 4, (1 : ℝ) * (trace (wee (((j : ℕ) : ℝ) * π / 4))).re) / 4 = 1 / 6 ∧
    (sisyphusDiffusion 1 1 1 1 (1 / 5) +
        (∑ j : Fin 4, (1 : ℝ) * (trace (wee (((j : ℕ) : ℝ) * π / 4))).re) / 4 *
          isotropicAxialRecoilMoment (1 * 1) 2 / 2) /
        sisyphusFriction 1 1 1 1 (1 / 5) < 1 * 1 / 2 := by
  have h := sisyphus_recoil_threshold_from_rate_model 1 1 1 1 1 (1 / 5)
    one_pos one_pos one_pos one_pos (by norm_num) w_kappa wa wb wa_normSq wb_normSq weg wee
    (fun θ => by
      unfold weg wρ
      rw [smul_smul, ← mul_assoc, show ((-(1 : ℝ) : ℝ) : ℂ) + I * (((1 : ℝ) : ℂ) / 2) = wc from rfl,
        mul_inv_cancel₀ wc_ne, one_mul])
    (fun θ => by
      unfold wee
      rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul])
  simp only at h
  obtain ⟨hR, -, hThr⟩ := h
  refine ⟨by rw [hR]; norm_num, hThr.2 (by norm_num)⟩

/-- Known answer of the local rate: a σ⁺-only field acting on `m = +1/2` scatters at `Γ κ`
(the stretched `+1/2 → +3/2` transition has unit Clebsch–Gordan coefficient). -/
example (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (ρeg : Matrix (Fin 4) (Fin 2) ℂ)
    (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg =
      (Ω / 2 : ℂ) • (sisyphusCoupling 1 0 * diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)]))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling 1 0 * ρegᴴ - ρeg * (sisyphusCoupling 1 0)ᴴ)) :
    (Γ : ℂ) * trace ρee = ((Γ * sisyphusKappa Γ δ Ω : ℝ) : ℂ) := by
  rw [sisyphus_scattering_rate Γ δ Ω hΓ 1 0 1 0 ρeg ρee hCoh hExc]
  norm_num

end Coelestis.AMOPhysics
