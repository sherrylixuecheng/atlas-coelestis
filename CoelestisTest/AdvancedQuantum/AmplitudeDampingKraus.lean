import Coelestis.AdvancedQuantum.AmplitudeDampingKraus

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix

example : CSD.LF6.dampingChannel 2 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  exact CSD.LF6.dampingChannel_zero _ _

-- The excited-state population transferred to |0⟩ is 1 − exp(−γt), read off the Kraus form.
private lemma excited_transfer (γ t : ℝ) (hRateTime : 0 ≤ γ * t) :
    CSD.LF6.dampingChannel γ t (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      ((1 - Real.exp (-(γ * t)) : ℝ) : ℂ) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  let K₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (Real.exp (-(γ * t) / 2) : ℂ)]
  let K₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![0, (Real.sqrt (1 - Real.exp (-(γ * t))) : ℂ); 0, 0]
  have h : CSD.LF6.dampingChannel γ t ρ = K₀ * ρ * K₀ᴴ + K₁ * ρ * K₁ᴴ :=
    (amplitude_damping_has_kraus γ t hRateTime).1 ρ
  have hSq : (Real.sqrt (1 - Real.exp (-(γ * t))) : ℂ) ^ 2 =
      ((1 - Real.exp (-(γ * t)) : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hRateTime)))
  change CSD.LF6.dampingChannel γ t ρ 0 0 = _
  rw [h]
  simp [K₀, K₁, ρ, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ← pow_two, hSq]

/-- Known answer through the Kraus theorem at `γ = log 2`, `t = 1`: half of the excited
population has decayed, `1 - exp(-log 2) = 1/2`. -/
example :
    CSD.LF6.dampingChannel (Real.log 2) 1 (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      1 / 2 := by
  rw [excited_transfer _ _ (by rw [mul_one]; exact Real.log_nonneg (by norm_num)),
    mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

end Coelestis.AdvancedQuantum
