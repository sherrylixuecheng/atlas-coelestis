import CsdLean4.LF6.AmplitudeDamping
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Kraus operators of the qubit amplitude-damping map (QA-36)

For non-negative elapsed decay, the imported qubit map admits two explicit
Kraus operators, with probability transferred into the ground level. Their
adjoint products sum to identity. This supplies the operator-sum structure
underlying complete positivity for the given map.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix

/-- The imported formula is the two-Kraus amplitude-damping map with a normalized operator sum. -/
theorem amplitude_damping_has_kraus (γ t : ℝ) (hRateTime : 0 ≤ γ * t) :
    let e := Real.exp (-(γ * t) / 2)
    let s := Real.sqrt (1 - Real.exp (-(γ * t)))
    let K₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, (e : ℂ)]
    let K₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, (s : ℂ); 0, 0]
    (∀ ρ, CSD.LF6.dampingChannel γ t ρ = K₀ * ρ * K₀ᴴ + K₁ * ρ * K₁ᴴ) ∧
      K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1 := by
  let e := Real.exp (-(γ * t) / 2)
  let s := Real.sqrt (1 - Real.exp (-(γ * t)))
  have hExp : e ^ 2 = Real.exp (-(γ * t)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hSqrt : s ^ 2 = 1 - Real.exp (-(γ * t)) := Real.sq_sqrt
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hRateTime)))
  have hExpC : (e : ℂ) ^ 2 = Real.exp (-(γ * t)) := by exact_mod_cast hExp
  have hSqrtC : (s : ℂ) ^ 2 = 1 - Real.exp (-(γ * t)) := by exact_mod_cast hSqrt
  have hHalf : (Real.exp (-(γ * t) / 2) : ℂ) = e := rfl
  dsimp only
  change (∀ ρ, CSD.LF6.dampingChannel γ t ρ =
    (!![1, 0; 0, (e : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) * ρ * (!![1, 0; 0, (e : ℂ)])ᴴ +
    (!![0, (s : ℂ); 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * ρ * (!![0, (s : ℂ); 0, 0])ᴴ) ∧
    (!![1, 0; 0, (e : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![1, 0; 0, (e : ℂ)] +
    (!![0, (s : ℂ); 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, (s : ℂ); 0, 0] = 1
  constructor
  · intro ρ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      simp [hHalf, -Complex.ofReal_exp]
    all_goals
      try rw [← hSqrtC]
      try rw [← hExpC]
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ← sq, hExpC, hSqrtC]

end Coelestis.AdvancedQuantum
