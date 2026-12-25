import Coelestis.QuantumInformation.BellToSchmidtLOCC

/-! Tests for `BellToSchmidtLOCC` (QI-104).

Interior target `q = 1/4`: the Kraus amplitudes are `a = √(1/4) = 1/2` and
`b = √(3/4) = √3/2` (known answers), so `K₀ = diag(1/2, √3/2)` and `K₁ = diag(√3/2, 1/2)` are not
projectors. Witness: at this `q` the theorem gives Kraus completeness, the basis-flip correction
`X (K₁ Ψ) Xᵀ = K₀ Ψ` of the second branch, and `a² + b² = 1`. -/

open Coelestis.QuantumInformation

open Matrix

/-- Known answer: `√(1/4) = 1/2`. -/
private lemma bs_a : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: `√(1 - 1/4) = √3/2`. -/
private lemma bs_b : Real.sqrt (1 - 1 / 4 : ℝ) = Real.sqrt 3 / 2 := by
  rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Witness: Kraus completeness at the interior parameter. -/
example :
    (!![1 / 2, 0; 0, Real.sqrt 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ *
        !![1 / 2, 0; 0, Real.sqrt 3 / 2] +
      (!![Real.sqrt 3 / 2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)ᴴ *
        !![Real.sqrt 3 / 2, 0; 0, 1 / 2] = 1 := by
  have h := (bell_to_schmidt_two_outcomes (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).1
  simp only [bs_a, bs_b] at h
  exact h

/-- Witness: the corrected second branch equals the first branch at the interior parameter. -/
example :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
        ((!![Real.sqrt 3 / 2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *
          ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      (!![1 / 2, 0; 0, Real.sqrt 3 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *
        ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h := (bell_to_schmidt_two_outcomes (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2.1
  simp only [bs_a, bs_b] at h
  exact h

/-- Witness: the Schmidt weights `1/4` and `3/4` sum to one. -/
example : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have h := (bell_to_schmidt_two_outcomes (q := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2.2
  simp only [bs_a, bs_b] at h
  exact h
