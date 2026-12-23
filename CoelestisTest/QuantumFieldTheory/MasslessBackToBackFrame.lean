import Coelestis.QuantumFieldTheory.MasslessBackToBackFrame

/-! QF-22 supplement · the back-to-back photon pair `p = (1, 1)`, `q = (1, -1)`
in `1 + 1` dimensions. -/

set_option autoImplicit false

open Lorentz.Vector

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

/-- Right-moving null momentum `(1, 1)`. -/
noncomputable def b2bP : Lorentz.Vector 1 := fun _ => 1

/-- Left-moving null momentum `(1, -1)`. -/
noncomputable def b2bQ : Lorentz.Vector 1 := Sum.elim (fun _ => 1) (fun _ => -1)

theorem b2bP_null : ⟪b2bP, b2bP⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord]
  norm_num [b2bP, Fin.sum_univ_one]

theorem b2bQ_null : ⟪b2bQ, b2bQ⟫ₘ = 0 := by
  rw [minkowskiProduct_toCoord]
  norm_num [b2bQ, Fin.sum_univ_one]

/-- Known answer: `⟪p, q⟫ₘ = 1 · 1 - 1 · (-1) = 2`. -/
theorem b2bP_b2bQ : ⟪b2bP, b2bQ⟫ₘ = 2 := by
  rw [minkowskiProduct_toCoord]
  norm_num [b2bP, b2bQ, Fin.sum_univ_one]

theorem b2bP_future : 0 < b2bP.timeComponent := by
  norm_num [Lorentz.Vector.timeComponent, b2bP]

theorem b2bQ_future : 0 < b2bQ.timeComponent := by
  norm_num [Lorentz.Vector.timeComponent, b2bQ]

/-- Known answer: the pair's invariant mass is `M = √(2 · 2) = 2`. -/
theorem b2b_pair_mass : Real.sqrt (2 * ⟪b2bP, b2bQ⟫ₘ) = 2 := by
  rw [b2bP_b2bQ, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Witness: the hypotheses hold together, giving a positive mass and a
future unit time axis. -/
example : 0 < Real.sqrt (2 * ⟪b2bP, b2bQ⟫ₘ) ∧
    0 < ((Real.sqrt (2 * ⟪b2bP, b2bQ⟫ₘ))⁻¹ • (b2bP + b2bQ)).timeComponent := by
  have h := massless_back_to_back_axes b2bP b2bQ b2bP_null b2bQ_null
    b2bP_future b2bQ_future (by rw [b2bP_b2bQ]; norm_num)
  dsimp only at h
  exact ⟨h.1, h.2.1⟩

/-- Known answer: the normalized total momentum is the rest-frame axis
`T = (1, 0)`; its spatial component vanishes and its time component is one. -/
example : ((Real.sqrt (2 * ⟪b2bP, b2bQ⟫ₘ))⁻¹ • (b2bP + b2bQ)) (Sum.inr 0) = 0 ∧
    ((Real.sqrt (2 * ⟪b2bP, b2bQ⟫ₘ))⁻¹ • (b2bP + b2bQ)) (Sum.inl 0) = 1 := by
  rw [b2b_pair_mass]
  constructor
  · norm_num [b2bP, b2bQ]
  · norm_num [b2bP, b2bQ]

/-- Witness for the rotation statement: the identity fixes the axes returned
by the first theorem, hence both momenta. -/
example : (LinearMap.id : Lorentz.Vector 1 →ₗ[ℝ] Lorentz.Vector 1) b2bP = b2bP ∧
    (LinearMap.id : Lorentz.Vector 1 →ₗ[ℝ] Lorentz.Vector 1) b2bQ = b2bQ := by
  have h := massless_back_to_back_axes b2bP b2bQ b2bP_null b2bQ_null
    b2bP_future b2bQ_future (by rw [b2bP_b2bQ]; norm_num)
  dsimp only at h
  exact massless_back_to_back_rotation_fixes b2bP b2bQ _ _ _ LinearMap.id
    h.2.2.2.2.2.1 h.2.2.2.2.2.2 rfl rfl

end CoelestisTest.QuantumFieldTheory
