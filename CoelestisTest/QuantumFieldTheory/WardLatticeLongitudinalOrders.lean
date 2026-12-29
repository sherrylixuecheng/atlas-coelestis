import Coelestis.QuantumFieldTheory.WardLatticeLongitudinalOrders

/-!
# QF-33 · Third and fourth longitudinal derivatives

Use a nonsingular two-site hopping matrix with a nonzero off-diagonal
entry and one spectator configuration of weight one.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.QuantumFieldTheory

private def hopOrder : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 1]

private theorem hopOrder_det : hopOrder.det = 1 := by
  simp [hopOrder, Matrix.det_fin_two_of]

private theorem hopOrder_full_inv :
    (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hopOrder) (fun _ _ => 0))⁻¹ =
      hopOrder := by
  have hPeierls : wardPeierls hopOrder (fun _ _ => 0) = hopOrder := by
    ext i j
    simp [wardPeierls]
  have hFull : wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hopOrder)
      (fun _ _ => 0) = hopOrder⁻¹ := by
    simp [wardFullPropagator, hPeierls, hopOrder_det]
  rw [hFull, Matrix.nonsing_inv_nonsing_inv hopOrder (by rw [hopOrder_det]; exact isUnit_one)]

example :
    let α : Fin 2 → ℝ := ![1, 0]
    iteratedDeriv 3
      (fun s : ℝ => (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hopOrder)
        (fun k l => 0 + s * (α k - α l)))⁻¹ 0 1) 0 = -2 * Complex.I := by
  intro α
  rw [ward_full_longitudinal_iterated_entry (fun _ : Unit => (1 : ℂ))
    (fun _ => hopOrder) (fun _ _ => 0) α 0 1 3 0]
  simp only [zero_mul, add_zero, hopOrder_full_inv]
  have hγ : Complex.I * ((α 0 : ℂ) - (α 1 : ℂ)) = Complex.I := by norm_num [α]
  rw [hγ, show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  norm_num [hopOrder] <;> ring

example :
    let α : Fin 2 → ℝ := ![1, 0]
    iteratedDeriv 4
      (fun s : ℝ => (wardFullPropagator (fun _ : Unit => (1 : ℂ)) (fun _ => hopOrder)
        (fun k l => 0 + s * (α k - α l)))⁻¹ 0 0) 0 = 0 := by
  intro α
  rw [ward_full_longitudinal_iterated_entry (fun _ : Unit => (1 : ℂ))
    (fun _ => hopOrder) (fun _ _ => 0) α 0 0 4 0]
  simp

end Coelestis.QuantumFieldTheory
