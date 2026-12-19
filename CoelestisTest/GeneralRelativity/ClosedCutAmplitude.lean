import QuantGrav.Diamond.ClosedCuts
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! GR-38.3 on the identity on a one-dimensional Hilbert space. -/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity.ClosedCutTest

open QuantGrav

private theorem identity_lower (x : ℂ) :
    1 * ‖x‖ ^ 2 ≤ ‖(1 : ℂ →L[ℂ] ℂ) x‖ ^ 2 := by simp

/-- A rank-one cut with uniform margin 1 has amplitude −1 and saturates the rank bound. -/
example :
    let e : Fin 1 → ℂ := fun _ => 1
    Orthonormal ℂ e ∧
      (∑ i, ‖(1 : ℂ →L[ℂ] ℂ) (e i)‖ ^ 2) * ((0 : ℝ) - 2 / 2) = -1 ∧
      (∑ i, ‖(1 : ℂ →L[ℂ] ℂ) (e i)‖ ^ 2) * ((0 : ℝ) - 2 / 2) ≤ -(1 * 1) * 1 := by
  have he : Orthonormal ℂ (fun _ : Fin 1 => (1 : ℂ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j]
    simp
  have hBound := cut_amplitude_le_neg_rank (1 : ℂ →L[ℂ] ℂ) (c := 1) (γ := 1)
    (δ := 2) (Δ := 0) zero_le_one identity_lower 1 _ he (by norm_num)
  exact ⟨he, by norm_num, by simpa only [Nat.cast_one] using hBound⟩

/-- In the finite model the premise conditioned on infinite dimension holds by implication. -/
example : FiniteDimensional ℂ ℂ :=
  finiteDimensional_of_cut_amplitude_bddBelow (1 : ℂ →L[ℂ] ℂ)
    (c := 1) (γ := 1) (δ := 2) (B := 1) one_pos one_pos identity_lower
    (fun hInfinite => (hInfinite (inferInstance : FiniteDimensional ℂ ℂ)).elim)

end Coelestis.GeneralRelativity.ClosedCutTest
