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


/-- Non-scalar-unit data: `C = 2 · id` on `ℂ²` (so `c = 4`), the standard rank-two orthonormal
cut, `γ = 1`, `δ = 4`, margin `Δ = 1 = δ/2 − γ`. Known answer: the partial trace is
`‖2e₀‖² + ‖2e₁‖² = 8`, and the bound `8 · (1 − 2) ≤ −(4·1)·2` is saturated. -/
example :
    let C := (2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i => EuclideanSpace.basisFun (Fin 2) ℂ i
    (∑ i, ‖C (e i)‖ ^ 2) = 8 ∧
      (∑ i, ‖C (e i)‖ ^ 2) * ((1 : ℝ) - 4 / 2) ≤ -(4 * 1) * ((2 : ℕ) : ℝ) := by
  intro C e
  have he : Orthonormal ℂ e := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have hCv : ∀ v, ‖C v‖ = 2 * ‖v‖ := by
    intro v
    simp [C, norm_smul]
  have hlow : ∀ v, (4 : ℝ) * ‖v‖ ^ 2 ≤ ‖C v‖ ^ 2 := by
    intro v
    rw [hCv]
    nlinarith [sq_nonneg ‖v‖]
  have hnorm : ∀ i, ‖C (e i)‖ = 2 := by
    intro i
    rw [hCv, he.1 i, mul_one]
  refine ⟨?_, cut_amplitude_le_neg_rank C (by norm_num) hlow 2 e he (by norm_num)⟩
  simp only [hnorm, Fin.sum_univ_two]
  norm_num

end Coelestis.GeneralRelativity.ClosedCutTest
