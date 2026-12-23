import Coelestis.CriticalPhenomena.IsingStripPressure

/-! CP-05 · At zero coupling and width one the spin sum doubles at every step. -/

open Matrix Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (h : ℕ) : isingTorusPartition 0 h 0 = (2 : ℝ) ^ (h + 1) := by
  simp [isingTorusPartition, Fintype.card_fun]

example : Tendsto (fun h : ℕ => Real.log (isingTorusPartition 0 h 0) / ((h : ℝ) + 1))
    atTop (𝓝 (Real.log 2)) := by
  have he : isingTorusTransfer 0 0 *ᵥ (fun _ => (1 : ℝ)) = (2 : ℝ) • (fun _ => (1 : ℝ)) := by
    funext i
    simp [Matrix.mulVec, dotProduct, isingTorusTransfer, Fintype.card_fun]
  simpa using isingStrip_pressure 0 0 2 (fun _ => 1) (by norm_num) (fun _ => one_pos) he

/-- Width one at coupling K: the self-bond contributes 1 and the vertical bond ±1,
so the transfer matrix is [[e^{2K}, 1], [1, e^{2K}]] with Perron vector (1, 1) and
eigenvalue e^{2K} + 1. -/
private theorem widthOne_eigen (K : ℝ) :
    isingTorusTransfer 0 K *ᵥ (fun _ => (1 : ℝ)) =
      (Real.exp (2 * K) + 1) • (fun _ => (1 : ℝ)) := by
  have hSelf : ∀ x : Fin 1, (Fin.lastCases 0 Fin.succ x : Fin 1) = x :=
    fun _ => Subsingleton.elim _ _
  funext a
  simp only [Matrix.mulVec, dotProduct, mul_one, isingTorusTransfer, Fin.sum_univ_one,
    hSelf, Pi.smul_apply, smul_eq_mul]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp only [Fintype.sum_bool, Equiv.funUnique_symm_apply, uniqueElim_const]
  cases ha : a 0 <;>
    simp [ha, CondensedMatter.IsingModel.spin] <;> ring_nf

/-- Known answer at nonzero coupling K = 1: the width-one pressure is log(e² + 1). -/
example : Tendsto (fun h : ℕ => Real.log (isingTorusPartition 0 h 1) / ((h : ℝ) + 1))
    atTop (𝓝 (Real.log (Real.exp 2 + 1))) := by
  have h := isingStrip_pressure 0 1 (Real.exp (2 * 1) + 1) (fun _ => 1) (by positivity)
    (fun _ => one_pos) (widthOne_eigen 1)
  simpa using h

end Coelestis.CriticalPhenomena
