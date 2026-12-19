import DFT.Lattice.TDDFT.Existence
import Mathlib.Tactic.Ring

/-!
# DF-34 · Componentwise gauge obstruction in lattice force balance

The diagonal occupation operator built from a potential shift commutes
with the reference Hamiltonian whenever that shift is constant on its
uncoupled configuration blocks. Its force-balance contribution then
vanishes in every state. A nonzero zero-sum shift survives the global
gauge fix, so the force-balance matrix is still singular.
-/
namespace Coelestis.DFT

open DFT.Lattice.TDDFT Matrix Finset

/-- Any diagonal occupation shift that commutes with the hopping
Hamiltonian is in the force-balance null space. -/
theorem td_component_gauge_kernel {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V]
    (H : Matrix C C ℝ) (n : V → C → ℝ) (ψ : (C → ℝ) × (C → ℝ)) (w : V → ℝ)
    (hComm : Commute H (∑ j, w j • Nmat n j)) :
    kfb H n ψ *ᵥ w = 0 := by
  let G : Matrix C C ℝ := ∑ j, w j • Nmat n j
  funext i
  let O := Nmat n i
  have hNO : Commute O G := by
    change O * G = G * O
    simp only [G, mul_sum, sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    apply sum_congr rfl
    intro j hj
    simp [O, Nmat, diagonal_mul_diagonal, mul_comm]
  have hmat : (∑ j, w j • (H * O * Nmat n j - Nmat n j * H * O)) = 0 := by
    have hl : (∑ j, w j • (H * O * Nmat n j)) = H * O * G := by
      simp only [G, mul_sum, Matrix.mul_smul]
    have hr : (∑ j, w j • (Nmat n j * H * O)) = G * H * O := by
      simp only [G, sum_mul, Matrix.smul_mul]
    simp_rw [smul_sub]
    rw [sum_sub_distrib, hl, hr, Matrix.mul_assoc H O G, hNO.eq, ← Matrix.mul_assoc,
      hComm.eq, sub_self]
  calc
    (kfb H n ψ *ᵥ w) i =
        -2 * ∑ j, Qf (w j • (H * O * Nmat n j - Nmat n j * H * O)) ψ := by
      simp only [mulVec, dotProduct, kfb, Qf_smul, O, mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ = 0 := by rw [← Qf_sum, hmat, Qf_zero, mul_zero]

/-- Global gauge fixing is insufficient for a nonzero zero-sum component
shift that commutes with the reference Hamiltonian. -/
theorem td_component_gauge_not_unit {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (H : Matrix C C ℝ) (n : V → C → ℝ) (ψ : (C → ℝ) × (C → ℝ)) (w : V → ℝ)
    (hw : w ≠ 0) (hSum : ∑ j, w j = 0) (hComm : Commute H (∑ j, w j • Nmat n j)) :
    ¬ IsUnit (kJ H n ψ) := by
  intro hUnit
  apply hw
  apply (mulVec_injective_iff_isUnit.mpr hUnit)
  rw [kJ, add_mulVec, td_component_gauge_kernel H n ψ w hComm, onesM_mulVec,
    hSum, zero_add, mulVec_zero]
  rfl

end Coelestis.DFT
