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
  sorry

/-- Global gauge fixing is insufficient for a nonzero zero-sum component
shift that commutes with the reference Hamiltonian. -/
theorem td_component_gauge_not_unit {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (H : Matrix C C ℝ) (n : V → C → ℝ) (ψ : (C → ℝ) × (C → ℝ)) (w : V → ℝ)
    (hw : w ≠ 0) (hSum : ∑ j, w j = 0) (hComm : Commute H (∑ j, w j • Nmat n j)) :
    ¬ IsUnit (kJ H n ψ) := by
  sorry

end Coelestis.DFT
