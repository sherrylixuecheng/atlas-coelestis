import Coelestis.AMOPhysics.PauliBohrLevelIrreducible

/-! AM-03 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.AMOPhysics.PauliBohrLevelIrreducibleTest

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants Coelestis.AMOPhysics

private lemma ground_scalar (Hy : HydrogenAtom 3) :
    (2 * Hy.m : ℂ) * (((Hy.energyLevel 0 : ℝ) : ℂ) * ((ℏ : ℝ) ^ 2 : ℂ)) +
      (Hy.m : ℂ) ^ 2 * (Hy.k : ℂ) ^ 2 = 0 := by
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ℏ_pos.ne'
  simp only [HydrogenAtom.energyLevel_eq, HydrogenAtom.levelIndex_eq,
    HydrogenAtom.rydbergEnergy_eq]
  push_cast
  field_simp
  ring

/-- The ground Bohr level with vanishing `L` and `A`, as in the AM-62 tests. -/
private noncomputable def groundPauli (V : Type*) [AddCommGroup V] [Module ℂ V]
    (Hy : HydrogenAtom 3) : PauliSystem V Hy where
  L _ := 0
  A _ := 0
  H := ((Hy.energyLevel 0 : ℝ) : ℂ) • 1
  comm_L_L _ := by simp
  comm_L_A_self _ := by simp
  comm_L_A_succ _ := by simp
  comm_L_A_pred _ := by simp
  comm_A_A _ := by simp
  comm_H_L _ := by simp
  comm_H_A _ := by simp
  A_sq := by
    have hs := ground_scalar Hy
    simp only [mul_zero, Finset.sum_const_zero, zero_add, smul_mul_assoc, one_mul, smul_smul,
      ← add_smul]
    rw [hs, zero_smul]
  L_dot_A := by simp

-- Non-vacuity: the one-dimensional ground level is irreducible.
example (Hy : HydrogenAtom 3) (hk : Hy.k ≠ 0) : PauliIrreducible (groundPauli ℂ Hy) :=
  pauli_irreducible_of_finrank_eq (groundPauli ℂ Hy) hk (n := 0) rfl (by simp)

-- Two copies of the ground level have dimension 2 ≠ 1 and are reducible.
example (Hy : HydrogenAtom 3) (hk : Hy.k ≠ 0) :
    ¬ PauliIrreducible (groundPauli (ℂ × ℂ) Hy) := by
  rw [pauli_irreducible_iff_finrank_eq (groundPauli (ℂ × ℂ) Hy) hk (n := 0) rfl]
  simp

end Coelestis.AMOPhysics.PauliBohrLevelIrreducibleTest
