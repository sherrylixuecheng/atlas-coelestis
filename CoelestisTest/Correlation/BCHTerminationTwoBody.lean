import Coelestis.Correlation.BCHTerminationTwoBody

/-!
# Tests for CR-09 · termination for one- and two-body Hamiltonians

Two spin orbitals `0 < 1`, reference determinant `{0}`, and the single excitation
`T = a†_1 a_0`. Witness: `T` lies in the excitation algebra and is nonzero, so the
hypothesis of the termination theorems holds non-trivially. Known answer:
`ad_T(a†_0) = a†_0 T - T a†_0 = -a†_1`, a nonzero first commutator whose next commutator
vanishes, as `create_bchCommutatorIterate_two` states.
-/

namespace Coelestis.Correlation.BCHTerminationTwoBodyTest

open HubbardMoments

private abbrev ord : Fin 2 ↪ ℕ := Fin.valEmbedding
private abbrev occ : Finset (Fin 2) := {0}
private noncomputable abbrev T : Matrix (Finset (Fin 2)) (Finset (Fin 2)) ℂ :=
  create ord 1 * annihilate ord 0

theorem T_mem : T ∈ excitationAlgebra ord occ :=
  Algebra.subset_adjoin ⟨1, 0, by decide, by decide, rfl⟩

/-- `T |{0}⟩ = |{1}⟩`, so `T ≠ 0`. -/
theorem T_apply : (create ord 1 * annihilate ord 0) {1} {0} = 1 := by
  rw [create_mul_annihilate_apply]
  simp [countBelow]

theorem T_ne_zero : T ≠ 0 := fun h => by
  have := T_apply
  rw [show create ord 1 * annihilate ord 0 = T from rfl, h] at this
  simp at this

/-- Known answer: `ad_T(a†_0) = -a†_1`. -/
theorem first_commutator_create_zero :
    bchCommutatorIterate (create ord 0) T 1 = -create ord 1 := by
  have r1 : create ord 0 * create ord 1 = -(create ord 1 * create ord 0) :=
    eq_neg_of_add_eq_zero_left (create_anticomm ord 0 1)
  have r2 : annihilate ord 0 * create ord 0 = 1 - create ord 0 * annihilate ord 0 := by
    have := annihilate_create_anticomm ord (0 : Fin 2) 0
    simp only [↓reduceIte] at this
    exact eq_sub_of_add_eq this
  change create ord 0 * (create ord 1 * annihilate ord 0) -
    create ord 1 * annihilate ord 0 * create ord 0 = _
  rw [← mul_assoc, r1, mul_assoc (create ord 1) (annihilate ord 0), r2]
  noncomm_ring

/-- `a†_1 |∅⟩ = |{1}⟩`, so the first commutator above is nonzero. -/
theorem create_one_apply : create ord 1 {1} ∅ = 1 := by
  simp [create, countBelow]

theorem second_commutator_create_zero : bchCommutatorIterate (create ord 0) T 2 = 0 :=
  create_bchCommutatorIterate_two ord occ T_mem 0

/-- The two-body termination theorem applied to this excitation, with arbitrary integrals. -/
example (h : Fin 2 → Fin 2 → ℂ) (v : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    FQChem.VariationalMethods.transformed (twoBodyHamiltonian ord h v) T =
      ∑ n ∈ Finset.range 5, ((Nat.factorial n : ℝ)⁻¹) •
        bchCommutatorIterate (twoBodyHamiltonian ord h v) T n :=
  twoBody_bch_termination ord occ T_mem h v

end Coelestis.Correlation.BCHTerminationTwoBodyTest
