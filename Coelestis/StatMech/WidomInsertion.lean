import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# SM-18 · Widom test-particle insertion

Let `X` be a nonempty finite space of labelled configurations of the original particles and
`S` a nonempty finite space of test-particle states with uniform counting weights. The enlarged
configuration space is `X × S`. The before and after energies are arbitrary real functions at
the same inverse temperature `β > 0`. The insertion energy is `Uafter(x,s) - U(x)`.

Normalize each configurational partition sum by its state count, as in subtraction of the ideal
(noninteracting) free energy at each particle number. The excess chemical potential is the
finite difference of these normalized free energies. Factoring the enlarged Boltzmann weight
into the old Boltzmann weight times the insertion factor turns the partition ratio into the
canonical expectation over old configurations and uniform average over test-particle states.

This finite model treats every pair as a configuration with finite energy. Continuum integrals,
infinite-energy hard cores and the thermodynamic limit are outside its scope.
-/

namespace Coelestis.StatMech

open scoped BigOperators

variable {X S : Type*} [Fintype X] [Fintype S]

/-- Configurational partition sum before division by the ideal state count. -/
noncomputable def widomPartition (β : ℝ) (U : X → ℝ) : ℝ :=
  ∑ x, Real.exp (-β * U x)

/-- Canonical expectation of the insertion factor, also averaged uniformly over trial states. -/
noncomputable def widomInsertionAverage (β : ℝ) (U : X → ℝ) (Uafter : X × S → ℝ) : ℝ :=
  (∑ x, Real.exp (-β * U x) *
    (∑ s, Real.exp (-β * (Uafter (x, s) - U x)))) /
      (widomPartition β U * (Fintype.card S : ℝ))

/-- Finite difference of Helmholtz free energies after division by the ideal state counts. -/
noncomputable def widomExcessChemicalPotential (β : ℝ) (U : X → ℝ) (Uafter : X × S → ℝ) : ℝ :=
  -β⁻¹ * Real.log (widomPartition β Uafter / (Fintype.card (X × S) : ℝ)) -
    (-β⁻¹ * Real.log (widomPartition β U / (Fintype.card X : ℝ)))

private theorem widomPartition_pos [Nonempty X] (β : ℝ) (U : X → ℝ) :
    0 < widomPartition β U := by
  exact Finset.sum_pos (fun x _ => Real.exp_pos (-β * U x)) Finset.univ_nonempty

/-- The insertion expectation is the ratio of ideal-normalized partition sums. -/
theorem widom_insertion_average_eq_ratio [Nonempty X] [Nonempty S]
    (β : ℝ) (U : X → ℝ) (Uafter : X × S → ℝ) :
    widomInsertionAverage β U Uafter =
      (widomPartition β Uafter / (Fintype.card (X × S) : ℝ)) /
        (widomPartition β U / (Fintype.card X : ℝ)) := by
  have hSum : (∑ x, Real.exp (-β * U x) *
      (∑ s, Real.exp (-β * (Uafter (x, s) - U x)))) = widomPartition β Uafter := by
    rw [widomPartition, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hS : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZ : widomPartition β U ≠ 0 := (widomPartition_pos β U).ne'
  rw [widomInsertionAverage, hSum, Fintype.card_prod, Nat.cast_mul]
  field_simp

/-- **SM-18.1.** The excess chemical potential is `-β⁻¹ log ⟨exp (-β ΔU)⟩`. -/
theorem widom_excess_chemical_potential [Nonempty X] [Nonempty S]
    {β : ℝ} (_hβ : 0 < β) (U : X → ℝ) (Uafter : X × S → ℝ) :
    widomExcessChemicalPotential β U Uafter =
      -β⁻¹ * Real.log (widomInsertionAverage β U Uafter) := by
  have hOld : 0 < widomPartition β U / (Fintype.card X : ℝ) :=
    div_pos (widomPartition_pos β U) (by exact_mod_cast Fintype.card_pos)
  have hNew : 0 < widomPartition β Uafter / (Fintype.card (X × S) : ℝ) :=
    div_pos (widomPartition_pos β Uafter) (by exact_mod_cast Fintype.card_pos)
  rw [widomExcessChemicalPotential, widom_insertion_average_eq_ratio,
    Real.log_div hNew.ne' hOld.ne', mul_sub]

end Coelestis.StatMech
