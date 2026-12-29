import Coelestis.Embedding.FrozenDensityMolecularEuler

/-! Checks for the molecular search domain and the classical derivative at zero density. -/

set_option autoImplicit false

namespace Coelestis.Embedding

open DFT.Continuum.Coulomb Filter MeasureTheory QM.Schrodinger.HVZ
open scoped ContDiff

/-- A positive-particle kinetic search with no allowed reference state is infinite. -/
example (ρ : FrozenPosition → ℝ) :
    frozenReferenceKinetic (fun _ => ∅) 1 ρ = ⊤ := by
  let : IsEmpty {s : frozenMolecularFiber 1 ρ // s.val ∈ (∅ : Set (MolecularFormTrial 1))} :=
    ⟨fun s => s.property⟩
  simp [frozenReferenceKinetic]

/-- An allowed reference state yields a finite upper bound at its own density. -/
example {n : ℕ} (s : MolecularFormTrial n) :
    frozenReferenceKinetic (fun _ => Set.univ) n s.density ≤ (formKinetic s.memH1 : EReal) := by
  let Fiber := {u : frozenMolecularFiber n s.density // u.val ∈ Set.univ}
  let witness : Fiber := ⟨⟨s, Filter.EventuallyEq.rfl⟩, Set.mem_univ _⟩
  exact iInf_le (fun u : Fiber => (formKinetic u.val.val.memH1 : EReal)) witness

/-- The reference kinetic search excludes negative infinity even for an empty fiber. -/
example (reference : (n : ℕ) → Set (MolecularFormTrial n)) (n : ℕ) (ρ : FrozenPosition → ℝ) :
    frozenReferenceKinetic reference n ρ ≠ ⊥ := by
  have hNonneg : (0 : EReal) ≤ frozenReferenceKinetic reference n ρ := by
    apply le_iInf
    intro u
    have hCost : 0 ≤ formKinetic u.val.val.memH1 := by unfold formKinetic; positivity
    exact_mod_cast hCost
  exact ((EReal.bot_lt_coe (0 : ℝ)).trans_le hNonneg).ne'

/-- The classical energy of a zero density is zero even in an external field. -/
example (vA vB : FrozenPosition → ℝ) : frozenClassicalEnergy vA vB 0 = 0 := by
  simp [frozenClassicalEnergy, frozenHartreeEnergy]

/-- At zero density all relative changes vanish and the weak classical derivative is zero. -/
example (vA vB : FrozenPosition → ℝ) :
    frozenRelativeFirstVariation 0 (frozenClassicalEnergy vA vB) (0 + 0)
      (vA + vB + frozenCoulombPotential 0 + frozenCoulombPotential 0) := by
  have hPairZero : frozenCoulombPair 0 0 = 0 := by
    funext p
    simp [frozenCoulombPair]
  have hPairIntegrable : Integrable (frozenCoulombPair 0 0)
      ((volume : Measure FrozenPosition).prod volume) := by
    rw [hPairZero]
    exact integrable_zero _ _ _
  apply frozen_classical_first_variation 0 0 vA vB
  · simp
  · simpa only [Pi.zero_apply, zero_mul] using
      (locallyIntegrable_zero (μ := (volume : Measure FrozenPosition)) (ε'' := ℝ))
  · simp
  · simp
  · simpa only [add_zero] using hPairIntegrable
  · intro φ _ _ _
    simpa only [mul_zero, add_zero] using And.intro hPairIntegrable hPairIntegrable

end Coelestis.Embedding
