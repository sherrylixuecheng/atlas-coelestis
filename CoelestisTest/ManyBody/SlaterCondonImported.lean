import Coelestis.ManyBody.SlaterCondonImported

/-! Tests for MB-31 (imported Slater–Condon rules on the finite Fock space).
All four rules are applied to concrete orbital sets with every membership and
cardinality hypothesis discharged; the diagonal rule is evaluated to a number. -/

namespace CoelestisTest.ManyBody.Imported

open Coelestis.ManyBody.Imported

/-- One-body matrix with orbital energies 1 and 2. -/
private noncomputable def hTwo : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]

/-- Known answer: a one-electron determinant in orbital 0 has energy `h₀₀ = 1`; its
direct and exchange self-interaction cancel, whatever the two-body matrix. -/
example (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    inner ℂ (QM.ManyBody.det ({0} : Finset (Fin 2)))
      (QM.ManyBody.toFockCLM (QM.ManyBody.ham hTwo V) (QM.ManyBody.det {0})) = 1 := by
  rw [slaterCondon_diag]
  simp [hTwo]

/-- The vacuum has zero energy. -/
example (h : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
  inner ℂ (QM.ManyBody.det (∅ : Finset (Fin 1))) (QM.ManyBody.toFockCLM (QM.ManyBody.ham h V) (QM.ManyBody.det ∅)) = 0 := by
  simpa using slaterCondon_diag h V (∅ : Finset (Fin 1))

/-- Single substitution `0 → 1` in the one-electron determinant `{0}`. -/
example :=
  slaterCondon_single hTwo (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (S := {0}) (i := 0) (a := 1) (Finset.mem_singleton_self 0) (by decide)

/-- Double substitution `{0, 1} → {2, 3}` among four orbitals. -/
example :=
  slaterCondon_double (1 : Matrix (Fin 4) (Fin 4) ℂ)
    (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (S := {0, 1}) (i := 0) (j := 1) (a := 2) (b := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Three-fold substitution: the full three-orbital determinant has no matrix element with the
vacuum. -/
example (h : Matrix (Fin 3) (Fin 3) ℂ) (V : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    inner ℂ (QM.ManyBody.det (∅ : Finset (Fin 3)))
      (QM.ManyBody.toFockCLM (QM.ManyBody.ham h V) (QM.ManyBody.det Finset.univ)) = 0 :=
  slaterCondon_eq_zero h V (by simp)

end CoelestisTest.ManyBody.Imported
