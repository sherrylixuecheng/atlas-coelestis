import Coelestis.QuantumInformation.StabilizerTableauInput

/-! # QI-125 tests

* Non-vacuity: the Bell tableau `⟨XX, ZZ⟩` meets the commutation and independence hypotheses of
  `gottesmanKnill_tableauInput` and `gk_tableau_preparation`; the one-qubit tableau `⟨-Z⟩`
  meets those of `gk_zType_basis_state`, and `|1⟩` is a normalized vector it stabilizes, so the
  inner hypotheses on `ψ` of QI-125.3 are satisfiable too.
* Known answers: `|0…0⟩` is `gkBasisVec 0`; `gkStateCol |a⟩` is the column `Matrix.single a 0 1`
  used by QI-25.1; `(-Z)|1⟩ = |1⟩`; and the basis label derived by QI-125.1 from `⟨-Z⟩` is `1`.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumInformation.StabilizerTableauInput

open Coelestis.QuantumInformation Matrix

/-! ### Two-qubit Bell tableau -/

/-- Labels of the Bell generators `XX` and `ZZ` (`1 = X`, `3 = Z`). -/
private def bellP : Fin 2 → Fin 2 → Fin 4 := ![![1, 1], ![3, 3]]

private theorem bell_comm : ∀ i j, gkSymp (gkBits (bellP i)) (gkBits (bellP j)) = 0 := by
  simp only [gkSymp, Fin.sum_univ_two]
  decide

private theorem bell_indep : LinearIndependent (ZMod 2) fun i => gkBits (bellP i) := by
  have h : (fun i => gkBits (bellP i)) = ![gkBits ![1, 1], gkBits ![3, 3]] := by
    funext i
    fin_cases i <;> rfl
  rw [h, LinearIndependent.pair_iff]
  decide

/-- Non-vacuity: the Bell tableau with signs `+,+` satisfies the hypotheses of QI-125.3. -/
example := gottesmanKnill_tableauInput (fun _ => false) bellP bell_comm bell_indep

/-- Non-vacuity: and of QI-125.2. -/
example := gk_tableau_preparation (fun _ => false) bellP bell_comm bell_indep

/-! ### One-qubit tableau `⟨-Z⟩` -/

private def zP : Fin 1 → Fin 1 → Fin 4 := fun _ _ => 3

private def one1 : Fin 1 → Fin 2 := fun _ => 1

private theorem z_comm : ∀ i j, gkSymp (gkBits (zP i)) (gkBits (zP j)) = 0 := by
  simp only [gkSymp, Fin.sum_univ_one]
  decide

private theorem z_bits : gkBits (zP 0) = gkZVec 0 := by
  funext j
  fin_cases j
  decide

private theorem z_indep : LinearIndependent (ZMod 2) fun i => gkBits (zP i) := by
  rw [linearIndependent_unique_iff]
  intro h
  have h0 := congrFun h 0
  revert h0
  decide

private theorem z_span : ∀ k : Fin 1,
    gkZVec k ∈ Submodule.span (ZMod 2) (Set.range fun i => gkBits (zP i)) := by
  intro k
  fin_cases k
  exact Submodule.subset_span ⟨0, z_bits⟩

private theorem z_type : ∀ i j, zP i j = 0 ∨ zP i j = 3 := fun _ _ => Or.inr rfl

/-- Known answer: `(-Z)|1⟩ = |1⟩` on one qubit. -/
theorem minusZ_stabilizes_one :
    gkPauliMat (gkSignPhase true, zP 0) *ᵥ gkBasisVec one1 = gkBasisVec one1 := by
  have hfun : ∀ b : Fin 1 → Fin 2, b = fun _ => b 0 := fun b => funext fun j => by
    fin_cases j; rfl
  funext b
  simp only [Matrix.mulVec, dotProduct, gkPauliMat, Matrix.smul_apply, smul_eq_mul,
    gkBasisVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [gkPhase_signPhase, hfun b]
  simp only [gkPauliString, gkTensor, Matrix.of_apply, Fin.prod_univ_one, zP, one1]
  generalize b 0 = u
  fin_cases u <;> simp [gkSigma, funext_iff, one1]

/-- Non-vacuity: `|1⟩` is a normalized vector stabilized by the tableau `⟨-Z⟩`, so the inner
hypotheses on `ψ` in QI-125.3 can hold. -/
example : (∀ i, gkPauliMat (gkSignPhase ((fun _ => true) i), zP i) *ᵥ gkBasisVec one1 =
      gkBasisVec one1) ∧ (∑ b, star (gkBasisVec one1 b) * gkBasisVec one1 b) = 1 := by
  refine ⟨fun i => by fin_cases i; exact minusZ_stabilizes_one, ?_⟩
  simp [gkBasisVec]

/-- Known answer: the basis label that QI-125.1 derives from the tableau `⟨-Z⟩` is `|1⟩`. -/
example : ∃ a : Fin 1 → Fin 2, a = one1 ∧
    ∀ i, gkPauliMat (gkSignPhase ((fun _ => true) i), zP i) *ᵥ gkBasisVec a = gkBasisVec a := by
  obtain ⟨a, haStab, haUniq⟩ := gk_zType_basis_state (fun _ => true) zP z_type z_span
  refine ⟨a, ?_, haStab⟩
  have h := congrFun (haUniq (gkBasisVec one1)
    (fun i => by fin_cases i; exact minusZ_stabilizes_one)) one1
  by_contra hne
  simp [gkBasisVec, Ne.symm hne] at h

/-- Non-vacuity: the one-qubit tableau also satisfies the hypotheses of QI-125.3. -/
example := gottesmanKnill_tableauInput (fun _ => true) zP z_comm z_indep

/-! ### Definitions -/

/-- Known answer: the zero basis vector is the existing `|0…0⟩`. -/
example (n : ℕ) : gkBasisVec (0 : Fin n → Fin 2) = gkZeroState n := by
  funext b
  simp [gkBasisVec, gkZeroState]

/-- Known answer: `gkStateCol |a⟩` is the column `Matrix.single a 0 1` used in QI-25.1. -/
example (n : ℕ) (a : Fin n → Fin 2) : gkStateCol (gkBasisVec a) = Matrix.single a 0 1 := by
  ext b c
  by_cases hc : c = 0
  · subst hc
    by_cases hb : b = a
    · subst hb; simp [gkStateCol, gkBasisVec]
    · simp [gkStateCol, gkBasisVec, hb, Matrix.single_apply_of_row_ne (Ne.symm hb)]
  · simp [gkStateCol, hc, Matrix.single_apply_of_col_ne _ _ (Ne.symm hc)]

end CoelestisTest.QuantumInformation.StabilizerTableauInput
