import Coelestis.QuantumInformation.SingletonStabilizerState

/-!
# Tests for QI-108

The two-qubit Bell-state stabilizer `{II, XX, YY, ZZ}` is a pure `[[2, 0, 2]]` code:
every nonzero stabilizer acts on both qubits, so it saturates the quantum Singleton
bound `2 (d - 1) ≤ n`.
-/

open Coelestis.QuantumInformation

open CertBounds.Spec

example (C : AdditiveStabilizerCode 2 1 1 0)
    (hpure : ∀ v ∈ C.S, v ≠ 0 → 1 ≤ wt v) : 2 * (1 - 1) ≤ 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact singleton_stabilizer_state (by norm_num) (by norm_num) C hpure

/-- Known answer: the identity Pauli has weight zero. -/
example : wt (0 : Pauli 2 1 2) = 0 := by
  simp [wt]

/-- One-qubit Pauli labels `(x, z)` over `ZMod 2`. -/
private abbrev Qubit := (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)

/-- The same Pauli on both qubits. -/
private noncomputable def diag : Qubit →ₗ[ZMod 2] Pauli 2 1 2 :=
  LinearMap.pi fun _ => LinearMap.id

private theorem diag_apply (q : Qubit) (i : Fin 2) : diag q i = q := rfl

private theorem diag_injective : Function.Injective diag := fun q r h => by
  have h0 := congrFun h 0
  rwa [diag_apply, diag_apply] at h0

/-- The Bell-state stabilizer `{II, XX, YY, ZZ}` as an additive stabilizer code. -/
private noncomputable def bellCode : AdditiveStabilizerCode 2 1 2 0 where
  S := LinearMap.range diag
  isotropic := by
    intro u hu v hv
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hu
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp hv
    simp only [symp, diag_apply, Fin.sum_univ_two]
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rank := by
    rw [LinearMap.finrank_range_of_inj diag_injective]
    simp [Module.finrank_prod, Module.finrank_fin_fun]

/-- Every nonzero element of the Bell stabilizer acts on both qubits. -/
private theorem bell_pure : ∀ v ∈ bellCode.S, v ≠ 0 → 2 ≤ wt v := by
  intro v hv hne
  obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hv
  have hq : q ≠ 0 := by
    rintro rfl
    exact hne (map_zero diag)
  unfold wt
  rw [Finset.filter_true_of_mem]
  · simp
  · intro i _
    simp only [diag_apply]
    exact hq

/-- QI-108 applied to the Bell-state code with pure distance `2`: the bound is saturated. -/
example : 2 * (2 - 1) ≤ 2 :=
  singleton_stabilizer_state (p := 2) (m := 1) (n := 2) (d := 2) (by norm_num) (by norm_num)
    bellCode bell_pure
