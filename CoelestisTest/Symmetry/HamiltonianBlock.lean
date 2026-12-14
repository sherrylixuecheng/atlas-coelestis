import Coelestis.Symmetry.HamiltonianBlock
import CoelestisTest.Symmetry.IsotypicProjector

/-!
# Tests for SY-04 (symmetry-adapted block diagonalization of the Hamiltonian)

* `S₂ = ℤ/2` acting on `ℂ²` by swapping the coordinates (`swapRep` from the SY-03 tests), and the
  Hamiltonian `H = [[a, b], [b, a]] = a·1 + b·swap` (a symmetric two-site Hückel-type model).
* Known answers: `H` commutes with the swap; `H P_+ v = (a + b) P_+ v` and `H P_- v = (a - b) P_- v`;
  `H = (a + b) P_+ + (a - b) P_-`; the isotypic component of the trivial species is the line spanned
  by `(1, 1)`, and SY-04.5 applies to it with the scalar `a + b`.
* Non-vacuity: the hypotheses of SY-04.1–SY-04.3, SY-04.5 and SY-04.6 hold together on this example
  (the trivial isotypic component is an irreducible subrepresentation); for SY-04.4 and SY-04.7 the
  complete-set hypothesis is witnessed, as in the SY-03 tests, for the trivial group.
-/

namespace Coelestis.Symmetry.Test.HamiltonianBlock

open Module Representation Coelestis.Symmetry Coelestis.Symmetry.Test

/-- The two-site Hamiltonian `H = [[a, b], [b, a]] = a·1 + b·swap`. -/
noncomputable def hamAB (a b : ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  a • LinearMap.id + b • swapRep (Equiv.swap 0 1)

theorem hamAB_apply (a b : ℂ) (v : Fin 2 → ℂ) :
    hamAB a b v 0 = a * v 0 + b * v 1 ∧ hamAB a b v 1 = b * v 0 + a * v 1 := by
  simp [hamAB, swapRep, LinearMap.funLeft]
  ring

theorem perm_two_cases (g : Equiv.Perm (Fin 2)) : g = 1 ∨ g = Equiv.swap 0 1 := by
  revert g; decide

/-- Known answer: `H` commutes with the symmetry operations. -/
theorem hamAB_inv (a b : ℂ) (g : Equiv.Perm (Fin 2)) :
    hamAB a b ∘ₗ swapRep g = swapRep g ∘ₗ hamAB a b := by
  ext v i
  rcases perm_two_cases g with rfl | rfl <;> fin_cases i <;>
    simp [hamAB, swapRep, LinearMap.funLeft, one_symm_two]

/-- Known answer: `P_+ v` is an eigenvector with eigenvalue `a + b`. -/
theorem hamAB_P_triv (a b : ℂ) (v : Fin 2 → ℂ) :
    hamAB a b (isotypicProjector trivRep swapRep v) =
      (a + b) • isotypicProjector trivRep swapRep v := by
  funext i
  obtain ⟨h0, h1⟩ := hamAB_apply a b (isotypicProjector trivRep swapRep v)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, P_triv_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Fin.mk_one, Fin.isValue, h1, P_triv_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Known answer: `P_- v` is an eigenvector with eigenvalue `a - b`. -/
theorem hamAB_P_sign (a b : ℂ) (v : Fin 2 → ℂ) :
    hamAB a b (isotypicProjector signRep swapRep v) =
      (a - b) • isotypicProjector signRep swapRep v := by
  funext i
  obtain ⟨h0, h1⟩ := hamAB_apply a b (isotypicProjector signRep swapRep v)
  obtain ⟨p0, p1⟩ := P_sign_apply v
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, p0, p1, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Fin.mk_one, Fin.isValue, h1, p0, p1, Pi.smul_apply, smul_eq_mul]; ring

/-- Known answer: spectral form `H = (a + b) P_+ + (a - b) P_-`. -/
theorem hamAB_spectral (a b : ℂ) :
    hamAB a b = (a + b) • isotypicProjector trivRep swapRep +
      (a - b) • isotypicProjector signRep swapRep := by
  refine LinearMap.ext fun v => ?_
  have hv := LinearMap.congr_fun P_triv_add_P_sign v
  simp only [LinearMap.add_apply, LinearMap.id_apply] at hv
  conv_lhs => rw [← hv]
  simp only [map_add, hamAB_P_triv, hamAB_P_sign, LinearMap.add_apply, LinearMap.smul_apply]

/-! ### The theorems apply (non-vacuity) -/

/-- SY-04.1 on the example. -/
example (a b : ℂ) : isotypicProjector signRep swapRep ∘ₗ hamAB a b =
    hamAB a b ∘ₗ isotypicProjector signRep swapRep :=
  isotypicProjector_comp_hamiltonian signRep swapRep (hamAB a b) (hamAB_inv a b)

/-- SY-04.3 on the example: `P_+ H P_- = 0`. -/
example (a b : ℂ) :
    isotypicProjector trivRep swapRep ∘ₗ hamAB a b ∘ₗ isotypicProjector signRep swapRep = 0 :=
  isotypicProjector_comp_hamiltonian_comp_of_isEmpty_equiv trivRep signRep
    isEmpty_equiv_triv_sign swapRep (hamAB a b) (hamAB_inv a b)

/-- SY-04.6 on the example: `(1, 1)` is an eigenvector with eigenvalue `a + b`, and so is `P_+ (1, 1)`. -/
example (a b : ℂ) : hamAB a b (isotypicProjector trivRep swapRep ![1, 1]) =
    (a + b) • isotypicProjector trivRep swapRep ![1, 1] := by
  refine (hamiltonian_eigen_rho_and_isotypicProjector trivRep swapRep (hamAB a b) (hamAB_inv a b)
    ?_).2
  funext i
  obtain ⟨h0, h1⟩ := hamAB_apply a b ![1, 1]
  fin_cases i
  · simp [h0]
  · simp [h1, add_comm]

/-- The trivial isotypic component of `ℂ²` under the swap is the line spanned by `(1, 1)`. -/
theorem isotypicComponent_triv_swap :
    isotypicComponent trivRep swapRep = Submodule.span ℂ {![1, 1]} := by
  rw [← range_isotypicProjector]
  ext w
  simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨(v 0 + v 1) / 2, funext fun i => ?_⟩
    fin_cases i <;> simp [P_triv_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨c • ![1, 1], funext fun i => ?_⟩
    fin_cases i <;> simp [P_triv_apply]

/-- A representation on a one-dimensional space is irreducible. -/
theorem isIrreducible_of_finrank_eq_one {G U : Type*} [Monoid G] [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ G U) (h1 : finrank ℂ U = 1) : τ.IsIrreducible := by
  have : FiniteDimensional ℂ U := Module.finite_of_finrank_eq_succ h1
  have : Nontrivial U := Module.nontrivial_of_finrank_eq_succ h1
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun T => ?_ }
  · obtain ⟨x, hx⟩ := exists_ne (0 : U)
    have : x ∈ (⊤ : Subrepresentation τ) := trivial
    rw [← h] at this
    exact hx (this : x ∈ (⊥ : Submodule ℂ U))
  · have hle := Submodule.finrank_le T.toSubmodule
    rw [h1] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h0
    · left
      exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h0)
    · right
      exact Subrepresentation.toSubmodule_injective
        (Submodule.eq_top_of_finrank_eq (h0.trans h1.symm))

/-- The trivial isotypic component as a subrepresentation. -/
noncomputable def trivComponent : Subrepresentation swapRep :=
  ⟨isotypicComponent trivRep swapRep, fun g v hv => by
    rw [← range_isotypicProjector] at hv ⊢
    obtain ⟨w, rfl⟩ := hv
    exact ⟨swapRep g w, by
      rw [← LinearMap.comp_apply, isotypicProjector_comp_rho, LinearMap.comp_apply]⟩⟩

instance : trivComponent.toRepresentation.IsIrreducible := by
  apply isIrreducible_of_finrank_eq_one
  change finrank ℂ (isotypicComponent trivRep swapRep) = 1
  rw [isotypicComponent_triv_swap]
  exact finrank_span_singleton (by intro h; simpa using congrFun h 0)

/-- SY-04.5 applies: the trivial species occurs once in `ℂ²`, so `H` is a scalar on it. -/
example (a b : ℂ) : ∃ c : ℂ, ∀ v ∈ isotypicComponent trivRep swapRep, hamAB a b v = c • v :=
  exists_hamiltonian_eq_smul_of_isIrreducible trivRep swapRep (hamAB a b) (hamAB_inv a b)
    trivComponent rfl

/-- Known answer for SY-04.5: the scalar is `a + b`. -/
theorem hamAB_on_trivComponent (a b : ℂ) :
    ∀ v ∈ isotypicComponent trivRep swapRep, hamAB a b v = (a + b) • v := by
  intro v hv
  rw [← range_isotypicProjector] at hv
  obtain ⟨w, rfl⟩ := hv
  exact hamAB_P_triv a b w

/-- SY-04.2 on the example. -/
example (a b : ℂ) {v : Fin 2 → ℂ} (hv : v ∈ isotypicComponent signRep swapRep) :
    hamAB a b v ∈ isotypicComponent signRep swapRep :=
  hamiltonian_mem_isotypicComponent signRep swapRep (hamAB a b) (hamAB_inv a b) hv

/-- The trivial representation is a complete set of irreducibles for the trivial group. -/
theorem unit_complete : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (τ : Representation ℂ Unit U), τ.IsIrreducible →
      ∃ _i : Unit, Nonempty (τ.Equiv (Representation.trivial ℂ Unit ℂ)) := by
  intro U _ _ _ τ hτ
  refine ⟨(), ?_⟩
  have hU : finrank ℂ U = finrank ℂ ℂ := by
    rw [IsIrreducible.finrank_eq_one_of_isMulCommutative τ, finrank_self]
  let e : U ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq U ℂ hU
  refine ⟨Representation.Equiv.mk e fun g => ?_⟩
  ext u
  obtain rfl : g = 1 := rfl
  simp only [LinearMap.comp_apply, map_one, one_apply_eq_self]

/-- SY-04.4 hypotheses hold together (trivial group, `H = c·1`). -/
example (c : ℂ) : (c • LinearMap.id : ℂ →ₗ[ℂ] ℂ) = ∑ _i : Unit,
    isotypicProjector (Representation.trivial ℂ Unit ℂ) (Representation.trivial ℂ Unit ℂ) ∘ₗ
      (c • LinearMap.id) ∘ₗ
        isotypicProjector (Representation.trivial ℂ Unit ℂ) (Representation.trivial ℂ Unit ℂ) :=
  hamiltonian_eq_sum_blocks (Wι := fun _ => ℂ) (fun _ => Representation.trivial ℂ Unit ℂ)
    (fun _ _ _ => rfl) unit_complete _ _ (fun g => LinearMap.ext fun x => by simp [Representation.trivial_apply])

/-- SY-04.7 hypotheses hold together (trivial group, eigenvector `1` of `H = c·1`). -/
example (c : ℂ) : (1 : ℂ) = ∑ _i : Unit,
    isotypicProjector (Representation.trivial ℂ Unit ℂ) (Representation.trivial ℂ Unit ℂ) 1 :=
  (eigenvector_eq_sum_isotypic (Wι := fun _ => ℂ) (fun _ => Representation.trivial ℂ Unit ℂ)
    (fun _ _ _ => rfl) unit_complete _ (c • LinearMap.id)
    (fun g => LinearMap.ext fun x => by simp [Representation.trivial_apply]) (E := c) (by simp)).1

end Coelestis.Symmetry.Test.HamiltonianBlock
