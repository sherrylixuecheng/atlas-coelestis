import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# SY-16 · Frobenius–Schur indicator and time reversal

For a complex finite-dimensional representation of a finite group, the square-character
average is the trace of the flip on its space of invariant bilinear forms. Schur's lemma
bounds this space by one dimension for an irreducible representation. A unitary symmetry
representation preserved by an antiunitary with a specified square must have the matching
indicator. The setting uses commuting time reversal and ordinary finite-group representations.
-/

open scoped TensorProduct ComplexConjugate
open Module Representation TensorProduct

namespace Coelestis.Symmetry

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The ordinary Frobenius–Schur indicator, the average of the character at squares. -/
noncomputable def frobeniusSchurIndicator [Fintype G] (ρ : Representation ℂ G V) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ρ.character (g ^ 2)

/-- Invariant complex bilinear forms, viewed as linear functionals on the tensor square. -/
noncomputable abbrev invariantBilinearForms (ρ : Representation ℂ G V) :=
  invariants (dual (tprod ρ ρ))

private theorem trace_flip_tensor [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V ⊗[ℂ] V)
        ((TensorProduct.comm ℂ V V).toLinearMap ∘ₗ TensorProduct.map A A) =
      LinearMap.trace ℂ V (A * A) := by
  classical
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b),
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    LinearMap.toMatrix_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [b, mul_comm]

private noncomputable def formFlip (ρ : Representation ℂ G V) :
    invariantBilinearForms ρ →ₗ[ℂ] invariantBilinearForms ρ :=
  (Module.Dual.transpose (R := ℂ) (TensorProduct.comm ℂ V V).toLinearMap ∘ₗ
    (invariantBilinearForms ρ).subtype).codRestrict _ (by
      intro f g
      ext x y
      have h := LinearMap.congr_fun (f.property g) (y ⊗ₜ x)
      simpa [Representation.dual_apply, Representation.tprod_apply, Module.Dual.transpose_apply] using h)

set_option backward.isDefEq.respectTransparency false in
private theorem indicator_eq_trace_flip [Fintype G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    frobeniusSchurIndicator ρ = LinearMap.trace ℂ _ (formFlip ρ) := by
  classical
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero
    (by simp [Nat.card_eq_fintype_card])
  let σ := dual (tprod ρ ρ)
  let P := (averageMap σ).codRestrict (invariantBilinearForms ρ) (averageMap_invariant σ)
  let S := Module.Dual.transpose (R := ℂ) (TensorProduct.comm ℂ V V).toLinearMap
  have h' : LinearMap.trace ℂ _ (formFlip ρ) =
      LinearMap.trace ℂ _ (S ∘ₗ averageMap σ) := by
    have hfix : P ∘ₗ (invariantBilinearForms ρ).subtype = LinearMap.id := by
      ext f : 1
      exact Subtype.ext (averageMap_id σ _ f.property)
    have lift_eq : (invariantBilinearForms ρ).subtype ∘ₗ formFlip ρ =
        S ∘ₗ (invariantBilinearForms ρ).subtype := rfl
    calc
      _ = LinearMap.trace ℂ _ ((P ∘ₗ (invariantBilinearForms ρ).subtype) ∘ₗ formFlip ρ) := by
        rw [hfix, LinearMap.id_comp]
      _ = LinearMap.trace ℂ _ (S ∘ₗ averageMap σ) := by
        rw [LinearMap.comp_assoc, lift_eq, ← LinearMap.comp_assoc,
          LinearMap.trace_comp_comm' (f := (invariantBilinearForms ρ).subtype) (g := P ∘ₗ S)]
        change LinearMap.trace ℂ _ (averageMap σ ∘ₗ S) = _
        rw [LinearMap.trace_comp_comm']
  rw [h']
  change _ = LinearMap.trace ℂ _ ((LinearMap.llcomp ℂ _ _ _ S) (averageMap σ))
  simp only [averageMap, GroupAlgebra.average, map_smul, map_sum]
  simp only [MonoidAlgebra.of_apply, asAlgebraHom_single_one, LinearMap.llcomp_apply']
  unfold frobeniusSchurIndicator
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  simp only [Equiv.inv_apply]
  dsimp only [σ]
  rw [Representation.dual_apply, inv_inv]
  have heq : S ∘ₗ Module.Dual.transpose (R := ℂ) (tprod ρ ρ g) =
      Module.Dual.transpose (R := ℂ) (tprod ρ ρ g ∘ₗ
        (TensorProduct.comm ℂ V V).toLinearMap) := rfl
  rw [heq, LinearMap.trace_transpose', LinearMap.trace_comp_comm']
  rw [Representation.tprod_apply, trace_flip_tensor, character, pow_two, map_mul ρ]

private noncomputable def formsToIntertwining (ρ : Representation ℂ G V) :
    invariantBilinearForms ρ →ₗ[ℂ] IntertwiningMap ρ (dual ρ) where
  toFun f :=
    { toLinearMap := TensorProduct.curry f.val
      isIntertwining' := fun g => by
        ext x y
        have h := LinearMap.congr_fun (f.property g) (ρ g x ⊗ₜ y)
        have hg : ρ g⁻¹ (ρ g x) = x := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        simpa [Representation.dual_apply, Representation.tprod_apply, Module.Dual.transpose_apply, hg] using h.symm }
  map_add' f h := by ext x y; rfl
  map_smul' c f := by ext x y; rfl

private theorem formsToIntertwining_injective (ρ : Representation ℂ G V) :
    Function.Injective (formsToIntertwining ρ) := by
  intro f h heq
  exact Subtype.ext (TensorProduct.curry_injective (congrArg IntertwiningMap.toLinearMap heq))

private theorem form_finrank_le_one [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [IsIrreducible ρ] : finrank ℂ (invariantBilinearForms ρ) ≤ 1 := by
  by_cases h : Subsingleton (IntertwiningMap ρ (dual ρ))
  · have := (formsToIntertwining_injective ρ).subsingleton
    simp [finrank_eq_zero_of_subsingleton]
  · have : Nontrivial (IntertwiningMap ρ (dual ρ)) := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap ρ (dual ρ))
    have hi := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
    have hs : Function.Surjective f :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm (f := f.toLinearMap)).mp hi
    let e := f.ofBijective ⟨hi, hs⟩
    have hj : Function.Injective (IntertwiningMap.llcomp ρ (dual ρ) ρ e.symm.toIntertwiningMap) := by
      intro a b hab
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      exact e.symm.injective (congrArg (fun t : IntertwiningMap ρ ρ => t x) hab)
    have hle : finrank ℂ (invariantBilinearForms ρ) ≤ finrank ℂ (IntertwiningMap ρ ρ) :=
      LinearMap.finrank_le_finrank_of_injective (f :=
        (IntertwiningMap.llcomp ρ (dual ρ) ρ e.symm.toIntertwiningMap).comp (formsToIntertwining ρ))
      (hj.comp (formsToIntertwining_injective ρ))
    simpa using hle

private theorem formFlip_apply (ρ : Representation ℂ G V)
    (f : invariantBilinearForms ρ) (x y : V) :
    (formFlip ρ f).val (x ⊗ₜ y) = f.val (y ⊗ₜ x) := rfl

private theorem formFlip_sq (ρ : Representation ℂ G V) (f : invariantBilinearForms ρ) :
    formFlip ρ (formFlip ρ f) = f := by
  apply Subtype.ext
  ext x y
  rfl

private theorem form_finrank_eq_one [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [IsIrreducible ρ] (f : invariantBilinearForms ρ) (hf : f ≠ 0) :
    finrank ℂ (invariantBilinearForms ρ) = 1 :=
  le_antisymm (form_finrank_le_one ρ) (finrank_pos_iff_exists_ne_zero.mpr ⟨f, hf⟩)

private theorem indicator_of_formFlip_eq_smul [Fintype G] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] (f : invariantBilinearForms ρ)
    (hf : f ≠ 0) (s : ℂ) (hs : formFlip ρ f = s • f) :
    frobeniusSchurIndicator ρ = s := by
  have hdim := form_finrank_eq_one ρ f hf
  have hflip : formFlip ρ = s • LinearMap.id := by
    apply LinearMap.ext
    intro b
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' f hf).mp hdim b
    simp [hs, smul_smul, mul_comm]
  rw [indicator_eq_trace_flip, hflip, map_smul, LinearMap.trace_id, hdim]
  simp

/-- The Frobenius–Schur alternatives for a complex irreducible representation. The invariant
bilinear forms are zero in complex type. In real and quaternionic type respectively they are
generated by a nonzero symmetric or skew-symmetric form. -/
theorem frobeniusSchur_classification [Fintype G] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [IsIrreducible ρ] :
    (frobeniusSchurIndicator ρ = 0 ∧ invariantBilinearForms ρ = ⊥) ∨
    (frobeniusSchurIndicator ρ = 1 ∧ ∃ f : invariantBilinearForms ρ,
      f ≠ 0 ∧ ∀ x y, f.val (y ⊗ₜ x) = f.val (x ⊗ₜ y)) ∨
    (frobeniusSchurIndicator ρ = -1 ∧ ∃ f : invariantBilinearForms ρ,
      f ≠ 0 ∧ ∀ x y, f.val (y ⊗ₜ x) = -f.val (x ⊗ₜ y)) := by
  classical
  by_cases hbot : invariantBilinearForms ρ = ⊥
  · have : Subsingleton (invariantBilinearForms ρ) := by rw [hbot]; infer_instance
    exact Or.inl ⟨by rw [indicator_eq_trace_flip, Subsingleton.elim (formFlip ρ) 0, map_zero], hbot⟩
  · have h : Nontrivial (invariantBilinearForms ρ) := Submodule.nontrivial_iff_ne_bot.mpr hbot
    obtain ⟨f, hf⟩ := exists_ne (0 : invariantBilinearForms ρ)
    obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_ne_zero' f hf).mp
      (form_finrank_eq_one ρ f hf) (formFlip ρ f)
    have hs' := hs.symm
    have hsq : s * s = 1 := by
      apply smul_left_injective ℂ hf
      change (s * s) • f = (1 : ℂ) • f
      rw [one_smul, ← smul_smul, ← hs', ← map_smul, hs, formFlip_sq]
    have hind := indicator_of_formFlip_eq_smul ρ f hf s hs'
    have hr : s = 1 ∨ s = -1 := (mul_self_eq_one_iff.mp hsq)
    have hform (x y : V) : f.val (y ⊗ₜ x) = s * f.val (x ⊗ₜ y) := by
      exact congrArg (fun b : invariantBilinearForms ρ => b.val (x ⊗ₜ y)) hs'
    rcases hr with rfl | rfl
    · exact Or.inr (Or.inl ⟨hind, f, hf, fun x y => by simpa using hform x y⟩)
    · exact Or.inr (Or.inr ⟨hind, f, hf, fun x y => by simpa using hform x y⟩)

section TimeReversal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A unitary irreducible representation closed under a commuting antiunitary with square
`s I`, for a specified complex scalar `s`, has Frobenius–Schur indicator `s`. In particular an
irreducible of complex type or of the opposite sign cannot carry that time reversal on its own. -/
theorem frobeniusSchur_eq_timeReversal_square [Fintype G] [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G H) [IsIrreducible ρ]
    (hUnitary : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (T : H →ₗ⋆[ℂ] H) (hAnti : ∀ x y, inner ℂ (T x) (T y) = conj (inner ℂ x y))
    (hComm : ∀ g x, T (ρ g x) = ρ g (T x)) (s : ℂ) (hSq : ∀ x, T (T x) = s • x) :
    frobeniusSchurIndicator ρ = s := by
  have hV : Nontrivial H := by
    by_contra! h
    have : Subsingleton (Subrepresentation ρ) := ⟨fun p q => by
      ext x
      rw [Subsingleton.elim x 0]
      simp⟩
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) (Subsingleton.elim _ _)
  let b : H →ₗ[ℂ] H →ₗ[ℂ] ℂ :=
    { toFun := fun x => innerₛₗ ℂ (T x)
      map_add' := fun x y => by ext z; simp
      map_smul' := fun c x => by ext z; simp }
  let f : invariantBilinearForms ρ := ⟨TensorProduct.lift b, fun g => by
    ext x y
    simp [b, Representation.dual_apply, Representation.tprod_apply, Module.Dual.transpose_apply,
      hComm, hUnitary]⟩
  have hf : f ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    intro h
    have heq := congrArg (fun w : invariantBilinearForms ρ => w.val (x ⊗ₜ T x)) h
    have hx' : inner ℂ (T x) (T x) = 0 := by simpa [f, b] using heq
    rw [hAnti, map_eq_zero_iff _ (starRingEnd ℂ).injective, inner_self_eq_zero] at hx'
    exact hx hx'
  apply indicator_of_formFlip_eq_smul ρ f hf s
  apply Subtype.ext
  ext x y
  change inner ℂ (T y) x = s * inner ℂ (T x) y
  have hx := hAnti (T y) x
  rw [hSq, inner_smul_left, mul_comm] at hx
  simpa [inner_conj_symm, mul_comm] using (congrArg (starRingEnd ℂ) hx).symm

/-- On a time-reversal invariant energy eigenspace, any irreducible symmetry block whose
indicator differs from the square of time reversal has a disjoint time-reversed partner.
Consequently the energy multiplicity is at least twice the dimension of the block. -/
theorem timeReversal_partner_of_indicator_ne [Fintype G] [FiniteDimensional ℂ H]
    (ρ : Representation ℂ G H)
    (hUnitary : ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y)
    (T : H →ₗ⋆[ℂ] H) (hAnti : ∀ x y, inner ℂ (T x) (T y) = conj (inner ℂ x y))
    (hComm : ∀ g x, T (ρ g x) = ρ g (T x)) (s : ℂ) (hSq : ∀ x, T (T x) = s • x)
    (A : Subrepresentation ρ) [IsIrreducible A.toRepresentation]
    (hMismatch : frobeniusSchurIndicator A.toRepresentation ≠ s) :
    Disjoint A.toSubmodule (A.toSubmodule.map T) ∧
      2 * finrank ℂ A.toSubmodule ≤ finrank ℂ H := by
  have hTinj : Function.Injective T := by
    apply T.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h := hAnti x x
    simpa [hx, inner_self_eq_zero] using h.symm
  let E : Subrepresentation A.toRepresentation :=
    { toSubmodule := (A.toSubmodule.comap (T.comp A.toSubmodule.subtype))
      apply_mem_toSubmodule := fun g x hx => by
        change T (ρ g x.val) ∈ A.toSubmodule
        rw [hComm]
        exact A.apply_mem_toSubmodule g hx }
  have hE : E = ⊥ := by
    rcases eq_bot_or_eq_top E with h | h
    · exact h
    · exfalso
      have hPres : ∀ x : A.toSubmodule, T x.val ∈ A.toSubmodule := fun x => by
        change x ∈ E.toSubmodule
        rw [h]
        trivial
      let TA := (T.comp A.toSubmodule.subtype).codRestrict _ hPres
      apply hMismatch
      apply frobeniusSchur_eq_timeReversal_square _ _ TA _ _ s _
      · intro g x y
        exact hUnitary g x.val y.val
      · intro x y
        exact hAnti x.val y.val
      · intro g x
        exact Subtype.ext (hComm g x.val)
      · intro x
        exact Subtype.ext (hSq x.val)
  have hd : Disjoint A.toSubmodule (A.toSubmodule.map T) := by
    rw [Submodule.disjoint_def]
    intro x hx hTx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hTx
    have he : (⟨y, hy⟩ : A.toSubmodule) ∈ E.toSubmodule := hx
    rw [hE] at he
    change (⟨y, hy⟩ : A.toSubmodule) ∈ (⊥ : Submodule ℂ A.toSubmodule) at he
    rw [Submodule.mem_bot] at he
    have hy0 : y = 0 := congrArg Subtype.val he
    rw [hy0, map_zero]
  refine ⟨hd, ?_⟩
  have hdim : finrank ℂ A.toSubmodule ≤ finrank ℂ (A.toSubmodule.map T) := by
    let e := Submodule.equivMapOfInjective T hTinj A.toSubmodule
    have hi := (Module.finBasis ℂ A.toSubmodule).linearIndependent.map_of_surjective_injectiveₛ
      (starRingEnd ℂ) e.toLinearMap.toAddMonoidHom (starRingEnd ℂ).surjective e.injective
      e.toLinearMap.map_smulₛₗ
    simpa using hi.fintype_card_le_finrank
  rw [two_mul]
  exact (Nat.add_le_add_left hdim _).trans (Submodule.finrank_add_finrank_le_of_disjoint hd)

end TimeReversal
end Coelestis.Symmetry
