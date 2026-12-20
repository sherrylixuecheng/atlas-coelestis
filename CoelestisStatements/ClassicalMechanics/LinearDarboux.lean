import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# CM-38 · Linear Darboux theorem: symplectic bases

Let `V` be a finite-dimensional vector space over a field `K` and `B` a bilinear form on `V`
that is alternating (`B x x = 0`) and nondegenerate. Then `dim V = 2n` is even and `V` has a
basis `(q₁, …, qₙ, p₁, …, pₙ)` in which the Gram matrix of `B` is Mathlib's standard
`Matrix.J = [[0, -1], [1, 0]]`, i.e. `B(qᵢ, qⱼ) = B(pᵢ, pⱼ) = 0`, `B(pᵢ, qⱼ) = δᵢⱼ`. In the
coordinates `(q, p)` dual to this basis, `B = Σᵢ dpᵢ ∧ dqᵢ`.

This is the linear-algebra (pointwise) version of Darboux's theorem, the base case of the
manifold theorem named by catalogue entry CM-25. Not covered: the local manifold statement
(a closed nondegenerate 2-form has local coordinates with `ω = Σ dpᵢ ∧ dqᵢ`) and the Moser
path method; Mathlib at the pinned version lacks the Poincaré lemma and smooth flows of
time-dependent vector fields that the proof needs.

**Proof sketch.** Induction on the dimension of a subspace `W` on which `B` is nondegenerate.
If `W ≠ 0`, pick `w ≠ 0` in `W` and `v ∈ W` with `B w v ≠ 0`; set `p = v`,
`q = -(B w v)⁻¹ • w`, so `B p q = 1`. The `B`-orthogonal of `{q, p}` inside `W` is a strictly
smaller subspace on which `B` is still nondegenerate, and every `z ∈ W` decomposes as
`z' + B(p, z) q - B(q, z) p` with `z'` in it. Prepend `(q, p)` to the family given by the
induction hypothesis. The pairing relations then give linear independence, so the family is a
basis of `V`.

Catalogue: CM-38 (linear base case of CM-25).
-/

namespace Coelestis.ClassicalMechanics

open Module Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Inductive core: on a subspace `W` where the alternating form `B` is nondegenerate there is
a family `(e, f)` in `W` with the Darboux relations spanning `W`. -/
private lemma exists_darboux_family_aux [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hAlt : B.IsAlt) (d : ℕ) :
    ∀ W : Submodule K V, finrank K W = d →
      (∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0) →
      ∃ (n : ℕ) (e f : Fin n → V), (∀ i, e i ∈ W) ∧ (∀ i, f i ∈ W) ∧
        (∀ i j, B (e i) (e j) = 0) ∧ (∀ i j, B (f i) (f j) = 0) ∧
        (∀ i j, B (f i) (e j) = if i = j then 1 else 0) ∧
        W ≤ Submodule.span K (Set.range (Sum.elim e f)) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W hd hNondegW
  by_cases hW : W = ⊥
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    rw [hW]; exact bot_le
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨v, hvW, hwv⟩ : ∃ v ∈ W, B w v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (hNondegW w hwW hcon)
  set c := B w v with hc
  set f0 := v
  set e0 := (-c⁻¹) • w with he0
  have hAltApp : ∀ x y, B x y = -B y x := fun x y => (LinearMap.BilinForm.IsAlt.neg_eq hAlt y x).symm
  have he0W : e0 ∈ W := W.smul_mem _ hwW
  have hf0e0 : B f0 e0 = 1 := by
    simp only [he0, map_smul, smul_eq_mul]
    rw [hAltApp v w, ← hc]; field_simp
  have he0f0 : B e0 f0 = -1 := by rw [hAltApp, hf0e0]
  have he0e0 : B e0 e0 = 0 := hAlt e0
  have hf0f0 : B f0 f0 = 0 := hAlt f0
  set W' : Submodule K V := W ⊓ (LinearMap.ker (B e0) ⊓ LinearMap.ker (B f0)) with hW'
  have memW' : ∀ x, x ∈ W' ↔ x ∈ W ∧ B e0 x = 0 ∧ B f0 x = 0 := by
    intro x; simp [hW', Submodule.mem_inf, LinearMap.mem_ker]
  have hW'le : W' ≤ W := inf_le_left
  have hlt : W' < W := by
    refine lt_of_le_of_ne hW'le fun heq => ?_
    have : e0 ∈ W' := heq ▸ he0W
    have := ((memW' e0).1 this).2.2
    rw [hf0e0] at this; exact one_ne_zero this
  have hdlt : finrank K W' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  -- projection onto `W'`
  have proj : ∀ z ∈ W, z - B f0 z • e0 + B e0 z • f0 ∈ W' := by
    intro z hz
    refine (memW' _).2 ⟨?_, ?_, ?_⟩
    · exact W.add_mem (W.sub_mem hz (W.smul_mem _ he0W)) (W.smul_mem _ hvW)
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, he0e0, he0f0]; ring
    · simp only [map_add, map_sub, map_smul, smul_eq_mul, hf0e0, hf0f0]; ring
  have hNondegW' : ∀ x ∈ W', (∀ y ∈ W', B x y = 0) → x = 0 := by
    intro x hx hxy
    obtain ⟨hxW, hex, hfx⟩ := (memW' x).1 hx
    refine hNondegW x hxW fun z hz => ?_
    have h := hxy _ (proj z hz)
    simp only [map_add, map_sub, map_smul, smul_eq_mul] at h
    rw [hAltApp x e0, hAltApp x f0, hex, hfx] at h
    simpa using h
  obtain ⟨n, e, f, heW, hfW, hee, hff, hfe, hspan⟩ := ih _ hdlt W' rfl hNondegW'
  have hW'rel : ∀ x ∈ W', B e0 x = 0 ∧ B f0 x = 0 ∧ B x e0 = 0 ∧ B x f0 = 0 := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := (memW' x).1 hx
    exact ⟨h1, h2, by rw [hAltApp, h1, neg_zero], by rw [hAltApp, h2, neg_zero]⟩
  refine ⟨n + 1, Fin.cons e0 e, Fin.cons f0 f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simpa using he0W
    · simpa using hW'le (heW i)
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hvW
    · simpa using hW'le (hfW i)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using he0e0
    · simpa using (hW'rel _ (heW j)).1
    · simpa using (hW'rel _ (heW i)).2.2.1
    · simpa using hee i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hf0f0
    · simpa using (hW'rel _ (hfW j)).2.1
    · simpa using (hW'rel _ (hfW i)).2.2.2
    · simpa using hff i j
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hf0e0
    · simpa [(Fin.succ_ne_zero j).symm] using (hW'rel _ (heW j)).2.1
    · simpa [Fin.succ_ne_zero i] using (hW'rel _ (hfW i)).2.2.1
    · simpa [Fin.succ_inj] using hfe i j
  · intro z hz
    set S := Set.range (Sum.elim (Fin.cons e0 e : Fin (n + 1) → V) (Fin.cons f0 f))
    have hsub : Set.range (Sum.elim e f) ⊆ S := by
      rintro _ ⟨k, rfl⟩
      cases k with
      | inl k => exact ⟨Sum.inl k.succ, by simp⟩
      | inr k => exact ⟨Sum.inr k.succ, by simp⟩
    have he0S : e0 ∈ Submodule.span K S :=
      Submodule.subset_span ⟨Sum.inl 0, by simp⟩
    have hf0S : f0 ∈ Submodule.span K S :=
      Submodule.subset_span ⟨Sum.inr 0, by simp⟩
    have hz' := Submodule.span_mono hsub (hspan (proj z hz))
    have hdecomp : z = (z - B f0 z • e0 + B e0 z • f0) + B f0 z • e0 - B e0 z • f0 := by abel
    rw [hdecomp]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hz' (Submodule.smul_mem _ _ he0S))
      (Submodule.smul_mem _ _ hf0S)

/-- **Linear Darboux theorem.** A nondegenerate alternating bilinear form on a
finite-dimensional vector space has a basis indexed by `Fin n ⊕ Fin n` (coordinates `(q, p)`)
in which its Gram matrix is the standard symplectic matrix `J = [[0, -1], [1, 0]]`, and the
dimension is `2n`. -/
theorem exists_darboux_basis [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hAlt : B.IsAlt) (hNondeg : B.Nondegenerate) :
    ∃ n : ℕ, finrank K V = 2 * n ∧
      ∃ b : Basis (Fin n ⊕ Fin n) K V, LinearMap.BilinForm.toMatrix b B = J (Fin n) K := by
  have hAltApp : ∀ x y, B x y = -B y x := fun x y => (LinearMap.BilinForm.IsAlt.neg_eq hAlt y x).symm
  obtain ⟨n, e, f, -, -, hee, hff, hfe, hspan⟩ :=
    exists_darboux_family_aux B hAlt _ ⊤ rfl fun x _ hx => hNondeg.1 x fun y => hx y trivial
  have hef : ∀ i j, B (e i) (f j) = -(if j = i then 1 else 0) := fun i j => by
    rw [hAltApp, hfe]
  have hli : LinearIndependent K (Sum.elim e f) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    cases k with
    | inl k =>
      have h := congrArg (B (f k)) hg
      simpa [map_sum, Fintype.sum_sum_type, hff, hfe] using h
    | inr k =>
      have h := congrArg (B (e k)) hg
      simpa [map_sum, Fintype.sum_sum_type, hee, hef] using h
  let b := Basis.mk hli hspan
  refine ⟨n, ?_, b, ?_⟩
  · rw [finrank_eq_card_basis b]; simp [two_mul]
  · ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    cases i <;> cases j <;>
      simp [b, J, Basis.mk_apply, hee, hff, hfe, hef, Matrix.one_apply, eq_comm]

/-- A finite-dimensional vector space carrying a nondegenerate alternating bilinear form (a
symplectic vector space) has even dimension. -/
theorem finrank_even_of_symplectic [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (hAlt : B.IsAlt) (hNondeg : B.Nondegenerate) : Even (finrank K V) := by
  obtain ⟨n, hn, -⟩ := exists_darboux_basis B hAlt hNondeg
  exact ⟨n, by rw [hn]; ring⟩

end Coelestis.ClassicalMechanics
