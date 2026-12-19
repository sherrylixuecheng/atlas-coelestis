import Coelestis.ManyBody.FermionicAntiunitaryPairs

/-!
# MB-19 · Orthonormal basis of antiunitary pairs

For a finite-dimensional space with an antiunitary J squaring to −1, split
off one orthonormal pair and recur on its invariant orthogonal complement.
The resulting basis fills the entire space. In this basis J has identical
two-dimensional skew blocks followed by coordinate conjugation. The input
can be a single normalized positive fermionic singular-value block.
-/

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix
namespace Coelestis.ManyBody

universe u

/-- A quaternionic antiunitary structure has a complete orthonormal basis
whose consecutive pairs are `(v, J v)`. -/
theorem fermionic_antiunitary_paired_basis
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (J : E →ₗ⋆[ℂ] E) (hinner : ∀ x y, ⟪J x, J y⟫_ℂ = star ⟪x, y⟫_ℂ)
    (hsq : ∀ x, J (J x) = -x) :
    ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ E),
      2 * k = Module.finrank ℂ E ∧
        ∀ i : Fin k, J (w (i, 0)) = w (i, 1) ∧ J (w (i, 1)) = -w (i, 0) := by
  classical
  have go (n : ℕ) : ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [FiniteDimensional ℂ F] (T : F →ₗ⋆[ℂ] F),
      Module.finrank ℂ F = n →
      (∀ x y, ⟪T x, T y⟫_ℂ = star ⟪x, y⟫_ℂ) →
      (∀ x, T (T x) = -x) →
      ∃ (k : ℕ) (v : Fin k × Fin 2 → F),
        Orthonormal ℂ v ∧ 2 * k = n ∧
          ∀ i : Fin k, T (v (i, 0)) = v (i, 1) ∧ T (v (i, 1)) = -v (i, 0) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro F _ _ _ T hrank hT hT₂
      by_cases hn : n = 0
      · subst n
        refine ⟨0, fun p => Fin.elim0 p.1, orthonormal_iff_ite.mpr ?_, by simp [hn], ?_⟩
        · intro p
          exact Fin.elim0 p.1
        · intro i
          exact i.elim0
      haveI : Nontrivial F := Module.finrank_pos_iff.mp (by rw [hrank]; exact Nat.pos_of_ne_zero hn)
      obtain ⟨x, hx⟩ := exists_ne (0 : F)
      let a := NormedSpace.normalize x
      have ha : ‖a‖ = 1 := NormedSpace.norm_normalize hx
      let V := fermionicPairPlane T a
      let K := Vᗮ
      obtain ⟨hdim, S, hS, hSinner, hS₂⟩ := fermionic_pair_complement_step T hT hT₂ a ha
      change Module.finrank ℂ K + 2 = Module.finrank ℂ F at hdim
      have hlt : Module.finrank ℂ K < n := by omega
      obtain ⟨k, z, hz, hk, hpair⟩ := ih _ hlt K S rfl hSinner hS₂
      let q : Fin 2 → F := ![a, T a]
      obtain ⟨hq, hq₀, hq₁⟩ := fermionic_canonical_pair T hT hT₂ a ha
      have hmem (j : Fin 2) : q j ∈ V := by
        change q j ∈ Submodule.span ℂ ({a, T a} : Set F)
        apply Submodule.subset_span
        fin_cases j <;> simp [q]
      have hcross (j : Fin 2) (p : Fin k × Fin 2) : ⟪q j, (z p : F)⟫_ℂ = 0 :=
        (V.mem_orthogonal (z p : F)).mp (z p).property (q j) (hmem j)
      let v : Fin (k + 1) × Fin 2 → F :=
        fun p => Fin.cases (q p.2) (fun i => (z (i, p.2) : F)) p.1
      refine ⟨k + 1, v, orthonormal_iff_ite.mpr ?_, by omega, ?_⟩
      · rintro ⟨i, a'⟩ ⟨j, b'⟩
        refine Fin.cases ?_ (fun i' => ?_) i <;>
          refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [v] using (orthonormal_iff_ite.mp hq) a' b'
        · simpa [v, Ne.symm (Fin.succ_ne_zero j')] using hcross a' (j', b')
        · simpa [v, Fin.succ_ne_zero i'] using inner_eq_zero_symm.mp (hcross b' (i', a'))
        · simpa [v, Submodule.coe_inner] using
            (orthonormal_iff_ite.mp hz) (i', a') (j', b')
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact ⟨hq₀, hq₁⟩
        · refine ⟨?_, ?_⟩
          · change T (z (i', 0) : F) = (z (i', 1) : F)
            rw [← hS, (hpair i').1]
          · change T (z (i', 1) : F) = -(z (i', 0) : F)
            rw [← hS, (hpair i').2] <;> rfl
  obtain ⟨k, v, hv, hk, hpair⟩ := go (Module.finrank ℂ E) E J rfl hinner hsq
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    exact hk
  let w := OrthonormalBasis.mk hv hspan.ge
  have hw : (w : Fin k × Fin 2 → E) = v := OrthonormalBasis.coe_mk hv hspan.ge
  refine ⟨k, w, hk, ?_⟩
  simpa only [hw] using hpair

/-- Every normalized skew-unitary block is entirely covered by canonical
pairs. Its full antiunitary coefficient matrix is block diagonal. -/
theorem fermionic_skew_unitary_paired_basis
    {ι : Type u} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : Aᴴ * A = 1) (hskew : Aᵀ = -A) :
    ∃ (k : ℕ) (w : OrthonormalBasis (Fin k × Fin 2) ℂ (EuclideanSpace ℂ ι)),
      2 * k = Fintype.card ι ∧
      ∀ (i j : Fin k) (a b : Fin 2),
        ⟪w (i, a), fermionicSkewConj A (w (j, b))⟫_ℂ =
          if i = j then (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) a b else 0 := by
  obtain ⟨k, w, hk, hp⟩ := fermionic_antiunitary_paired_basis (fermionicSkewConj A)
    (fermionic_skew_conj_inner A hA) (fermionic_skew_conj_square A hA hskew)
  refine ⟨k, w, ?_, ?_⟩
  · simpa only [finrank_euclideanSpace] using hk
  intro i j a b
  have hg := orthonormal_iff_ite.mp w.orthonormal
  fin_cases a <;> fin_cases b <;>
    by_cases hij : i = j <;>
    simp [(hp j).1, (hp j).2, inner_neg_right, hg, hij]

end Coelestis.ManyBody
