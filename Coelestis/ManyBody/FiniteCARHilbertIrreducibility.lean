import Coelestis.ManyBody.FiniteCARMajoranaUniversal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MB-02 · Irreducibility in the finite-mode CAR multiplicity decomposition

A nonzero complex Hilbert space carries finitely many bounded, self-adjoint
Majorana generators squaring to the identity and anticommuting in distinct
labels. Given a unitary intertwiner with the Jordan–Wigner matrices on the
finite occupation index and acting identically on each multiplicity copy,
the closed invariant subspaces are trivial exactly when the multiplicity
space is one-dimensional.

The ordered Majorana monomials span the full matrix algebra. Matrix units
then extract each coordinate and move it to any other. Conversely a proper
closed subspace of the multiplicity space gives a proper closed invariant
subspace in the Hilbert sum by imposing that condition on every coordinate.

Catalogue id MB-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

/-- A nonzero finite-mode representation is irreducible exactly at multiplicity one. -/
theorem finite_car_irreducible_iff_multiplicity_one {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (c : MajoranaIndex n → (H →L[ℂ] H)) (hStar : ∀ a, star (c a) = c a)
    (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a))
    (K : Submodule ℂ H) (U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : FockIndex n => K))
    (hU : ∀ a x i, U (c a x) i = ∑ j, majorana a i j • U x j) :
    (∀ S : Submodule ℂ H, IsClosed (S : Set H) →
      (∀ a x, x ∈ S → c a x ∈ S) → S = ⊥ ∨ S = ⊤) ↔
    ∃ k : K, k ≠ 0 ∧ ∀ w : K, ∃ z : ℂ, z • k = w := by
  classical
  let coordinate (i : FockIndex n) : H →ₗ[ℂ] K :=
    (PiLp.projₗ 2 (fun _ : FockIndex n => K) i :
      PiLp 2 (fun _ : FockIndex n => K) →ₗ[ℂ] K).comp U.toLinearEquiv.toLinearMap
  have hEval (x : H) (i : FockIndex n) : coordinate i x = U x i := rfl
  have hNonzero (x : H) (hx : x ≠ 0) : ∃ i, U x i ≠ 0 := by
    by_contra! h
    apply hx
    apply U.injective
    apply PiLp.ext
    intro i
    simpa using h i
  constructor
  · intro hIrred
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    obtain ⟨p, hp⟩ := hNonzero x hx
    let k : K := U x p
    let L : Submodule ℂ K := ℂ ∙ k
    let S : Submodule ℂ H := ⨅ i, L.comap (coordinate i)
    have hMem (y : H) : y ∈ S ↔ ∀ i, U y i ∈ L := by
      simp only [S, Submodule.mem_iInf, Submodule.mem_comap, hEval]
    have hClosed : IsClosed (S : Set H) := by
      have hSet : (S : Set H) = ⋂ i, (fun y : H => U y i) ⁻¹' (L : Set K) := by
        ext y
        simp [hMem]
      rw [hSet]
      exact isClosed_iInter fun i => L.isClosed_of_finiteDimensional.preimage
        ((PiLp.continuous_apply 2 _ i).comp U.continuous)
    have hStable (a : MajoranaIndex n) (y : H) (hy : y ∈ S) : c a y ∈ S := by
      rw [hMem]
      intro i
      rw [hU]
      exact L.sum_mem fun j _ => L.smul_mem _ ((hMem y).1 hy j)
    have hSingle (w : K) (hw : w ∈ L) : U.symm (PiLp.single 2 p w) ∈ S := by
      rw [hMem]
      intro i
      rw [U.apply_symm_apply]
      by_cases hip : i = p
      · subst i
        simpa using hw
      · rw [PiLp.single_eq_of_ne _ hip]
        exact L.zero_mem
    have hSNonzero : S ≠ ⊥ := by
      intro hBot
      have hkMem : k ∈ L := Submodule.mem_span_singleton_self k
      have hs := hSingle k hkMem
      rw [hBot, Submodule.mem_bot] at hs
      have h := congrArg (coordinate p) hs
      simp only [hEval, U.apply_symm_apply, PiLp.single_eq_same, map_zero, PiLp.zero_apply] at h
      exact hp h
    have hTop := (hIrred S hClosed hStable).resolve_left hSNonzero
    refine ⟨k, hp, fun w => Submodule.mem_span_singleton.mp ?_⟩
    have hw : U.symm (PiLp.single 2 p w) ∈ S := by simp [hTop]
    simpa using (hMem _).1 hw p
  · rintro ⟨k, _, hLine⟩ S _hSClosed hStable
    by_cases hBot : S = ⊥
    · exact Or.inl hBot
    right
    obtain ⟨x, hxS, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBot
    obtain ⟨p, hp⟩ := hNonzero x hx
    obtain ⟨φ, hφ, _⟩ := finite_car_existsUnique_starAlgHom c hStar hSquare hAnti
    have hWord (l : List (MajoranaIndex n)) :
        ∀ y : H, y ∈ S → φ (l.map majorana).prod y ∈ S := by
      induction l with
      | nil => simp
      | cons a l ih =>
          intro y hy
          rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, hφ]
          exact hStable a _ (ih y hy)
    have hMatrixStable (M : Matrix (FockIndex n) (FockIndex n) ℂ) (y : H) (hy : y ∈ S) :
        φ M y ∈ S := by
      have h := monomialBasis.sum_repr M
      simp only [monomialBasis_apply] at h
      rw [← h, map_sum, sum_apply]
      apply S.sum_mem
      intro J _
      rw [map_smul]
      exact S.smul_mem _ (hWord (labels J) y hy)
    have hWordAction (l : List (MajoranaIndex n)) (y : H) (i : FockIndex n) :
        U (φ (l.map majorana).prod y) i =
          ∑ j, (l.map majorana).prod i j • U y j := by
      induction l generalizing y i with
      | nil =>
          simp [Matrix.one_apply, Finset.sum_ite_eq, ite_smul]
      | cons a l ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp,
            hφ, hU, ih, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
    have hAction (M : Matrix (FockIndex n) (FockIndex n) ℂ) (y : H) (i : FockIndex n) :
        U (φ M y) i = ∑ j, M i j • U y j := by
      have h := monomialBasis.sum_repr M
      simp only [monomialBasis_apply] at h
      rw [← h]
      calc
        _ = ∑ J, monomialBasis.repr M J • U (φ (monomial J) y) i := by
          change coordinate i (φ (∑ J, monomialBasis.repr M J • monomial J) y) =
            ∑ J, monomialBasis.repr M J • coordinate i (φ (monomial J) y)
          simp only [map_sum, sum_apply, map_smul, smul_apply]
        _ = _ := by
          simp only [monomial, hWordAction, Finset.smul_sum, smul_smul, Matrix.sum_apply,
            Matrix.smul_apply, Finset.sum_smul, smul_eq_mul]
          exact Finset.sum_comm
    have hUnit (i : FockIndex n) :
        U (φ (Matrix.single i p 1) x) = PiLp.single 2 i (U x p) := by
      apply PiLp.ext
      intro j
      rw [hAction]
      by_cases hji : j = i
      · subst j
        simp [Matrix.single, Finset.sum_ite_eq, ite_smul]
      · simp [Matrix.single, hji, Ne.symm hji]
    obtain ⟨z, hz⟩ := hLine (U x p)
    have hzNonzero : z ≠ 0 := fun e => hp (by simpa [e] using hz.symm)
    have hAllMultiples (w : K) : ∃ t : ℂ, t • U x p = w := by
      obtain ⟨s, hs⟩ := hLine w
      refine ⟨s / z, ?_⟩
      rw [← hz, smul_smul, div_mul_cancel₀ _ hzNonzero, hs]
    rw [eq_top_iff]
    intro y _
    choose t ht using fun i : FockIndex n => hAllMultiples (U y i)
    let v : FockIndex n → H := fun i => t i • φ (Matrix.single i p 1) x
    have hv (i : FockIndex n) : v i ∈ S :=
      S.smul_mem _ (hMatrixStable _ _ hxS)
    have hy : y = ∑ i, v i := by
      apply U.injective
      apply PiLp.ext
      intro j
      change coordinate j y = coordinate j (∑ i, v i)
      rw [map_sum, Finset.sum_eq_single j]
      · simp [v, hEval, hUnit, PiLp.smul_apply, ht]
      · intro i _ hij
        simp [v, hEval, hUnit, PiLp.smul_apply, Ne.symm hij]
      · simp
    rw [hy]
    exact S.sum_mem fun i _ => hv i

end Coelestis.ManyBody
