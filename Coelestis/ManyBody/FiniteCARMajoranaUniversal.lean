import FermionicLean.Fock.Monomial
import Mathlib.Algebra.Star.StarAlgHom

/-!
# MB-02 · The universal unital star algebra of finitely many fermionic modes

Take two self-adjoint Majorana generators per fermionic mode. Assume each generator
squares to the identity and distinct generators anticommute. The Jordan–Wigner
matrices then determine a unique unital complex star-algebra homomorphism into
the given algebra sending each matrix to its specified generator.

The argument uses the ordered Majorana monomial basis of the full matrix algebra.
The signs in reordering products follow from the two stated relations.
The number of fermionic modes is finite, including zero.

Catalogue id MB-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

private def majoranaWord {n : ℕ} {A : Type*} [Monoid A]
    (c : MajoranaIndex n → A) (l : List (MajoranaIndex n)) : A :=
  (l.map c).prod

private lemma majoranaWord_cons {n : ℕ} {A : Type*} [Monoid A]
    (c : MajoranaIndex n → A) (a : MajoranaIndex n) (l : List (MajoranaIndex n)) :
    majoranaWord c (a :: l) = c a * majoranaWord c l := rfl

private lemma canonical_star {n : ℕ} (a : MajoranaIndex n) :
    star (majorana a) = majorana a := majorana_conjTranspose a

/-- Normalize against the canonical word and the target word at the same time. -/
private lemma normalize_generator {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (c : MajoranaIndex n → A) (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a))
    (a : MajoranaIndex n) (l : List (MajoranaIndex n))
    (hl : l.Pairwise fun b d => finSumFinEquiv b < finSumFinEquiv d) :
    ∃ (ε : ℂ) (r : List (MajoranaIndex n)),
      (r.Pairwise fun b d => finSumFinEquiv b < finSumFinEquiv d) ∧
      (∀ b ∈ r, b = a ∨ b ∈ l) ∧
      majorana a * majoranaWord majorana l = ε • majoranaWord majorana r ∧
      c a * majoranaWord c l = ε • majoranaWord c r := by
  induction l with
  | nil =>
      exact ⟨1, [a], by simp, by simp,
        by simp [majoranaWord], by simp [majoranaWord]⟩
  | cons b l ih =>
      obtain ⟨hbl, hTail⟩ := List.pairwise_cons.mp hl
      rcases lt_trichotomy (finSumFinEquiv a) (finSumFinEquiv b) with hab | hab | hba
      · refine ⟨1, a :: b :: l, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hbl, hTail⟩⟩,
          by simp, by simp [majoranaWord_cons], by simp [majoranaWord_cons]⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hab
        · exact hab.trans (hbl d hd)
      · have e : a = b := finSumFinEquiv.injective hab
        subst b
        refine ⟨1, l, hTail, fun d hd => Or.inr (List.mem_cons_of_mem _ hd), ?_, ?_⟩
        · rw [majoranaWord_cons, ← mul_assoc, majorana_mul_self, one_mul, one_smul]
        · rw [majoranaWord_cons, ← mul_assoc, hSquare, one_mul, one_smul]
      · have hne : a ≠ b := fun e => (ne_of_lt hba) (congrArg finSumFinEquiv e).symm
        obtain ⟨ε, r, hr, hmem, hcan, hc⟩ := ih hTail
        refine ⟨-ε, b :: r, List.pairwise_cons.mpr ⟨?_, hr⟩, ?_, ?_, ?_⟩
        · intro d hd
          rcases hmem d hd with rfl | hd
          · exact hba
          · exact hbl d hd
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact Or.inr (List.mem_cons_self ..)
          · exact (hmem d hd).imp_right (List.mem_cons_of_mem _)
        · rw [majoranaWord_cons, ← mul_assoc, majorana_mul_comm_of_ne hne.symm,
            neg_mul, mul_assoc, hcan, mul_smul_comm, neg_smul, majoranaWord_cons]
        · rw [majoranaWord_cons, ← mul_assoc, hAnti _ _ hne,
            neg_mul, mul_assoc, hc, mul_smul_comm, neg_smul, majoranaWord_cons]

private lemma star_word {n : ℕ} {A : Type*} [Monoid A] [StarMul A]
    (c : MajoranaIndex n → A) (hStar : ∀ a, star (c a) = c a)
    (l : List (MajoranaIndex n)) :
    star (majoranaWord c l) = majoranaWord c l.reverse := by
  induction l with
  | nil => simp [majoranaWord]
  | cons a l ih =>
      rw [majoranaWord_cons, star_mul, hStar, ih, List.reverse_cons]
      simp [majoranaWord]

/-- A finite Majorana family factors uniquely through the Jordan–Wigner full matrix algebra. -/
theorem finite_car_existsUnique_starAlgHom {n : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (c : MajoranaIndex n → A) (hStar : ∀ a, star (c a) = c a)
    (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a)) :
    ∃! φ : Matrix (FockIndex n) (FockIndex n) ℂ →⋆ₐ[ℂ] A,
      ∀ a, φ (majorana a) = c a := by
  classical
  let b := (monomialBasis : Module.Basis (Finset (MajoranaIndex n)) ℂ
    (Matrix (FockIndex n) (FockIndex n) ℂ))
  let f : Matrix (FockIndex n) (FockIndex n) ℂ →ₗ[ℂ] A :=
    b.constr ℂ fun S => majoranaWord c (labels S)
  have hBasis (S : Finset (MajoranaIndex n)) :
      f (monomial S) = majoranaWord c (labels S) := by
    rw [← monomialBasis_apply]
    exact b.constr_basis ℂ _ _
  have hOne : f 1 = 1 := by
    rw [← monomial_empty, hBasis, labels_empty]
    rfl
  have hGenBasis (a : MajoranaIndex n) (S : Finset (MajoranaIndex n)) :
      f (majorana a * monomial S) = c a * f (monomial S) := by
    obtain ⟨ε, r, hr, _, hcan, hc⟩ :=
      normalize_generator c hSquare hAnti a (labels S) (labels_pairwise S)
    have hlabels : labels r.toFinset = r := labels_eq_of_pairwise hr rfl
    have hcan' : majorana a * monomial S = ε • monomial r.toFinset := by
      rwa [monomial, monomial, hlabels]
    rw [hcan', map_smul, hBasis, hBasis, hlabels, hc]
  have hGenerator (a : MajoranaIndex n) (x : Matrix (FockIndex n) (FockIndex n) ℂ) :
      f (majorana a * x) = c a * f x := by
    have hx := b.sum_repr x
    change ∑ i, b.repr x i • monomialBasis i = x at hx
    simp only [monomialBasis_apply] at hx
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hx]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hGenBasis]
  have hWord (l : List (MajoranaIndex n)) (x : Matrix (FockIndex n) (FockIndex n) ℂ) :
      f (majoranaWord majorana l * x) = majoranaWord c l * f x := by
    induction l with
    | nil => simp [majoranaWord]
    | cons a l ih =>
        rw [majoranaWord_cons, majoranaWord_cons, mul_assoc, hGenerator, ih, mul_assoc]
  have hWordMap (l : List (MajoranaIndex n)) :
      f (majoranaWord majorana l) = majoranaWord c l := by
    simpa [hOne] using hWord l 1
  have hMul (x y : Matrix (FockIndex n) (FockIndex n) ℂ) :
      f (x * y) = f x * f y := by
    have hx := b.sum_repr x
    change ∑ i, b.repr x i • monomialBasis i = x at hx
    simp only [monomialBasis_apply] at hx
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hx]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hBasis]
    exact Finset.sum_congr rfl fun S _ => congrArg (fun z => b.repr x S • z) (hWord (labels S) y)
  have hMapStar (x : Matrix (FockIndex n) (FockIndex n) ℂ) :
      f (star x) = star (f x) := by
    have hx := b.sum_repr x
    change ∑ i, b.repr x i • monomialBasis i = x at hx
    simp only [monomialBasis_apply] at hx
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hx]
    simp only [star_sum, star_smul, map_sum, map_smul, hBasis]
    refine Finset.sum_congr rfl fun S _ => congrArg (fun z => star (b.repr x S) • z) ?_
    change f (star (majoranaWord majorana (labels S))) = star (majoranaWord c (labels S))
    rw [star_word majorana canonical_star, star_word c hStar, hWordMap]
  let φ : Matrix (FockIndex n) (FockIndex n) ℂ →⋆ₐ[ℂ] A :=
    { toFun := f
      map_one' := hOne
      map_mul' := hMul
      map_zero' := map_zero f
      map_add' := map_add f
      commutes' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hOne]
      map_star' := hMapStar }
  refine ⟨φ, ?_, ?_⟩
  · intro a
    change f (majorana a) = c a
    have ha := hGenerator a 1
    simpa [hOne] using ha
  · intro ψ hψ
    have hψWord (l : List (MajoranaIndex n)) :
        ψ (majoranaWord majorana l) = majoranaWord c l := by
      induction l with
      | nil => simp [majoranaWord]
      | cons a l ih => rw [majoranaWord_cons, majoranaWord_cons, map_mul, hψ, ih]
    apply StarAlgHom.ext
    intro x
    have heq : ψ.toAlgHom.toLinearMap = f := b.ext fun S => by
      change ψ (monomialBasis S) = f (monomialBasis S)
      rw [monomialBasis_apply, hBasis]
      exact hψWord (labels S)
    exact DFunLike.congr_fun heq x

end Coelestis.ManyBody
