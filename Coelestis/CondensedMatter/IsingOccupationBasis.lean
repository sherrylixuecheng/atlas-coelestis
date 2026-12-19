import Coelestis.CondensedMatter.IsingOccupationSpectrum

/-!
# CD-24 · Occupation multiplicities, including zero modes

In the 2^n dimensional Fock representation each sign word contributes
one independent vector. Distinguish words by a single occupation operator,
even if the total energies agree. The characteristic polynomial therefore
counts every word once, with repeated factors for coincident energies.
-/

set_option autoImplicit false
open Matrix Polynomial
namespace Coelestis.CondensedMatter

/-- Sign convention for a mode label. -/
noncomputable def isingModeSign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

private theorem joint_words_independent {n : ℕ} {d : Type*} [Fintype d]
    (T : Fin n → Matrix d d ℂ) (v : (Fin n → Fin 2) → d → ℂ)
    (hv : ∀ a, v a ≠ 0)
    (he : ∀ a j, T j *ᵥ v a = isingModeSign (a j) • v a) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro c hc
    rw [Finset.sum_insert ha] at hc
    have hrest : ∀ b ∈ S, c b = 0 := by
      intro b hb
      have hne : b ≠ a := fun h => ha (h ▸ hb)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      let f := fun w : Fin n → Fin 2 => c w * (isingModeSign (w j) - isingModeSign (a j))
      have hf : ∑ w ∈ S, f w • v w = 0 := by
        have h := congrArg (fun z => T j *ᵥ z - isingModeSign (a j) • z) hc
        simp only [mulVec_add, mulVec_sum, mulVec_smul, he, smul_add, Finset.smul_sum,
          smul_smul, mulVec_zero, smul_zero, sub_zero] at h
        rw [mul_comm (isingModeSign (a j)) (c a), add_sub_add_left_eq_sub] at h
        simpa only [f, mul_sub, sub_smul, Finset.sum_sub_distrib,
          mul_comm (isingModeSign (a j))] using h
      have hdiff : isingModeSign (b j) - isingModeSign (a j) ≠ 0 := by
        generalize b j = u at hj ⊢
        generalize a j = t at hj ⊢
        fin_cases u <;> fin_cases t <;> norm_num [isingModeSign] at hj <;> norm_num [isingModeSign]
      exact (mul_eq_zero.mp (ih f hf b hb)).resolve_right hdiff
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [Finset.sum_eq_zero (fun w hw => by rw [hrest w hw, zero_smul]), add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hv _)
    · exact hrest b hb

/-- Exact many-body characteristic polynomial in a canonical Majorana frame. -/
theorem ising_occupation_charpoly {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (hd : Fintype.card d = 2 ^ n)
    (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)) (ω : Fin n → ℂ) :
    (∑ j, ω j • isingOccupation (G (Sum.inl j)) (G (Sum.inr j))).charpoly =
      ∏ a : Fin n → Fin 2, (X - C (∑ j, ω j * isingModeSign (a j))) := by
  classical
  let T := fun j => isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
  let H := ∑ j, ω j • T j
  let energy := fun a : Fin n → Fin 2 => ∑ j, ω j * isingModeSign (a j)
  have hw (a : Fin n → Fin 2) : ∃ y : d → ℂ, y ≠ 0 ∧
      ∀ j, T j *ᵥ y = isingModeSign (a j) • y := by
    apply ising_joint_occupation_witness G hsq hanti (fun j => isingModeSign (a j))
    intro j
    unfold isingModeSign
    split <;> simp
  choose v hv he using hw
  have hli := joint_words_independent T v hv he
  have hdim : Fintype.card (Fin n → Fin 2) = Module.finrank ℂ (d → ℂ) := by
    rw [Module.finrank_pi, hd, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hdim
  have hb (a : Fin n → Fin 2) : H.mulVecLin (b a) = energy a • b a := by
    have ha : b a = v a := by simp [b]
    rw [ha]
    change (∑ j, ω j • T j) *ᵥ v a = (∑ j, ω j * isingModeSign (a j)) • v a
    rw [sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mulVec, he, smul_smul]
  have hdiag : LinearMap.toMatrix b b H.mulVecLin = diagonal energy := by
    ext a c
    rw [LinearMap.toMatrix_apply, hb, map_smul, Module.Basis.repr_self]
    by_cases hac : a = c
    · subst c
      simp
    · simp [diagonal_apply, hac, Ne.symm hac]
  change H.charpoly = ∏ a, (X - C (energy a))
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix H.mulVecLin b,
    hdiag, Matrix.charpoly_diagonal]

end Coelestis.CondensedMatter
