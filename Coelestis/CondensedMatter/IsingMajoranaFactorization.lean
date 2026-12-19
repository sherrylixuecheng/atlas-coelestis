import Coelestis.CondensedMatter.IsingOccupationBasis
import Coelestis.CondensedMatter.TransverseIsingJordanWigner

/-!
# CD-24 · Spectrum transport under a Majorana coefficient factorization

Orthogonal changes of the two Majorana families preserve the Clifford
relations. An entrywise factorization (A = U,\mathrm{diag}(\omega),V^T)
then gives the exact signed-sum energy spectrum of the original quadratic
Hamiltonian. The orthogonal factors and their diagonal coefficients are
explicit inputs. This result also applies to singular factorizations.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace Coelestis.CondensedMatter

private theorem ising_clifford_combinations {ι d : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] (G : ι → Matrix d d ℂ)
    (hG : ∀ i j, G i * G j + G j * G i = (if i = j then 2 else 0 : ℂ) • (1 : Matrix d d ℂ))
    (u v : ι → ℂ) :
    (∑ i, u i • G i) * (∑ j, v j • G j) +
        (∑ j, v j • G j) * (∑ i, u i • G i) =
      (2 * ∑ i, u i * v i) • (1 : Matrix d d ℂ) := by
  have hprod (i j : ι) :
      (u i • G i) * (v j • G j) + (v j • G j) * (u i • G i) =
        if i = j then (2 * (u i * v i)) • (1 : Matrix d d ℂ) else 0 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm (v j) (u i), ← smul_add, hG]
    split_ifs with h
    · subst j
      rw [smul_smul, mul_comm (u i * v i)]
    · rw [zero_smul, smul_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j i => (u i • G i) * (v j • G j))]
  simp only [← Finset.sum_add_distrib, hprod, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.mul_sum, Finset.sum_smul]

/-- The left/right mixed Majorana quadratic Hamiltonian in the occupation sign convention. -/
noncomputable def isingMixedMajorana {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ :=
  ∑ i, ∑ j, A i j • isingOccupation (Fermionic.majorana (Sum.inl i))
    (Fermionic.majorana (Sum.inr j))

set_option maxHeartbeats 800000 in
private theorem ising_frame_factorization {n : ℕ}
    (A U V : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℂ)
    (hU : ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0)
    (hV : ∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0)
    (hA : ∀ i k, A i k = ∑ j, ω j * (U i j * V k j)) :
    ∃ G : Fin n ⊕ Fin n → Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ,
      (∀ a, G a * G a = 1) ∧
      (∀ a b, a ≠ b → G a * G b = -(G b * G a)) ∧
      (∑ j, ω j • isingOccupation (G (Sum.inl j)) (G (Sum.inr j))) =
        isingMixedMajorana A := by
  classical
  let c : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℂ :=
    fun a b => Sum.elim
      (fun j => Sum.elim (fun i => U i j) (fun _ => 0) b)
      (fun j => Sum.elim (fun _ => 0) (fun i => V i j) b) a
  have hc (a b : Fin n ⊕ Fin n) :
      ∑ i, c a i * c b i = if a = b then 1 else 0 := by
    cases a <;> cases b <;> simp [Fintype.sum_sum_type, c, hU, hV]
  let G := fun a => ∑ i, c a i • Fermionic.majorana i
  have hG (a b : Fin n ⊕ Fin n) :
      G a * G b + G b * G a =
        (2 * (if a = b then 1 else 0) : ℂ) •
          (1 : Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ) := by
    rw [← hc]
    exact ising_clifford_combinations Fermionic.majorana Fermionic.majorana_anticommute _ _
  have hs (a : Fin n ⊕ Fin n) : G a * G a = 1 := by
    have h := hG a a
    rw [if_pos rfl, mul_one] at h
    have htwo (X : Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ) :
        (2 : ℂ) • X = X + X := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    rw [← htwo] at h
    exact smul_right_injective (M := Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ)
      (show (2 : ℂ) ≠ 0 by norm_num) h
  have ha (a b : Fin n ⊕ Fin n) (hne : a ≠ b) : G a * G b = -(G b * G a) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [hne] using hG a b
  have hleft (j : Fin n) :
      G (Sum.inl j) = ∑ i, U i j • Fermionic.majorana (Sum.inl i) := by
    simp [G, c, Fintype.sum_sum_type]
  have hright (j : Fin n) :
      G (Sum.inr j) = ∑ i, V i j • Fermionic.majorana (Sum.inr i) := by
    simp [G, c, Fintype.sum_sum_type]
  have hH : (∑ j, ω j • isingOccupation (G (Sum.inl j)) (G (Sum.inr j))) =
      isingMixedMajorana A := by
    let f (i k j : Fin n) : Matrix (Fermionic.FockIndex n) (Fermionic.FockIndex n) ℂ :=
      (ω j * (U i j * V k j)) •
        isingOccupation (Fermionic.majorana (Sum.inl i)) (Fermionic.majorana (Sum.inr k))
    calc
      _ = ∑ j, ∑ k, ∑ i, f i k j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [f, isingOccupation, hleft, hright, Finset.sum_mul, Finset.mul_sum,
          Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        ring
      _ = ∑ j, ∑ i, ∑ k, f i k j :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm (f := fun k i => f i k j)
      _ = ∑ i, ∑ j, ∑ k, f i k j := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ j, f i k j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by simp only [f, isingMixedMajorana, hA, Finset.sum_smul]
  exact ⟨G, hs, ha, hH⟩

/-- Signed energy spectrum after factoring the physical coefficient matrix. -/
theorem ising_mixed_majorana_spectrum {n : ℕ}
    (A U V : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℂ)
    (hU : ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0)
    (hV : ∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0)
    (hA : ∀ i k, A i k = ∑ j, ω j * (U i j * V k j)) (E : ℂ) :
    (∃ x : Fermionic.FockIndex n → ℂ, x ≠ 0 ∧ isingMixedMajorana A *ᵥ x = E • x) ↔
      ∃ s : Fin n → ℂ, (∀ j, s j = 1 ∨ s j = -1) ∧ E = ∑ j, ω j * s j := by
  obtain ⟨G, hs, ha, hH⟩ := ising_frame_factorization A U V ω hU hV hA
  rw [← hH]
  exact ising_occupation_spectrum G hs ha ω E

/-- Multiplicities of all signed sums in the original spin representation. -/
theorem ising_mixed_majorana_charpoly {n : ℕ}
    (A U V : Matrix (Fin n) (Fin n) ℂ) (ω : Fin n → ℂ)
    (hU : ∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0)
    (hV : ∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0)
    (hA : ∀ i k, A i k = ∑ j, ω j * (U i j * V k j)) :
    (isingMixedMajorana A).charpoly =
      ∏ a : Fin n → Fin 2, (Polynomial.X -
        Polynomial.C (∑ j, ω j * isingModeSign (a j))) := by
  obtain ⟨G, hs, ha, hH⟩ := ising_frame_factorization A U V ω hU hV hA
  rw [← hH]
  exact ising_occupation_charpoly (by simp [Fermionic.FockIndex, Fintype.card_fun]) G hs ha ω

/-- The open-chain spin terms give a signed diagonal plus oriented bond entries. -/
theorem ising_open_chain_mixed_majorana {n : ℕ} (h : Fin n → ℂ)
    (J : Fin (n - 1) → ℂ)
    (left right : Fin (n - 1) → Fin n) (hNext : ∀ b, (right b).val = (left b).val + 1) :
    let A : Matrix (Fin n) (Fin n) ℂ := fun i k =>
      (if i = k then -h i else 0) + ∑ b, if i = right b ∧ k = left b then J b else 0
    isingMixedMajorana A =
      (∑ i, h i • Fermionic.pauliZ i) +
      (∑ b, J b • (Fermionic.pauliX (left b) * Fermionic.pauliX (right b))) := by
  let T := fun (i k : Fin n) => isingOccupation (Fermionic.majorana (Sum.inl i))
    (Fermionic.majorana (Sum.inr k))
  have hfield (i : Fin n) : (-h i) • T i i = h i • Fermionic.pauliZ i := by
    dsimp [T, isingOccupation]
    rw [transverse_ising_field_majoranas]
    rw [smul_smul Complex.I Complex.I, Complex.I_mul_I]
    simp only [neg_smul, one_smul, smul_neg, neg_neg]
  have hbond (b : Fin (n - 1)) :
      T (right b) (left b) = Fermionic.pauliX (left b) * Fermionic.pauliX (right b) := by
    have ha := Fermionic.majorana_anticommute (Sum.inl (right b)) (Sum.inr (left b))
    have hm : Fermionic.majorana (Sum.inl (right b)) * Fermionic.majorana (Sum.inr (left b)) =
        -(Fermionic.majorana (Sum.inr (left b)) * Fermionic.majorana (Sum.inl (right b))) :=
      eq_neg_of_add_eq_zero_left (by simpa using ha)
    dsimp [T, isingOccupation]
    rw [hm, transverse_ising_bond_majoranas (left b) (right b) (hNext b),
      smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  let f := fun (i k : Fin n) (b : Fin (n - 1)) =>
    (if i = right b ∧ k = left b then J b else 0) • T i k
  have hf (i k : Fin n) (b : Fin (n - 1)) :
      f i k b = if i = right b then
        (if k = left b then J b • T i k else 0) else 0 := by
    by_cases hi : i = right b <;> by_cases hk : k = left b <;> simp [f, hi, hk]
  change (∑ i, ∑ k, ((if i = k then -h i else 0) +
    ∑ b, if i = right b ∧ k = left b then J b else 0) • T i k) = _
  simp only [add_smul, Finset.sum_smul, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← hfield i]
    have hdiag (k : Fin n) :
        (if i = k then -h i else 0) • T i k = if i = k then (-h i) • T i k else 0 := by
      split_ifs <;> simp
    simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · change (∑ i, ∑ k, ∑ b, f i k b) = _
    calc
      _ = ∑ b, ∑ i, ∑ k, f i k b := by
        calc
          _ = ∑ i, ∑ b, ∑ k, f i k b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← hbond b]
        simp only [hf, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Coelestis.CondensedMatter
