import Mathlib

/-!
# CD-24 · Occupation spectrum of the diagonal Majorana Hamiltonian

A canonical Majorana frame on a nonempty finite state space gives commuting
involutions (i L_j R_j). Projection onto their signed eigenspaces preserves
each energy eigenvalue. Applying one Majorana flips exactly its own sign, so
all sign patterns occur, even with zero or repeated frequencies. This is the
many-body step after transforming the quadratic coefficient matrix to its
diagonal form. Construction and transport of the canonical frame remain separate.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The commuting signed occupation observable for a Majorana pair. -/
noncomputable def isingOccupation {d : Type*} [Fintype d] (L R : Matrix d d ℂ) :
    Matrix d d ℂ := Complex.I • (L * R)

/-- Majorana relations give commuting occupation involutions and a sign flip on each mode. -/
theorem ising_occupation_car {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)) :
    let T := fun j => isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
    (∀ j, T j * T j = 1) ∧
    (∀ j k, T j * T k = T k * T j) ∧
    (∀ j, T j * G (Sum.inl j) = -(G (Sum.inl j) * T j)) ∧
    (∀ j k, j ≠ k → T j * G (Sum.inl k) = G (Sum.inl k) * T j) := by
  let L := fun j : Fin n => G (Sum.inl j)
  let R := fun j : Fin n => G (Sum.inr j)
  have hLR (j k : Fin n) : L j * R k = -(R k * L j) :=
    hanti _ _ (by simp)
  have hRL (j k : Fin n) : R j * L k = -(L k * R j) :=
    hanti _ _ (by simp)
  have hmoveL (j k : Fin n) (hjk : j ≠ k) :
      (L j * R j) * L k = L k * (L j * R j) := by
    have hLL : L j * L k = -(L k * L j) := hanti _ _ (by simpa using hjk)
    rw [mul_assoc, hRL, mul_neg, ← mul_assoc, hLL, neg_mul, neg_neg, mul_assoc]
  have hmoveR (j k : Fin n) (hjk : j ≠ k) :
      (L j * R j) * R k = R k * (L j * R j) := by
    have hRR : R j * R k = -(R k * R j) := hanti _ _ (by simpa using hjk)
    rw [mul_assoc, hRR, mul_neg, ← mul_assoc, hLR, neg_mul, neg_neg, mul_assoc]
  have hself (j : Fin n) : (L j * R j) * L j = -(L j * (L j * R j)) := by
    rw [mul_assoc, hRL, mul_neg]
  dsimp only
  change (∀ j, isingOccupation (L j) (R j) * isingOccupation (L j) (R j) = 1) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    unfold isingOccupation
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, ← mul_assoc, hself,
      neg_mul, ← mul_assoc (L j) (L j), show L j * L j = 1 from hsq _, one_mul,
      show R j * R j = 1 from hsq _, neg_smul, one_smul, neg_neg]
  · intro j k
    by_cases h : j = k
    · subst k
      rfl
    unfold isingOccupation
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← mul_assoc (L j * R j), hmoveL j k h, mul_assoc (L k), hmoveR j k h,
      ← mul_assoc (L k)]
  · intro j
    unfold isingOccupation
    rw [smul_mul_assoc, mul_smul_comm, hself, smul_neg]
  · intro j k h
    unfold isingOccupation
    rw [smul_mul_assoc, mul_smul_comm, hmoveL j k h]

private theorem ising_joint_signs {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (T : Fin n → Matrix d d ℂ) (hsq : ∀ j, T j * T j = 1)
    (hcomm : ∀ j k, T j * T k = T k * T j)
    (S : Submodule ℂ (d → ℂ)) (hInv : ∀ j x, x ∈ S → T j *ᵥ x ∈ S)
    (x : d → ℂ) (hx : x ∈ S) (hx0 : x ≠ 0) (modes : Finset (Fin n)) :
    ∃ (y : d → ℂ) (s : Fin n → ℂ), y ∈ S ∧ y ≠ 0 ∧
      (∀ j, s j = 1 ∨ s j = -1) ∧ ∀ j ∈ modes, T j *ᵥ y = s j • y := by
  induction modes using Finset.induction_on with
  | empty => exact ⟨x, fun _ => 1, hx, hx0, fun _ => Or.inl rfl, by simp⟩
  | @insert j modes hj ih =>
    obtain ⟨y, s, hy, hy0, hs, he⟩ := ih
    have hTT : T j *ᵥ (T j *ᵥ y) = y := by rw [mulVec_mulVec, hsq, one_mulVec]
    have hcommy (k : Fin n) : T k *ᵥ (T j *ᵥ y) = T j *ᵥ (T k *ᵥ y) := by
      rw [mulVec_mulVec, mulVec_mulVec, hcomm k j]
    by_cases hp : y + T j *ᵥ y = 0
    · have hneg : T j *ᵥ y = -y := eq_neg_of_add_eq_zero_right hp
      refine ⟨y, Function.update s j (-1), hy, hy0, ?_, ?_⟩
      · intro k
        by_cases h : k = j
        · subst k
          simp
        · simpa [Function.update_of_ne h] using hs k
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simpa using hneg
        · have h : k ≠ j := fun e => hj (e ▸ hk)
          simpa [Function.update_of_ne h] using he k hk
    · refine ⟨y + T j *ᵥ y, Function.update s j 1, S.add_mem hy (hInv j y hy), hp, ?_, ?_⟩
      · intro k
        by_cases h : k = j
        · subst k
          simp
        · simpa [Function.update_of_ne h] using hs k
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [Function.update_self, one_smul, mulVec_add, hTT, add_comm]
        · have h : k ≠ j := fun e => hj (e ▸ hk)
          rw [Function.update_of_ne h, mulVec_add, hcommy, he k hk, mulVec_smul, smul_add]

private theorem ising_choose_signs {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (T F : Fin n → Matrix d d ℂ)
    (hFsq : ∀ j, F j * F j = 1)
    (hflip : ∀ j, T j * F j = -(F j * T j))
    (hkeep : ∀ j k, j ≠ k → T j * F k = F k * T j)
    (s : Fin n → ℂ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (x : d → ℂ) (hx : x ≠ 0) (t : Fin n → ℂ)
    (ht : ∀ j, t j = 1 ∨ t j = -1)
    (he : ∀ j, T j *ᵥ x = t j • x) (modes : Finset (Fin n)) :
    ∃ (y : d → ℂ) (u : Fin n → ℂ), y ≠ 0 ∧ (∀ j, u j = 1 ∨ u j = -1) ∧
      (∀ j, T j *ᵥ y = u j • y) ∧ ∀ j ∈ modes, u j = s j := by
  induction modes using Finset.induction_on with
  | empty => exact ⟨x, t, hx, ht, he, by simp⟩
  | @insert j modes hj ih =>
    obtain ⟨y, u, hy, hu, hE, hdone⟩ := ih
    by_cases hmatch : u j = s j
    · exact ⟨y, u, hy, hu, hE, fun k hk =>
        (Finset.mem_insert.mp hk).elim (fun e => by subst k; exact hmatch) (hdone k)⟩
    have hsign : -u j = s j := by
      rcases hu j with h | h <;> rcases hs j with h' | h'
      · exact (hmatch (h.trans h'.symm)).elim
      · rw [h, h']
      · rw [h, h', neg_neg]
      · exact (hmatch (h.trans h'.symm)).elim
    have hFy : F j *ᵥ y ≠ 0 := by
      intro hz
      apply hy
      have h := congrArg (fun v => F j *ᵥ v) hz
      simpa [mulVec_mulVec, hFsq] using h
    refine ⟨F j *ᵥ y, Function.update u j (s j), hFy, ?_, ?_, ?_⟩
    · intro k
      by_cases h : k = j
      · subst k
        simpa using hs j
      · simpa [Function.update_of_ne h] using hu k
    · intro k
      by_cases h : k = j
      · subst k
        rw [Function.update_self, mulVec_mulVec, hflip, neg_mulVec, ← mulVec_mulVec,
          hE, mulVec_smul, ← neg_smul, hsign]
      · rw [Function.update_of_ne h, mulVec_mulVec, hkeep _ _ h, ← mulVec_mulVec, hE, mulVec_smul]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simp
      · have h : k ≠ j := fun e => hj (e ▸ hk)
        rw [Function.update_of_ne h, hdone k hk]

/-- Every sign pattern has a nonzero joint occupation eigenvector. -/
theorem ising_joint_occupation_witness {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a))
    (s : Fin n → ℂ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    ∃ y : d → ℂ, y ≠ 0 ∧
      ∀ j, isingOccupation (G (Sum.inl j)) (G (Sum.inr j)) *ᵥ y = s j • y := by
  let T := fun j => isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
  obtain ⟨hTT, hcomm, hflip, hkeep⟩ := ising_occupation_car G hsq hanti
  have hone : (fun _ : d => (1 : ℂ)) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty d›
    intro h
    exact one_ne_zero (congrFun h i)
  obtain ⟨x, t, _, hx, ht, he⟩ := ising_joint_signs T hTT hcomm ⊤
    (fun _ _ _ => Submodule.mem_top) _ Submodule.mem_top hone Finset.univ
  obtain ⟨y, u, hy, _, hu, hmatch⟩ :=
    ising_choose_signs T (fun j => G (Sum.inl j)) (fun j => hsq _) hflip hkeep
      s hs x hx t ht (fun j => he j (Finset.mem_univ j)) Finset.univ
  have heq : u = s := funext fun j => hmatch j (Finset.mem_univ j)
  exact ⟨y, hy, heq ▸ hu⟩

/-- The diagonal Majorana Hamiltonian has exactly the signed-mode energies. -/
theorem ising_occupation_spectrum {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (G : Fin n ⊕ Fin n → Matrix d d ℂ)
    (hsq : ∀ a, G a * G a = 1)
    (hanti : ∀ a b, a ≠ b → G a * G b = -(G b * G a)) (ω : Fin n → ℂ) (E : ℂ) :
    let H := ∑ j, ω j • isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
    (∃ x : d → ℂ, x ≠ 0 ∧ H *ᵥ x = E • x) ↔
      ∃ s : Fin n → ℂ, (∀ j, s j = 1 ∨ s j = -1) ∧ E = ∑ j, ω j * s j := by
  let T := fun j => isingOccupation (G (Sum.inl j)) (G (Sum.inr j))
  let H := ∑ j, ω j • T j
  change (∃ x : d → ℂ, x ≠ 0 ∧ H *ᵥ x = E • x) ↔ _
  obtain ⟨hTT, hcomm, _, _⟩ := ising_occupation_car G hsq hanti
  have hEval (y : d → ℂ) (s : Fin n → ℂ) (hy : ∀ j, T j *ᵥ y = s j • y) :
      H *ᵥ y = (∑ j, ω j * s j) • y := by
    dsimp [H]
    rw [sum_mulVec, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_mulVec, hy, smul_smul]
  constructor
  · rintro ⟨x, hx0, hx⟩
    let S : Submodule ℂ (d → ℂ) :=
      { carrier := {y | H *ᵥ y = E • y}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb
          change H *ᵥ a = E • a at ha
          change H *ᵥ b = E • b at hb
          change H *ᵥ (a + b) = E • (a + b)
          rw [mulVec_add, smul_add, ha, hb]
        smul_mem' := by
          intro c a ha
          change H *ᵥ a = E • a at ha
          change H *ᵥ (c • a) = E • (c • a)
          rw [mulVec_smul, ha, smul_smul, smul_smul, mul_comm c E] }
    have hHT (j : Fin n) : H * T j = T j * H := by
      dsimp [H]
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mul_assoc, mul_smul_comm, hcomm k j]
    have hInv (j : Fin n) (y : d → ℂ) (hy : y ∈ S) : T j *ᵥ y ∈ S := by
      change H *ᵥ y = E • y at hy
      change H *ᵥ (T j *ᵥ y) = E • (T j *ᵥ y)
      rw [mulVec_mulVec, hHT, ← mulVec_mulVec, hy, mulVec_smul]
    obtain ⟨y, s, hy, hy0, hs, hjoint⟩ :=
      ising_joint_signs T hTT hcomm S hInv x hx hx0 Finset.univ
    change H *ᵥ y = E • y at hy
    have h := (hEval y s (fun j => hjoint j (Finset.mem_univ j))).symm.trans hy
    exact ⟨s, hs, (smul_left_injective ℂ hy0 h).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨y, hy, hu⟩ := ising_joint_occupation_witness G hsq hanti s hs
    exact ⟨y, hy, hEval y s hu⟩

end Coelestis.CondensedMatter
