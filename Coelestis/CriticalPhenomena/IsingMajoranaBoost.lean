import FermionicLean.Fock.Gate

/-!
# CP-05 · Majorana action of a layer of Ising bonds

For a finite row, pair each first Majorana with a distinct second Majorana
by a permutation. Each pair has its own real coupling, so the antiperiodic
seam can use the negative coupling. The ordered product intertwines both
Majoranas of each pair with the corresponding hyperbolic rotation. The
proof uses the Clifford relations for one pair and commutation with all
other pairs. This is an operator identity on the entire Fock space. It
does not identify the physical transfer matrix or count its eigenvalues.
See Kastening, arXiv:cond-mat/0111380v2, equations (25)–(35).
-/

set_option autoImplicit false
open Fermionic Matrix
namespace Coelestis.CriticalPhenomena

/-- A real Ising coupling multiplying the involution −i cₐ cᵦ. -/
noncomputable def isingMajoranaBoost {n : ℕ} (a b : MajoranaIndex n) (K : ℝ) :
    Matrix (FockIndex n) (FockIndex n) ℂ :=
  (Real.cosh K : ℂ) • 1 + (-Complex.I * (Real.sinh K : ℂ)) • pairGen a b

/-- A layer of disjoint pairs, with the first labels ordered by site. -/
noncomputable def isingMajoranaLayer {n : ℕ} (e : Equiv.Perm (Fin n)) (K : Fin n → ℝ) :
    Matrix (FockIndex n) (FockIndex n) ℂ :=
  ((List.finRange n).map fun j => isingMajoranaBoost (Sum.inl j) (Sum.inr (e j)) (K j)).prod

set_option maxHeartbeats 600000 in
theorem ising_majorana_boost_action {n : ℕ} (a b : MajoranaIndex n) (hab : a ≠ b) (K : ℝ) :
    let V := isingMajoranaBoost a b K
    V * majorana a =
      ((Real.cosh (2 * K) : ℂ) • majorana a +
        (Complex.I * (Real.sinh (2 * K) : ℂ)) • majorana b) * V ∧
    V * majorana b =
      ((-Complex.I * (Real.sinh (2 * K) : ℂ)) • majorana a +
        (Real.cosh (2 * K) : ℂ) • majorana b) * V := by
  have hc : (Real.cosh (2 * K) : ℂ) = (Real.cosh K : ℂ) ^ 2 + (Real.sinh K : ℂ) ^ 2 := by
    rw [Real.cosh_two_mul]
    push_cast; rfl
  have hs : (Real.sinh (2 * K) : ℂ) = 2 * (Real.sinh K : ℂ) * (Real.cosh K : ℂ) := by
    rw [Real.sinh_two_mul]
    push_cast; rfl
  have h : (Real.cosh K : ℂ) ^ 2 - (Real.sinh K : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq K
  let c : ℂ := Real.cosh K
  let s : ℂ := Real.sinh K
  let C := c ^ 2 + s ^ 2
  let B := Complex.I * (2 * s * c)
  let D := -Complex.I * s
  have h1 : C * c - B * D = c := by
    dsimp [C, B, D, c, s]
    linear_combination (Real.cosh K : ℂ) * h + 2 * (Real.cosh K : ℂ) * (Real.sinh K : ℂ) ^ 2 * Complex.I_mul_I
  have h2 : C * D + B * c = -D := by
    dsimp [C, B, D, c, s]
    linear_combination Complex.I * (Real.sinh K : ℂ) * h
  dsimp only [isingMajoranaBoost]
  rw [hc, hs, neg_mul Complex.I (2 * (Real.sinh K : ℂ) * (Real.cosh K : ℂ))]
  change (c • 1 + D • pairGen a b) * majorana a =
    (C • majorana a + B • majorana b) * (c • 1 + D • pairGen a b) ∧
    (c • 1 + D • pairGen a b) * majorana b =
      ((-B) • majorana a + C • majorana b) * (c • 1 + D • pairGen a b)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, pairGen_mul_left hab, pairGen_mul_right,
    majorana_mul_pairGen_left, majorana_mul_pairGen_right hab, smul_neg, smul_smul,
    smul_add, neg_mul, neg_smul, mul_comm c C, mul_comm c B]
  rw [mul_comm D C, mul_comm D B,
    show C * c = c + B * D by linear_combination h1,
    show C * D = -D - B * c by linear_combination h2]
  constructor <;> module

private theorem boost_commutes {n : ℕ} (a b d : MajoranaIndex n) (K : ℝ)
    (hda : d ≠ a) (hdb : d ≠ b) :
    isingMajoranaBoost a b K * majorana d = majorana d * isingMajoranaBoost a b K := by
  simp only [isingMajoranaBoost, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, majorana_mul_pairGen_of_ne hda hdb]

theorem ising_majorana_layer_action {n : ℕ} (e : Equiv.Perm (Fin n)) (K : Fin n → ℝ)
    (j : Fin n) :
    let V := isingMajoranaLayer e K
    let a := Sum.inl j
    let b := Sum.inr (e j)
    V * majorana a =
      ((Real.cosh (2 * K j) : ℂ) • majorana a +
        (Complex.I * (Real.sinh (2 * K j) : ℂ)) • majorana b) * V ∧
    V * majorana b =
      ((-Complex.I * (Real.sinh (2 * K j) : ℂ)) • majorana a +
        (Real.cosh (2 * K j) : ℂ) • majorana b) * V := by
  let a : MajoranaIndex n := Sum.inl j
  let b : MajoranaIndex n := Sum.inr (e j)
  let F := fun i => isingMajoranaBoost (Sum.inl i) (Sum.inr (e i)) (K i)
  have commute (i : Fin n) (h : i ≠ j) :
      F i * majorana a = majorana a * F i ∧ F i * majorana b = majorana b * F i := by
    exact ⟨boost_commutes _ _ _ _ (Sum.inl_injective.ne h.symm) Sum.inl_ne_inr,
      boost_commutes _ _ _ _ Sum.inr_ne_inl (Sum.inr_injective.ne (e.injective.ne h.symm))⟩
  have act (d : MajoranaIndex n) (x y : ℂ)
      (hd : d = a ∨ d = b)
      (hF : F j * majorana d = (x • majorana a + y • majorana b) * F j)
      (l : List (Fin n)) (hn : l.Nodup) (hj : j ∈ l) :
      (l.map F).prod * majorana d = (x • majorana a + y • majorana b) * (l.map F).prod := by
    induction l with
    | nil => simp at hj
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      rcases List.mem_cons.mp hj with rfl | hj
      · have htail : (l.map F).prod * majorana d = majorana d * (l.map F).prod := by
          apply Commute.list_prod_left
          intro M hM
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hM
          have hk' : k ≠ j := fun he => hi (he ▸ hk)
          rcases hd with rfl | rfl
          · exact (commute k hk').1
          · exact (commute k hk').2
        rw [htail, ← Matrix.mul_assoc, hF, Matrix.mul_assoc]
      · have hij : i ≠ j := fun he => hi (he ▸ hj)
        rw [ih hl hj, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
          (commute i hij).1, (commute i hij).2]
  have h := ising_majorana_boost_action a b Sum.inl_ne_inr (K j)
  exact ⟨act a _ _ (Or.inl rfl) h.1 _ (List.nodup_finRange n) (List.mem_finRange j),
    act b _ _ (Or.inr rfl) h.2 _ (List.nodup_finRange n) (List.mem_finRange j)⟩

end Coelestis.CriticalPhenomena
