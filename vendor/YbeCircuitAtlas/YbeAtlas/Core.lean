module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# YbeAtlas.Core — Set-Theoretic Yang–Baxter Solutions, Dual-Unitarity,
# Exact Quartic Collision Envelope, Indecomposability/Irretractability Rigidity,
# and Rump's Cycle-Set Bijection

Zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 formalization.
All theorems rely solely on Lean's core logic (strictly within `[propext, Quot.sound]`).
-/

namespace YbeAtlas

/-- Constructive bijection structure (zero `Classical.choice` needed to invert). -/
public structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- A non-degenerate set-theoretic solution of the Quantum Yang–Baxter Equation
    `r(x, y) = (lam x y, rho x y)` on a carrier type `X`.
    Here `lam x y` stands for `λ_x(y)` and `rho x y` stands for `ρ_y(x)`. -/
public structure YBESolution (X : Type) where
  lam : X → X → X
  rho : X → X → X
  lamInv : X → X → X
  rhoInv : X → X → X
  lam_left_inv : ∀ x y, lamInv x (lam x y) = y
  lam_right_inv : ∀ x y, lam x (lamInv x y) = y
  rho_left_inv : ∀ x y, rhoInv (rho x y) y = x
  rho_right_inv : ∀ x y, rho (rhoInv x y) y = x
  ybe : ∀ x y z,
    let a1 := lam x y
    let b1 := rho x y
    let b2 := lam b1 z
    let c2 := rho b1 z
    let a3 := lam a1 b2
    let b3 := rho a1 b2
    let u1 := lam y z
    let v1 := rho y z
    let w2 := lam x u1
    let u2 := rho x u1
    let u3 := lam u2 v1
    let v3 := rho u2 v1
    a3 = w2 ∧ b3 = u3 ∧ c2 = v3

/-- Involutive YBE solution: `r (r (x, y)) = (x, y)`. -/
@[expose] public def YBESolution.IsInvolutive {X : Type} (r : YBESolution X) : Prop :=
  ∀ x y, r.lam (r.lam x y) (r.rho x y) = x ∧ r.rho (r.lam x y) (r.rho x y) = y

/-- Lyubashenko / permutation solution (`mpl ≤ 1`, zero entangling power `e_p = 0`):
    `λ_x` is independent of `x` and `ρ_y` is independent of `y`. -/
@[expose] public def YBESolution.IsLyubashenko {X : Type} (r : YBESolution X) : Prop :=
  (∀ x₁ x₂ y, r.lam x₁ y = r.lam x₂ y) ∧ (∀ x y₁ y₂, r.rho x y₁ = r.rho x y₂)

/-- Bi-Latin (2-unitary / perfect-tensor / AME(4, d)) condition. -/
@[expose] public def YBESolution.IsBiLatin {X : Type} (r : YBESolution X) : Prop :=
  (∀ x₁ x₂ y, r.lam x₁ y = r.lam x₂ y → x₁ = x₂) ∧
  (∀ x y₁ y₂, r.rho x y₁ = r.rho x y₂ → y₁ = y₂)

/-- Strong (constructive) Bi-Latin structure with explicit inverses on arbitrary `X`. -/
public structure StrongBiLatin {X : Type} (r : YBESolution X) where
  lamColInv : X → X → X
  rhoRowInv : X → X → X
  lamCol_left_inv : ∀ x y, lamColInv (r.lam x y) y = x
  lamCol_right_inv : ∀ a y, r.lam (lamColInv a y) y = a
  rhoRow_left_inv : ∀ x y, rhoRowInv x (r.rho x y) = y
  rhoRow_right_inv : ∀ x b, r.rho x (rhoRowInv x b) = b

public theorem StrongBiLatin.toIsBiLatin {X : Type} {r : YBESolution X} (h : StrongBiLatin r) :
    r.IsBiLatin := by
  constructor
  · intro x₁ x₂ y heq
    have h1 := congrArg (fun a => h.lamColInv a y) heq
    rw [h.lamCol_left_inv, h.lamCol_left_inv] at h1
    exact h1
  · intro x y₁ y₂ heq
    have h1 := congrArg (fun b => h.rhoRowInv x b) heq
    rw [h.rhoRow_left_inv, h.rhoRow_left_inv] at h1
    exact h1

-- ============================================================================
-- LINK 1: UNIVERSAL DUAL-UNITARITY OF NON-DEGENERATE SET-THEORETIC YBE (T1)
-- ============================================================================

/-- Exact integer entry `(R^R (R^R)†)_{(a,x), (a',x')}` of the realigned Gram matrix. -/
@[expose] public def realignGramEntry {d : Nat} (r : YBESolution (Fin d))
    (a x a' x' : Fin d) : Nat :=
  (List.finRange d).countP fun y =>
    decide (r.lam x y = a ∧ r.lam x' y = a' ∧ r.rho x y = r.rho x' y)

private theorem countP_eq_zero_of_forall_false {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ z ∈ l, p z = false) : l.countP p = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.countP_cons]
    have hhd : p hd = false := h hd (List.mem_cons_self ..)
    rw [hhd]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem countP_eq_one_of_unique_fin {d : Nat} (p : Fin d → Bool) (y₀ : Fin d)
    (h0 : p y₀ = true) (huniq : ∀ y : Fin d, p y = true → y = y₀) :
    (List.finRange d).countP p = 1 := by
  have hnodup : (List.finRange d).Nodup := List.nodup_finRange d
  have hmem : y₀ ∈ List.finRange d := List.mem_finRange y₀
  suffices ∀ (l : List (Fin d)), l.Nodup → y₀ ∈ l → (∀ y ∈ l, p y = true → y = y₀) → l.countP p = 1 from
    this (List.finRange d) hnodup hmem (fun y _ hp => huniq y hp)
  intro l hnd hm hu
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    have hnd_cons := List.nodup_cons.mp hnd
    have hnotin : hd ∉ tl := hnd_cons.1
    have hnd_tl : tl.Nodup := hnd_cons.2
    simp only [List.countP_cons]
    cases List.mem_cons.mp hm with
    | inl heq =>
      subst heq
      rw [h0]
      have htl0 : tl.countP p = 0 := countP_eq_zero_of_forall_false p tl fun z hz => by
        cases hpz : p z with
        | false => rfl
        | true =>
          have hzeq := hu z (List.mem_cons_of_mem _ hz) hpz
          subst hzeq
          exact False.elim (hnotin hz)
      rw [htl0]
      rfl
    | inr hmt =>
      have hne : hd ≠ y₀ := fun heq => hnotin (heq ▸ hmt)
      have hhd_f : p hd = false := by
        cases hphd : p hd with
        | false => rfl
        | true => exact False.elim (hne (hu hd (List.mem_cons_self ..) hphd))
      rw [hhd_f]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hnd_tl hmt (fun y hy hp => hu y (List.mem_cons_of_mem _ hy) hp)

/-- **Theorem T1 (Universal Dual-Unitarity of Non-Degenerate Set-Theoretic YBE).** -/
public theorem T1_universal_dual_unitarity {d : Nat} (r : YBESolution (Fin d))
    (a x a' x' : Fin d) :
    realignGramEntry r a x a' x' = if (a = a' ∧ x = x') then 1 else 0 := by
  unfold realignGramEntry
  by_cases hax : a = a' ∧ x = x'
  · rcases hax with ⟨ha, hx⟩
    subst ha; subst hx
    simp only [and_self, ↓reduceIte]
    let y₀ := r.lamInv x a
    apply countP_eq_one_of_unique_fin _ y₀
    · simp only [decide_eq_true_eq, and_self, and_true]
      exact r.lam_right_inv x a
    · intro y hy
      simp only [decide_eq_true_eq] at hy
      have h1 := congrArg (r.lamInv x) hy.1
      rw [r.lam_left_inv] at h1
      exact h1
  · simp only [hax, ↓reduceIte]
    apply countP_eq_zero_of_forall_false
    intro y _
    simp only [decide_eq_false_iff_not]
    intro ⟨h1, h2, h3⟩
    have hx : x = x' := by
      have h4 := congrArg (fun u => r.rhoInv u y) h3
      rw [r.rho_left_inv, r.rho_left_inv] at h4
      exact h4
    subst hx
    have ha : a = a' := h1.symm.trans h2
    exact hax ⟨ha, rfl⟩

-- ============================================================================
-- LINK 2: EXACT QUARTIC COLLISION COUNT K(r) & ENTANGLING-POWER DICHOTOMY (T2)
-- ============================================================================

/-- Boolean collision predicate on `(x₁, x₂, y₁, y₂) ∈ (Fin d)^4`. -/
@[expose] public def collisionPred {d : Nat} (r : YBESolution (Fin d))
    (x₁ x₂ y₁ y₂ : Fin d) : Bool :=
  decide (r.lam x₁ y₁ = r.lam x₂ y₁ ∧
          r.lam x₁ y₂ = r.lam x₂ y₂ ∧
          r.rho x₁ y₁ = r.rho x₁ y₂ ∧
          r.rho x₂ y₁ = r.rho x₂ y₂)

/-- Exact integer quartic collision count `K(r) = Tr((R^Γ (R^Γ)†)^2)`. -/
@[expose] public def collisionK {d : Nat} (r : YBESolution (Fin d)) : Nat :=
  ((List.finRange d).map fun x₁ =>
    ((List.finRange d).map fun x₂ =>
      ((List.finRange d).map fun y₁ =>
        (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum).sum

private theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h hd (List.mem_cons_self ..)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_map_eq_of_le_and_sum_eq {α : Type} (l : List α) (f g : α → Nat)
    (hle : ∀ a ∈ l, f a ≤ g a) (heq : (l.map f).sum = (l.map g).sum) :
    ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at heq
    have hhd : f hd ≤ g hd := hle hd (List.mem_cons_self ..)
    have htl : (tl.map f).sum ≤ (tl.map g).sum :=
      sum_map_le tl f g (fun a ha => hle a (List.mem_cons_of_mem _ ha))
    have hhd_eq : f hd = g hd := by omega
    have htl_eq : (tl.map f).sum = (tl.map g).sum := by omega
    intro a ha
    cases List.mem_cons.mp ha with
    | inl h => exact h ▸ hhd_eq
    | inr h => exact ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) htl_eq a h

private theorem countP_ge_one_of_mem_true {α : Type} (p : α → Bool) (l : List α) (a : α)
    (hm : a ∈ l) (hp : p a = true) : 1 ≤ l.countP p := by
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.countP_cons]
    cases List.mem_cons.mp hm with
    | inl h =>
      subst h
      rw [hp]
      simp only [↓reduceIte]
      exact Nat.le_add_left 1 _
    | inr h =>
      have := ih h
      cases p hd
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact this
      · simp only [↓reduceIte]; exact Nat.le_trans this (Nat.le_add_right _ 1)

private theorem countP_eq_length_iff {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = l.length ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.countP_cons, List.length_cons]
    have hle : tl.countP p ≤ tl.length := List.countP_le_length
    constructor
    · intro h
      cases hphd : p hd with
      | false =>
        rw [hphd] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        omega
      | true =>
        rw [hphd] at h
        simp only [↓reduceIte] at h
        have htl_eq : tl.countP p = tl.length := by omega
        have htl := ih.mp htl_eq
        intro a ha
        cases List.mem_cons.mp ha with
        | inl heq => exact heq ▸ hphd
        | inr hmem => exact htl a hmem
    · intro hall
      have hhd : p hd = true := hall hd (List.mem_cons_self ..)
      have htl : tl.countP p = tl.length := ih.mpr (fun a ha => hall a (List.mem_cons_of_mem _ ha))
      rw [hhd, htl]
      simp only [↓reduceIte]

private theorem mem_le_sum_map {α : Type} (l : List α) (f : α → Nat) (a : α)
    (hm : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact Nat.le_add_right _ _
    | inr h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem pair_le_sum_map {α : Type} (l : List α) (f : α → Nat) (u v : α)
    (hnd : l.Nodup) (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    f u + f v ≤ (l.map f).sum := by
  induction l with
  | nil => cases hu
  | cons hd tl ih =>
    have hnc := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hu with
    | inl hu_eq =>
      subst hu_eq
      cases List.mem_cons.mp hv with
      | inl hv_eq => exact False.elim (hne hv_eq.symm)
      | inr hv_tl => exact Nat.add_le_add_left (mem_le_sum_map tl f v hv_tl) (f u)
    | inr hu_tl =>
      cases List.mem_cons.mp hv with
      | inl hv_eq =>
        subst hv_eq
        rw [Nat.add_comm]
        exact Nat.add_le_add_left (mem_le_sum_map tl f u hu_tl) (f v)
      | inr hv_tl =>
        exact Nat.le_trans (ih hnc.2 hu_tl hv_tl) (Nat.le_add_left _ _)

private theorem countP_ge_two_of_two_mem_true {α : Type} (l : List α) (p : α → Bool) (u v : α)
    (hnd : l.Nodup) (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v)
    (hpu : p u = true) (hpv : p v = true) : 2 ≤ l.countP p := by
  induction l with
  | nil => cases hu
  | cons hd tl ih =>
    have hnc := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    cases List.mem_cons.mp hu with
    | inl hue =>
      subst hue
      rw [hpu]
      simp only [↓reduceIte]
      cases List.mem_cons.mp hv with
      | inl hve => exact False.elim (hne hve.symm)
      | inr hvt =>
        have h1 := countP_ge_one_of_mem_true p tl v hvt hpv
        exact Nat.add_le_add_right h1 1
    | inr hut =>
      cases List.mem_cons.mp hv with
      | inl hve =>
        subst hve
        rw [hpv]
        simp only [↓reduceIte]
        have h1 := countP_ge_one_of_mem_true p tl u hut hpu
        exact Nat.add_le_add_right h1 1
      | inr hvt =>
        have h2 := ih hnc.2 hut hvt
        cases p hd
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact h2
        · simp only [↓reduceIte]; exact Nat.le_trans h2 (Nat.le_add_right _ 1)

/-- Helper: inner sum over `(x₂, y₁, y₂)` for fixed `x₁` is always `≥ d`. -/
private theorem inner_x2_ge_d {d : Nat} (r : YBESolution (Fin d)) (x₁ : Fin d) :
    d ≤ ((List.finRange d).map fun x₂ =>
      ((List.finRange d).map fun y₁ =>
        (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum := by
  have h1 : ∀ y₁ ∈ List.finRange d,
      1 ≤ (List.finRange d).countP fun y₂ => collisionPred r x₁ x₁ y₁ y₂ := by
    intro y₁ _
    apply countP_ge_one_of_mem_true _ _ y₁ (List.mem_finRange y₁)
    simp [collisionPred]
  have hdiag : d ≤ ((List.finRange d).map fun y₁ =>
      (List.finRange d).countP fun y₂ => collisionPred r x₁ x₁ y₁ y₂).sum := by
    have hs := sum_map_le (List.finRange d) (fun _ => 1)
      (fun y₁ => (List.finRange d).countP fun y₂ => collisionPred r x₁ x₁ y₁ y₂) h1
    rw [sum_map_const, List.length_finRange, Nat.mul_one] at hs
    exact hs
  let f : Fin d → Nat := fun x₂ =>
    ((List.finRange d).map fun y₁ =>
      (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum
  exact Nat.le_trans hdiag (mem_le_sum_map (List.finRange d) f x₁ (List.mem_finRange x₁))

/-- **Theorem T2a (Universal Lower Bound `d^2 ≤ K(r)`).** -/
public theorem T2a_collision_lower_bound {d : Nat} (r : YBESolution (Fin d)) :
    d * d ≤ collisionK r := by
  unfold collisionK
  have h := sum_map_le (List.finRange d) (fun _ => d)
    (fun x₁ => ((List.finRange d).map fun x₂ =>
      ((List.finRange d).map fun y₁ =>
        (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum)
    (fun x₁ _ => inner_x2_ge_d r x₁)
  rw [sum_map_const, List.length_finRange] at h
  exact h

private theorem nat_pow4_assoc (d : Nat) : d * (d * (d * d)) = d * d * d * d := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]

/-- **Theorem T2b (Universal Upper Bound `K(r) ≤ d^4`).** -/
public theorem T2b_collision_upper_bound {d : Nat} (r : YBESolution (Fin d)) :
    collisionK r ≤ d * d * d * d := by
  unfold collisionK
  have h1 : ∀ x₁ x₂ y₁ : Fin d,
      ((List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) ≤ d := by
    intro x₁ x₂ y₁
    have hc := List.countP_le_length (p := fun y₂ => collisionPred r x₁ x₂ y₁ y₂) (l := List.finRange d)
    rwa [List.length_finRange] at hc
  have h2 : ∀ x₁ x₂ : Fin d,
      ((List.finRange d).map fun y₁ =>
        (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum ≤ d * d := by
    intro x₁ x₂
    have hs := sum_map_le (List.finRange d) _ (fun _ => d) (fun y₁ _ => h1 x₁ x₂ y₁)
    rwa [sum_map_const, List.length_finRange] at hs
  have h3 : ∀ x₁ : Fin d,
      ((List.finRange d).map fun x₂ =>
        ((List.finRange d).map fun y₁ =>
          (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum ≤ d * (d * d) := by
    intro x₁
    have hs := sum_map_le (List.finRange d) _ (fun _ => d * d) (fun x₂ _ => h2 x₁ x₂)
    rwa [sum_map_const, List.length_finRange] at hs
  have h4 := sum_map_le (List.finRange d) _ (fun _ => d * (d * d)) (fun x₁ _ => h3 x₁)
  rw [sum_map_const, List.length_finRange, nat_pow4_assoc] at h4
  exact h4

/-- **Theorem T2c (Zero Entangling-Power Dichotomy: `K(r) = d^4 ↔ IsLyubashenko r`).** -/
public theorem T2c_lyubashenko_iff_max_collision {d : Nat} (r : YBESolution (Fin d)) :
    collisionK r = d * d * d * d ↔ r.IsLyubashenko := by
  constructor
  · intro hk
    have h1 : ∀ x₁ x₂ y₁ : Fin d,
        ((List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) ≤ d := fun x₁ x₂ y₁ => by
      have hc := List.countP_le_length (p := fun y₂ => collisionPred r x₁ x₂ y₁ y₂) (l := List.finRange d)
      rwa [List.length_finRange] at hc
    have h2 : ∀ x₁ x₂ : Fin d,
        ((List.finRange d).map fun y₁ =>
          (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum ≤ d * d := fun x₁ x₂ => by
      have hs := sum_map_le (List.finRange d) _ (fun _ => d) (fun y₁ _ => h1 x₁ x₂ y₁)
      rwa [sum_map_const, List.length_finRange] at hs
    have h3 : ∀ x₁ : Fin d,
        ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum ≤ d * (d * d) := fun x₁ => by
      have hs := sum_map_le (List.finRange d) _ (fun _ => d * d) (fun x₂ _ => h2 x₁ x₂)
      rwa [sum_map_const, List.length_finRange] at hs
    have heq3 : ∀ x₁ : Fin d,
        ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum = d * (d * d) := by
      intro x₁
      have htop : collisionK r = ((List.finRange d).map (fun _ => d * (d * d))).sum := by
        rw [sum_map_const, List.length_finRange, nat_pow4_assoc]; exact hk
      exact sum_map_eq_of_le_and_sum_eq (List.finRange d) _ _ (fun a _ => h3 a) htop x₁ (List.mem_finRange x₁)
    have heq2 : ∀ x₁ x₂ : Fin d,
        ((List.finRange d).map fun y₁ =>
          (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum = d * d := by
      intro x₁ x₂
      have hmid : ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum =
          ((List.finRange d).map (fun _ => d * d)).sum := by
        rw [sum_map_const, List.length_finRange]; exact heq3 x₁
      exact sum_map_eq_of_le_and_sum_eq (List.finRange d) _ _ (fun a _ => h2 x₁ a) hmid x₂ (List.mem_finRange x₂)
    have heq1 : ∀ x₁ x₂ y₁ : Fin d,
        ((List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) = d := by
      intro x₁ x₂ y₁
      have hbot : ((List.finRange d).map fun y₁ =>
          (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum =
          ((List.finRange d).map (fun _ => d)).sum := by
        rw [sum_map_const, List.length_finRange]; exact heq2 x₁ x₂
      exact sum_map_eq_of_le_and_sum_eq (List.finRange d) _ _ (fun a _ => h1 x₁ x₂ a) hbot y₁ (List.mem_finRange y₁)
    have hall : ∀ x₁ x₂ y₁ y₂ : Fin d, collisionPred r x₁ x₂ y₁ y₂ = true := by
      intro x₁ x₂ y₁ y₂
      have hc : (List.finRange d).countP (fun y₂ => collisionPred r x₁ x₂ y₁ y₂) = (List.finRange d).length :=
        (heq1 x₁ x₂ y₁).trans (List.length_finRange (n := d)).symm
      exact (countP_eq_length_iff _ _).mp hc y₂ (List.mem_finRange y₂)
    constructor
    · intro x₁ x₂ y
      have hp := hall x₁ x₂ y y
      simp only [collisionPred, decide_eq_true_eq] at hp
      exact hp.1
    · intro x y₁ y₂
      have hp := hall x x y₁ y₂
      simp only [collisionPred, decide_eq_true_eq] at hp
      exact hp.2.2.1
  · intro ⟨hlam, hrho⟩
    unfold collisionK
    have hall : ∀ x₁ x₂ y₁ : Fin d,
        ((List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) = d := by
      intro x₁ x₂ y₁
      have hlen : ((List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) = (List.finRange d).length := by
        apply (countP_eq_length_iff _ _).mpr
        intro y₂ _
        simp only [collisionPred, decide_eq_true_eq]
        exact ⟨hlam x₁ x₂ y₁, hlam x₁ x₂ y₂, hrho x₁ y₁ y₂, hrho x₂ y₁ y₂⟩
      exact hlen.trans (List.length_finRange (n := d))
    simp only [hall, sum_map_const, List.length_finRange]
    exact nat_pow4_assoc d

/-- **Theorem T2d (2-Unitary Perfect-Tensor Dichotomy: `K(r) = d^2 ↔ IsBiLatin r`).** -/
public theorem T2d_bilatin_iff_min_collision {d : Nat} (r : YBESolution (Fin d)) :
    collisionK r = d * d ↔ r.IsBiLatin := by
  constructor
  · intro hk
    have hx1_eq : ∀ x₁ : Fin d,
        ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum = d := by
      intro x₁
      have htop : ((List.finRange d).map (fun _ => d)).sum = collisionK r := by
        rw [sum_map_const, List.length_finRange]; exact hk.symm
      exact (sum_map_eq_of_le_and_sum_eq (List.finRange d) (fun _ => d) _
        (fun a _ => inner_x2_ge_d r a) htop x₁ (List.mem_finRange x₁)).symm
    have h_offdiag_zero : ∀ x₁ x₂ y₁ y₂ : Fin d,
        collisionPred r x₁ x₂ y₁ y₂ = true → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ x₂ y₁ y₂ hpred
      let f : Fin d → Nat := fun u =>
        ((List.finRange d).map fun a =>
          (List.finRange d).countP fun b => collisionPred r x₁ u a b).sum
      have hsum_f : ((List.finRange d).map f).sum = d := hx1_eq x₁
      have hfx1_ge : d ≤ f x₁ := by
        have h1 : ∀ y₁ ∈ List.finRange d,
            1 ≤ (List.finRange d).countP fun y₂ => collisionPred r x₁ x₁ y₁ y₂ := fun a _ =>
          countP_ge_one_of_mem_true _ _ a (List.mem_finRange a) (by simp [collisionPred])
        have hs := sum_map_le (List.finRange d) (fun _ => 1) _ h1
        rw [sum_map_const, List.length_finRange, Nat.mul_one] at hs
        exact hs
      have hfx2_pos : 1 ≤ f x₂ := by
        have hc : 1 ≤ (List.finRange d).countP fun b => collisionPred r x₁ x₂ y₁ b :=
          countP_ge_one_of_mem_true _ _ y₂ (List.mem_finRange y₂) hpred
        let g : Fin d → Nat := fun a =>
          (List.finRange d).countP fun b => collisionPred r x₁ x₂ a b
        exact Nat.le_trans hc (mem_le_sum_map (List.finRange d) g y₁ (List.mem_finRange y₁))
      have hx_eq : x₁ = x₂ := by
        by_cases h : x₁ = x₂
        · exact h
        · have hle := pair_le_sum_map (List.finRange d) f x₁ x₂ (List.nodup_finRange d)
            (List.mem_finRange x₁) (List.mem_finRange x₂) h
          rw [hsum_f] at hle
          omega
      subst hx_eq
      have hfx1_le : f x₁ ≤ d :=
        Nat.le_trans (mem_le_sum_map (List.finRange d) f x₁ (List.mem_finRange x₁)) (Nat.le_of_eq hsum_f)
      have hfx1_eq : f x₁ = d := Nat.le_antisymm hfx1_le hfx1_ge
      have hc1 : ((List.finRange d).countP fun b => collisionPred r x₁ x₁ y₁ b) = 1 := by
        have h1 : ∀ a ∈ List.finRange d,
            1 ≤ (List.finRange d).countP fun b => collisionPred r x₁ x₁ a b := fun a _ =>
          countP_ge_one_of_mem_true _ _ a (List.mem_finRange a) (by simp [collisionPred])
        have htop : ((List.finRange d).map (fun _ => 1)).sum = f x₁ := by
          rw [sum_map_const, List.length_finRange, Nat.mul_one]; exact hfx1_eq.symm
        exact (sum_map_eq_of_le_and_sum_eq (List.finRange d) (fun _ => 1) _ h1 htop y₁ (List.mem_finRange y₁)).symm
      have hy_eq : y₁ = y₂ := by
        by_cases h : y₁ = y₂
        · exact h
        · have h2 := countP_ge_two_of_two_mem_true (List.finRange d)
            (fun b => collisionPred r x₁ x₁ y₁ b) y₁ y₂
            (List.nodup_finRange d) (List.mem_finRange y₁) (List.mem_finRange y₂) h
            (by simp [collisionPred]) hpred
          omega
      exact ⟨rfl, hy_eq⟩
    constructor
    · intro x₁ x₂ y hlam
      have hp : collisionPred r x₁ x₂ y y = true := by
        unfold collisionPred
        rw [decide_eq_true_eq]
        exact ⟨hlam, hlam, rfl, rfl⟩
      exact (h_offdiag_zero x₁ x₂ y y hp).1
    · intro x y₁ y₂ hrho
      have hp : collisionPred r x x y₁ y₂ = true := by
        unfold collisionPred
        rw [decide_eq_true_eq]
        exact ⟨rfl, rfl, hrho, hrho⟩
      exact (h_offdiag_zero x x y₁ y₂ hp).2
  · intro ⟨hlam_inj, hrho_inj⟩
    unfold collisionK
    have h_inner : ∀ x₁ x₂ y₁ : Fin d,
        ((List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) =
        if x₁ = x₂ then 1 else 0 := by
      intro x₁ x₂ y₁
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte]
        apply countP_eq_one_of_unique_fin _ y₁
        · simp [collisionPred]
        · intro y₂ hp
          simp only [collisionPred, decide_eq_true_eq] at hp
          exact (hrho_inj x₁ y₁ y₂ hp.2.2.1).symm
      · simp only [hx, ↓reduceIte]
        apply countP_eq_zero_of_forall_false
        intro y₂ _
        simp only [collisionPred, decide_eq_false_iff_not]
        intro h
        exact hx (hlam_inj x₁ x₂ y₁ h.1)
    have h_sum_y1 : ∀ x₁ x₂ : Fin d,
        ((List.finRange d).map fun y₁ =>
          (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum =
        if x₁ = x₂ then d else 0 := by
      intro x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx
        have hstep : ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₁ y₁ y₂) =
            (List.finRange d).map (fun _ => 1) := by
          apply List.map_congr_left
          intro y₁ _
          rw [h_inner x₁ x₁ y₁]; simp
        rw [hstep, sum_map_const, List.length_finRange, Nat.mul_one]
        simp
      · have hstep : ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂) =
            (List.finRange d).map (fun _ => 0) := by
          apply List.map_congr_left
          intro y₁ _
          rw [h_inner x₁ x₂ y₁]; simp [hx]
        rw [hstep, sum_map_const, Nat.mul_zero]
        simp [hx]
    have h_sum_x2 : ∀ x₁ : Fin d,
        ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum = d := by
      intro x₁
      have hstep : ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum) =
          (List.finRange d).map (fun x₂ => if x₁ = x₂ then d else 0) := by
        apply List.map_congr_left
        intro x₂ _
        exact h_sum_y1 x₁ x₂
      rw [hstep]
      have hsum_delta : ∀ (l : List (Fin d)), l.Nodup → x₁ ∈ l →
          (l.map fun x₂ => if x₁ = x₂ then d else 0).sum = d := by
        intro l hnd hm
        induction l with
        | nil => cases hm
        | cons hd tl ih =>
          have hnc := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          cases List.mem_cons.mp hm with
          | inl heq =>
            subst heq
            simp only [↓reduceIte]
            have hz : (tl.map fun x₂ => if x₁ = x₂ then d else 0) = tl.map (fun _ => 0) := by
              apply List.map_congr_left
              intro z hz
              have hne : x₁ ≠ z := fun he => hnc.1 (he ▸ hz)
              simp [hne]
            rw [hz, sum_map_const, Nat.mul_zero, Nat.add_zero]
          | inr hmt =>
            have hne : x₁ ≠ hd := fun he => hnc.1 (he ▸ hmt)
            simp only [hne, ↓reduceIte, Nat.zero_add]
            exact ih hnc.2 hmt
      exact hsum_delta (List.finRange d) (List.nodup_finRange d) (List.mem_finRange x₁)
    have houter : ((List.finRange d).map fun x₁ =>
        ((List.finRange d).map fun x₂ =>
          ((List.finRange d).map fun y₁ =>
            (List.finRange d).countP fun y₂ => collisionPred r x₁ x₂ y₁ y₂).sum).sum) =
        (List.finRange d).map (fun _ => d) := by
      apply List.map_congr_left
      intro x₁ _
      exact h_sum_x2 x₁
    rw [houter, sum_map_const, List.length_finRange]

-- ============================================================================
-- LINK 3: INDECOMPOSABILITY & IRRETRACTABILITY RIGIDITY + RUMP BIJECTION (T3)
-- ============================================================================

/-- A non-trivial decomposition of a YBE solution `(X, r)`. -/
@[expose] public def YBESolution.IsDecomposable {X : Type} (r : YBESolution X) : Prop :=
  ∃ P : X → Prop, (∃ y, P y) ∧ (∃ z, ¬ P z) ∧ (∀ x y, P y → P (r.lam x y))

/-- Irretractability: no two distinct elements share the same left map `λ_x`. -/
@[expose] public def YBESolution.IsIrretractable {X : Type} (r : YBESolution X) : Prop :=
  ∀ x₁ x₂, (∀ y, r.lam x₁ y = r.lam x₂ y) → x₁ = x₂

/-- **Theorem T3a (Indecomposability Rigidity of 2-Unitary YBE Perfect Tensors).** -/
public theorem T3a_bilatin_implies_indecomposable {X : Type} {r : YBESolution X}
    (hbi : StrongBiLatin r) : ¬ r.IsDecomposable := by
  rintro ⟨P, ⟨y, hy⟩, ⟨z, hnz⟩, hinv⟩
  let x := hbi.lamColInv z y
  have h1 : P (r.lam x y) := hinv x y hy
  rw [hbi.lamCol_right_inv z y] at h1
  exact hnz h1

/-- **Theorem T3b (Irretractability Rigidity of 2-Unitary YBE Perfect Tensors).** -/
public theorem T3b_bilatin_implies_irretractable {X : Type} [Nonempty X] {r : YBESolution X}
    (hbi : r.IsBiLatin) : r.IsIrretractable := by
  intro x₁ x₂ heq
  exact Nonempty.elim (inferInstance : Nonempty X) fun y => hbi.1 x₁ x₂ y (heq y)

/-- Constructive Non-Degenerate Cycle Set (Rump 2005). -/
public class CycleSet (X : Type) where
  mul : X → X → X
  ldiv : X → X → X
  diagInv : X → X
  mul_ldiv : ∀ x y, mul x (ldiv x y) = y
  ldiv_mul : ∀ x y, ldiv x (mul x y) = y
  diag_diagInv : ∀ x, mul (diagInv x) (diagInv x) = x
  diagInv_diag : ∀ x, diagInv (mul x x) = x
  cycloid : ∀ x y z, mul (mul x y) (mul x z) = mul (mul y x) (mul y z)

public theorem CycleSet.left_cancel {X : Type} [CycleSet X] {x y z : X}
    (h : CycleSet.mul x y = CycleSet.mul x z) : y = z := by
  have h1 := congrArg (CycleSet.ldiv x) h
  rw [CycleSet.ldiv_mul, CycleSet.ldiv_mul] at h1
  exact h1

public theorem CycleSet.diag_cancel {X : Type} [CycleSet X] {x y : X}
    (h : CycleSet.mul x x = CycleSet.mul y y) : x = y := by
  have h1 := congrArg CycleSet.diagInv h
  rw [CycleSet.diagInv_diag, CycleSet.diagInv_diag] at h1
  exact h1

/-- **Theorem T3c (Rump's Bijection: Cycle Set → Involutive YBE Solution).** -/
public theorem T3c_rump_bijection_ybe_involutive {X : Type} [CycleSet X] :
    let lam := fun x y : X => CycleSet.ldiv x y
    let rho := fun x y : X => CycleSet.mul (CycleSet.ldiv x y) x
    (∀ x y, lam (lam x y) (rho x y) = x ∧ rho (lam x y) (rho x y) = y) ∧
    (∀ x y z,
      let a1 := lam x y; let b1 := rho x y
      let b2 := lam b1 z; let c2 := rho b1 z
      let a3 := lam a1 b2; let b3 := rho a1 b2
      let u1 := lam y z; let v1 := rho y z
      let w2 := lam x u1; let u2 := rho x u1
      let u3 := lam u2 v1; let v3 := rho u2 v1
      a3 = w2 ∧ b3 = u3 ∧ c2 = v3) := by
  dsimp only
  constructor
  · intro x y
    constructor
    · exact CycleSet.ldiv_mul (CycleSet.ldiv x y) x
    · rw [CycleSet.ldiv_mul (CycleSet.ldiv x y) x]
      exact CycleSet.mul_ldiv x y
  · intro x y z
    let a1 := CycleSet.ldiv x y
    let b1 := CycleSet.mul a1 x
    let b2 := CycleSet.ldiv b1 z
    let c2 := CycleSet.mul b2 b1
    let a3 := CycleSet.ldiv a1 b2
    let b3 := CycleSet.mul a3 a1
    let u1 := CycleSet.ldiv y z
    let v1 := CycleSet.mul u1 y
    let w2 := CycleSet.ldiv x u1
    let u2 := CycleSet.mul w2 x
    let u3 := CycleSet.ldiv u2 v1
    let v3 := CycleSet.mul u3 u2
    have hxa1 : CycleSet.mul x a1 = y := CycleSet.mul_ldiv x y
    have hb1b2 : CycleSet.mul b1 b2 = z := CycleSet.mul_ldiv b1 z
    have ha1a3 : CycleSet.mul a1 a3 = b2 := CycleSet.mul_ldiv a1 b2
    have hyu1 : CycleSet.mul y u1 = z := CycleSet.mul_ldiv y z
    have hxw2 : CycleSet.mul x w2 = u1 := CycleSet.mul_ldiv x u1
    have hu2u3 : CycleSet.mul u2 u3 = v1 := CycleSet.mul_ldiv u2 v1
    have h_a3_eq_w2 : a3 = w2 := by
      have hcyc := CycleSet.cycloid x a1 a3
      have h1 : CycleSet.mul (CycleSet.mul x a1) (CycleSet.mul x a3) =
                CycleSet.mul (CycleSet.mul x a1) (CycleSet.mul x w2) := by
        rw [hcyc]
        have hstep1 : CycleSet.mul (CycleSet.mul a1 x) (CycleSet.mul a1 a3) = z := by
          change CycleSet.mul b1 (CycleSet.mul a1 a3) = z
          rw [ha1a3, hb1b2]
        have hstep2 : CycleSet.mul (CycleSet.mul x a1) (CycleSet.mul x w2) = z := by
          rw [hxa1, hxw2, hyu1]
        exact hstep1.trans hstep2.symm
      exact CycleSet.left_cancel (CycleSet.left_cancel h1)
    have h_b3_eq_u3 : b3 = u3 := by
      have hu2_eq : u2 = CycleSet.mul a3 x := by
        change CycleSet.mul w2 x = CycleSet.mul a3 x
        rw [h_a3_eq_w2]
      have hcyc := CycleSet.cycloid a3 x a1
      have h1 : CycleSet.mul u2 b3 = CycleSet.mul u2 u3 := by
        have hstep1 : CycleSet.mul (CycleSet.mul a3 x) b3 = v1 := by
          change CycleSet.mul (CycleSet.mul a3 x) (CycleSet.mul a3 a1) = v1
          rw [hcyc, hxa1, h_a3_eq_w2, hxw2]
        rw [hu2_eq]
        exact hstep1.trans (hu2u3.symm.trans (by rw [hu2_eq]))
      exact CycleSet.left_cancel h1
    have h_c2_eq_v3 : c2 = v3 := by
      have hcyc := CycleSet.cycloid a1 a3 x
      change CycleSet.mul b2 b1 = CycleSet.mul u3 u2
      rw [← ha1a3]
      change CycleSet.mul (CycleSet.mul a1 a3) (CycleSet.mul a1 x) = CycleSet.mul u3 u2
      rw [hcyc]
      change CycleSet.mul b3 (CycleSet.mul a3 x) = CycleSet.mul u3 u2
      rw [h_b3_eq_u3]
      have hu2_eq : CycleSet.mul a3 x = u2 := by
        change CycleSet.mul a3 x = CycleSet.mul w2 x
        rw [h_a3_eq_w2]
      rw [hu2_eq]
    exact ⟨h_a3_eq_w2, h_b3_eq_u3, h_c2_eq_v3⟩

/-- **Theorem T3d (Complete No-Go at `d = 2`: No 2-Unitary YBE Solution Exists,
    Even Non-Involutive or Nonlinear).** -/
public theorem T3d_no_bilatin_bijection_d2 (lam rho : Fin 2 → Fin 2 → Fin 2)
    (h_lam_row : ∀ x y₁ y₂, lam x y₁ = lam x y₂ → y₁ = y₂)
    (h_lam_col : ∀ x₁ x₂ y, lam x₁ y = lam x₂ y → x₁ = x₂)
    (h_rho_row : ∀ x y₁ y₂, rho x y₁ = rho x y₂ → y₁ = y₂)
    (h_rho_col : ∀ x₁ x₂ y, rho x₁ y = rho x₂ y → x₁ = x₂) :
    ¬ (∀ x₁ y₁ x₂ y₂, lam x₁ y₁ = lam x₂ y₂ → rho x₁ y₁ = rho x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) := by
  intro hbij
  have hlat : ∀ (f : Fin 2 → Fin 2 → Fin 2),
      (∀ x y₁ y₂, f x y₁ = f x y₂ → y₁ = y₂) →
      (∀ x₁ x₂ y, f x₁ y = f x₂ y → x₁ = x₂) →
      f 0 0 = f 1 1 := by
    intro f hr hc
    have h01 : f 0 0 ≠ f 0 1 := fun h => absurd (hr 0 0 1 h) (by decide)
    have h11 : f 1 1 ≠ f 0 1 := fun h => absurd (hc 1 0 1 h) (by decide)
    have hv00 : (f 0 0).val < 2 := (f 0 0).isLt
    have hv01 : (f 0 1).val < 2 := (f 0 1).isLt
    have hv11 : (f 1 1).val < 2 := (f 1 1).isLt
    apply Fin.ext
    have hne1 : (f 0 0).val ≠ (f 0 1).val := fun h => h01 (Fin.ext h)
    have hne2 : (f 1 1).val ≠ (f 0 1).val := fun h => h11 (Fin.ext h)
    omega
  have hl := hlat lam h_lam_row h_lam_col
  have hr := hlat rho h_rho_row h_rho_col
  have hcontra := (hbij 0 0 1 1 hl hr).1
  exact absurd hcontra (by decide)

/-- **Theorem T3e (Cartesian Product Closure of 2-Unitary YBE Perfect Tensors).** -/
@[expose] public def YBESolution.prod {X₁ X₂ : Type} (r₁ : YBESolution X₁) (r₂ : YBESolution X₂) :
    YBESolution (X₁ × X₂) where
  lam a b := (r₁.lam a.1 b.1, r₂.lam a.2 b.2)
  rho a b := (r₁.rho a.1 b.1, r₂.rho a.2 b.2)
  lamInv a b := (r₁.lamInv a.1 b.1, r₂.lamInv a.2 b.2)
  rhoInv a b := (r₁.rhoInv a.1 b.1, r₂.rhoInv a.2 b.2)
  lam_left_inv a b := Prod.ext (r₁.lam_left_inv a.1 b.1) (r₂.lam_left_inv a.2 b.2)
  lam_right_inv a b := Prod.ext (r₁.lam_right_inv a.1 b.1) (r₂.lam_right_inv a.2 b.2)
  rho_left_inv a b := Prod.ext (r₁.rho_left_inv a.1 b.1) (r₂.rho_left_inv a.2 b.2)
  rho_right_inv a b := Prod.ext (r₁.rho_right_inv a.1 b.1) (r₂.rho_right_inv a.2 b.2)
  ybe x y z := by
    have h1 := r₁.ybe x.1 y.1 z.1
    have h2 := r₂.ybe x.2 y.2 z.2
    exact ⟨Prod.ext h1.1 h2.1, Prod.ext h1.2.1 h2.2.1, Prod.ext h1.2.2 h2.2.2⟩

public theorem T3e_prod_preserves_bilatin {X₁ X₂ : Type} {r₁ : YBESolution X₁} {r₂ : YBESolution X₂}
    (h₁ : r₁.IsBiLatin) (h₂ : r₂.IsBiLatin) : (r₁.prod r₂).IsBiLatin := by
  constructor
  · intro x₁ x₂ y heq
    exact Prod.ext (h₁.1 x₁.1 x₂.1 y.1 (congrArg Prod.fst heq))
                   (h₂.1 x₁.2 x₂.2 y.2 (congrArg Prod.snd heq))
  · intro x y₁ y₂ heq
    exact Prod.ext (h₁.2 x.1 y₁.1 y₂.1 (congrArg Prod.fst heq))
                   (h₂.2 x.2 y₁.2 y₂.2 (congrArg Prod.snd heq))

public theorem T3e_prod_preserves_involutive {X₁ X₂ : Type} {r₁ : YBESolution X₁} {r₂ : YBESolution X₂}
    (h₁ : r₁.IsInvolutive) (h₂ : r₂.IsInvolutive) : (r₁.prod r₂).IsInvolutive := by
  intro x y
  exact ⟨Prod.ext (h₁ x.1 y.1).1 (h₂ x.2 y.2).1, Prod.ext (h₁ x.1 y.1).2 (h₂ x.2 y.2).2⟩

end YbeAtlas
