import Coelestis.AMOPhysics.GroundStateLatticePositivity
import Mathlib.Tactic

/-!
# AM-59 · Sharpness of lattice ground-state positivity

`discrete_gp_stationary_strict_pos` upgrades a nonnegative nonzero stationary amplitude to a
strictly positive one when all hoppings are nonnegative and the hopping graph is connected.
This module shows that three of its hypotheses cannot be dropped.

* Without `u ≥ 0`: on two sites `u = (1, −1)` is stationary with `μ = 1 + g`.
* Without `w ≥ 0`: on three sites with one negative hopping `u = (0, 1, 1)` is stationary.
* Connectivity is necessary: for given nonnegative `w` and any `g`, `μ`, strict positivity of every
  nonnegative nonzero stationary amplitude for every trap is equivalent to connectivity.

Setting: finite sites, real amplitudes, unit-coefficient cubic term. No minimization is involved.

Proof sketch: if `j` is not reachable from `i`, the indicator of the complement of the reachable
set of `i` is stationary for the trap `V_a = Σ_b w_ab u_b + μ − g` and vanishes at `i`.

Catalogue id: AM-59. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Dropping `u ≥ 0`: a sign-changing stationary amplitude on a connected two-site lattice. -/
theorem discrete_gp_sign_changing_stationary (g : ℝ) :
    ∃ (V : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (μ : ℝ) (u : Fin 2 → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∃ i, 0 < u i) ∧
      (∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) ∧
      (∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ¬ ∀ i, 0 < u i := by
  refine ⟨fun _ => 0, fun i j => if i = j then 0 else 1, 1 + g, ![1, -1],
    ?_, ⟨0, by norm_num⟩, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j <;> simp [hij]
  · intro i j
    by_cases hij : i = j
    · subst hij
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [hij])
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two] <;> ring
  · intro h
    have hOne := h 1
    norm_num at hOne

/-- Dropping `w ≥ 0`: a nonnegative stationary amplitude with a zero on three connected sites. -/
theorem discrete_gp_negative_hopping_zero (g : ℝ) :
    ∃ (V : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (μ : ℝ) (u : Fin 3 → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      (∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) ∧
      (∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ¬ ∀ i, 0 < u i := by
  let w : Fin 3 → Fin 3 → ℝ := ![![0, 1, -1], ![1, 0, 1], ![-1, 1, 0]]
  have h01 : Relation.ReflTransGen (fun a b => 0 < w a b) 0 1 :=
    Relation.ReflTransGen.single (by simp [w])
  have h10 : Relation.ReflTransGen (fun a b => 0 < w a b) 1 0 :=
    Relation.ReflTransGen.single (by simp [w])
  have h12 : Relation.ReflTransGen (fun a b => 0 < w a b) 1 2 :=
    Relation.ReflTransGen.single (by simp [w])
  have h21 : Relation.ReflTransGen (fun a b => 0 < w a b) 2 1 :=
    Relation.ReflTransGen.single (by simp [w])
  refine ⟨![0, 1, 1], w, g, ![0, 1, 1], ?_, ⟨1, by norm_num⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j
    exacts [.refl, h01, h01.trans h12, h10, .refl, h12, h21.trans h10, h21, .refl]
  · intro i
    fin_cases i <;> simp [w, Fin.sum_univ_three] <;> ring
  · intro h
    have hZero := h 0
    norm_num at hZero

/-- For nonnegative hoppings, connectivity is equivalent to strict positivity of all nonnegative
nonzero stationary amplitudes over all traps, at any fixed interaction and chemical potential. -/
theorem discrete_gp_connected_iff_strict_pos {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (g μ : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    (∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) ↔
      ∀ (V u : ι → ℝ), (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) →
        (∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) → ∀ i, 0 < u i := by
  classical
  constructor
  · intro hConnected V u hu hMass hStationary
    exact discrete_gp_stationary_strict_pos V w g μ u hw hu hMass hConnected hStationary
  · intro h i j
    by_contra hij
    let r : ι → Prop := fun a => Relation.ReflTransGen (fun a b => 0 < w a b) i a
    let u : ι → ℝ := fun a => if r a then 0 else 1
    have hIn : ∀ a, r a → u a = 0 := fun a ha => if_pos ha
    have hOut : ∀ a, ¬ r a → u a = 1 := fun a ha => if_neg ha
    have hStop : ∀ a, r a → ∑ b, w a b * u b = 0 := by
      intro a ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : r b
      · rw [hIn b hb, mul_zero]
      · have hZero : w a b = 0 :=
          le_antisymm (not_lt.mp fun hPos => hb (Relation.ReflTransGen.tail ha hPos)) (hw a b)
        rw [hZero, zero_mul]
    have hNonneg : ∀ a, 0 ≤ u a := by
      intro a
      by_cases ha : r a
      · exact (hIn a ha).ge
      · rw [hOut a ha]
        exact zero_le_one
    have hMass : ∃ a, 0 < u a := ⟨j, by rw [hOut j hij]; exact one_pos⟩
    have hStationary : ∀ a, ((∑ b, w a b * u b) + μ - g) * u a - (∑ b, w a b * u b) +
        g * u a ^ 3 = μ * u a := by
      intro a
      by_cases ha : r a
      · rw [hStop a ha, hIn a ha]
        ring
      · rw [hOut a ha]
        ring
    have hPos := h (fun a => (∑ b, w a b * u b) + μ - g) u hNonneg hMass hStationary i
    exact hPos.ne' (hIn i Relation.ReflTransGen.refl)

end Coelestis.AMOPhysics
