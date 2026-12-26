import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import Coelestis.Inorganic.BondValence

/-!
# IC-12 · Exact bond-valence sums without Pauling's second rule

**Theory.** Finite bond graph of `BondValence`. Pauling's rule asks that the strengths
`zC / (coordination number)` received by each anion add up to its charge.

**Results.** Equal bonds around each cation cannot be dropped in `bondValenceSums_pauling_iff`: a
trivalent cation with a double and a single bond and a monovalent cation, with two divalent
anions (the connectivity of O=M–O–H), has exact bond-valence sums with positive valences while
the Pauling sums are `3/2` and `5/2` (`pauling_rule_fails_unequal_bonds`). What survives is the
mean: if every cation has a bond, the deviations of the Pauling sums add up to the charge
imbalance, hence to zero for a neutral compound (`pauling_deviation_sum`).

**Proof sketch.** Finite sums; summation by cations of `zC/n` over `n` bonds.

**Not covered.** Existence of valences for a given graph (treated in the accompanying note),
empirical statistics.
Catalogue id: IC-12 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Inorganic

/-- Exact positive bond valences and neutrality do not imply Pauling's second rule. -/
theorem pauling_rule_fails_unequal_bonds :
    ∃ (cation anion : Fin 3 → Fin 2) (weight : Fin 3 → ℝ) (zC zA : Fin 2 → ℝ),
      (∀ e, 0 < weight e) ∧ (∀ c, bondValenceSum cation weight c = zC c) ∧
      (∀ a, bondValenceSum anion weight a = zA a) ∧
      bondValenceSum anion (paulingBondStrength cation zC) 0 = 3 / 2 ∧
      bondValenceSum anion (paulingBondStrength cation zC) 1 = 5 / 2 ∧
      zA 0 = 2 ∧ zA 1 = 2 := by
  refine ⟨![0, 0, 1], ![0, 1, 1], ![2, 1, 1], ![3, 1], ![2, 2], ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro e
    fin_cases e <;> norm_num
  · intro c
    rw [bondValenceSum, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases c <;> simp <;> norm_num
  · intro a
    rw [bondValenceSum, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases a <;> simp <;> norm_num
  · have h0 : (Finset.univ.filter fun f : Fin 3 =>
        (![0, 0, 1] : Fin 3 → Fin 2) f = (![0, 0, 1] : Fin 3 → Fin 2) 0).card = 2 := by decide
    rw [bondValenceSum, Finset.sum_filter, Fin.sum_univ_three]
    simp only [paulingBondStrength, h0]
    simp
  · have h1 : (Finset.univ.filter fun f : Fin 3 =>
        (![0, 0, 1] : Fin 3 → Fin 2) f = (![0, 0, 1] : Fin 3 → Fin 2) 1).card = 2 := by decide
    have h2 : (Finset.univ.filter fun f : Fin 3 =>
        (![0, 0, 1] : Fin 3 → Fin 2) f = (![0, 0, 1] : Fin 3 → Fin 2) 2).card = 1 := by decide
    rw [bondValenceSum, Finset.sum_filter, Fin.sum_univ_three]
    simp only [paulingBondStrength, h1, h2]
    simp
    norm_num

/-- The deviations of the Pauling sums from the anion charges add up to the total cation charge
minus the total anion charge, whenever every cation has at least one bond. -/
theorem pauling_deviation_sum {E C A : Type*} [Fintype E] [Fintype C] [Fintype A]
    [DecidableEq C] [DecidableEq A] (cation : E → C) (anion : E → A) (zC : C → ℝ) (zA : A → ℝ)
    (hBonded : ∀ c, ∃ e, cation e = c) :
    ∑ a, (bondValenceSum anion (paulingBondStrength cation zC) a - zA a) =
      ∑ c, zC c - ∑ a, zA a := by
  have hAnion : ∑ a, bondValenceSum anion (paulingBondStrength cation zC) a =
      ∑ e, paulingBondStrength cation zC e :=
    Finset.sum_fiberwise Finset.univ anion (paulingBondStrength cation zC)
  have hCation : ∑ c, bondValenceSum cation (paulingBondStrength cation zC) c =
      ∑ e, paulingBondStrength cation zC e :=
    Finset.sum_fiberwise Finset.univ cation (paulingBondStrength cation zC)
  have hEach : ∀ c, bondValenceSum cation (paulingBondStrength cation zC) c = zC c := by
    intro c
    obtain ⟨e₀, he₀⟩ := hBonded c
    have hMem : e₀ ∈ Finset.univ.filter (fun f => cation f = c) := by simp [he₀]
    have hCard : ((Finset.univ.filter (fun f => cation f = c)).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr ⟨e₀, hMem⟩)
    have hConst : ∀ e ∈ Finset.univ.filter (fun f => cation f = c),
        paulingBondStrength cation zC e =
          zC c / ((Finset.univ.filter (fun f => cation f = c)).card : ℝ) := by
      intro e he
      have hce : cation e = c := (Finset.mem_filter.mp he).2
      unfold paulingBondStrength
      rw [hce]
    unfold bondValenceSum
    rw [Finset.sum_congr rfl hConst, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hCard
  rw [Finset.sum_sub_distrib, hAnion, ← hCation]
  simp only [hEach]

end Coelestis.Inorganic
