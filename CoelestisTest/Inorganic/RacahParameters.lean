import Coelestis.Inorganic.RacahParameters

/-!
# Tests for IC-02 · Racah parameters and the `d²` term energies

1. **The hypotheses can hold** (the corollaries are not vacuous): the Racah energies satisfy the
   diagonal-sum rule for every `F⁰, F², F⁴`, and with `F² = 49`, `F⁴ = 0` (so `B = 1`, `C = 0`)
   also the sign conditions of `d2_hund_ground`.
2. **Known answers** for the Gaunt coefficients, from the Condon–Shortley table:
   `c²(2,2) = −2/7`, `c⁴(0,0) = 6/21`, `c²(2,1)² = 6/49`, `c⁴(2,−2)² = 70/441`, and `c²(2,−1) = 0`
   (`|Δm| = 3 > k`).
3. **Known answers** for the determinants: `|2α 1α|` (the only microstate with
   `M_L = 3, M_S = 1`, i.e. pure `³F`) has repulsion `F⁰ − 8F₂ − 9F₄`; the `(M_L, 2M_S) = (0, 0)`
   block holds five microstates.
4. **Racah from Slater–Condon**: with `F⁰ = 1`, `F² = 49`, `F⁴ = 441` (`F₂ = F₄ = 1`) one gets
   `A = −48`, `B = −4`, `C = 35`.
-/

namespace Coelestis.Inorganic.RacahTest

open Coelestis.Inorganic

/-- The Racah term energies of `d²` as a function of the term `(L, 2S)`. -/
private noncomputable def racahEnergy (F0 F2 F4 : ℝ) : ℕ × ℕ → ℝ := fun t =>
  if t = (3, 2) then racahA F0 F2 F4 - 8 * racahB F0 F2 F4
  else if t = (1, 2) then racahA F0 F2 F4 + 7 * racahB F0 F2 F4
  else if t = (4, 0) then racahA F0 F2 F4 + 4 * racahB F0 F2 F4 + 2 * racahC F0 F2 F4
  else if t = (2, 0) then racahA F0 F2 F4 - 3 * racahB F0 F2 F4 + 2 * racahC F0 F2 F4
  else racahA F0 F2 F4 + 14 * racahB F0 F2 F4 + 7 * racahC F0 F2 F4

/-- Test 1: the Racah energies satisfy the diagonal-sum rule. -/
private theorem racahEnergy_rule (F0 F2 F4 : ℝ) (a b : ℤ) :
    d2BlockSum F0 F2 F4 a b =
      (d2Terms.map fun t => ((termBox t).count (a, b) : ℝ) * racahEnergy F0 F2 F4 t).sum :=
  (d2_term_energies F0 F2 F4 _).mpr (by simp [racahEnergy]) a b

/-- Test 1: the Hund corollary applies for `F² = 49`, `F⁴ = 0`. -/
example : ∀ t ∈ d2Terms, t ≠ (3, 2) → racahEnergy 0 49 0 (3, 2) < racahEnergy 0 49 0 t :=
  d2_hund_ground 0 49 0 _ (racahEnergy_rule 0 49 0) (by norm_num [racahB])
    (by norm_num [racahC])

/-- Test 2: Gaunt coefficients. -/
example : dGaunt 2 2 2 = -2 / 7 := by
  have := dGaunt_diag_eq (k := 2) (by decide) ((4 : Fin 5), true)
  simpa [SpinOrbital.ml, dGauntDiagQ] using this

example : dGaunt 4 0 0 = 6 / 21 := by
  have := dGaunt_diag_eq (k := 4) (by decide) ((2 : Fin 5), true)
  simp [SpinOrbital.ml, dGauntDiagQ] at this
  rw [this]

example : dGaunt 2 2 1 ^ 2 = 6 / 49 := by
  rw [dGaunt_sq, show (25 * dThreeJSqQ 2 0 0 * dThreeJSqQ 2 2 1 : ℚ) = 6 / 49 by decide +kernel]
  norm_num

example : dGaunt 4 2 (-2) ^ 2 = 70 / 441 := by
  rw [dGaunt_sq, show (25 * dThreeJSqQ 4 0 0 * dThreeJSqQ 4 2 (-2) : ℚ) = 70 / 441 by decide +kernel]
  norm_num

example : dGaunt 2 2 (-1) = 0 := by
  simp [dGaunt, dThreeJ]

/-- Test 3: the `³F` determinant `|2α 1α|` and the size of the `(0, 0)` block. -/
example (F0 F2 F4 : ℝ) : d2BlockSum F0 F2 F4 3 2 = F0 - 8 * (F2 / 49) - 9 * (F4 / 441) := by
  rw [d2BlockSum_eq, show blockQ 0 3 2 = 1 by decide +kernel,
    show blockQ 2 3 2 = -8 / 49 by decide +kernel, show blockQ 4 3 2 = -9 / 441 by decide +kernel]
  push_cast; ring

example : ((microstates 2 2).filter (fun s => (totalML s, totalTwoMS s) = (0, 0))).card = 5 := by
  decide +kernel

/-- Test 4: Racah parameters from `F⁰ = 1`, `F² = 49`, `F⁴ = 441`. -/
example : racahA 1 49 441 = -48 ∧ racahB 1 49 441 = -4 ∧ racahC 1 49 441 = 35 := by
  norm_num [racahA, racahB, racahC]

end Coelestis.Inorganic.RacahTest
