import Coelestis.Inorganic.RacahD3Quartets

/-!
# Tests for IC-14 (extension of IC-02) · quartet terms of `d³`

1. **The hypotheses can hold** (the corollaries are not vacuous): the Racah quartet energies
   satisfy the diagonal-sum rule for every `F⁰, F², F⁴`, and with `F⁰ = 49`, `F² = 294`,
   `F⁴ = 441` (`A = 0`, `B = 1`, `C = 35`) also the sign condition `B > 0` of `d3_quartet_hund`.
2. **Known answers** for the blocks: `(M_L, 2M_S) = (3, 3)` holds one determinant and `(1, 3)` two;
   at `F⁰ = 49`, `F² = 294`, `F⁴ = 441` the block sums are `3F⁰ − 15F₂ − 72F₄ = −15` and
   `6F⁰ − 15F₂ − 219F₄ = −15`, so `E(⁴P) − E(⁴F) = (−15 − (−15)) − (−15) = 15 = 15B`, computed
   from the block tables alone, without the headline theorem.
3. **Known answer for the separation** at `B = 1` through `d3_quartet_separation`, and at a second
   point `F⁰ = 98`, `F² = 588`, `F⁴ = 882` (`A = 0`, `B = 2`, `C = 70`): `E(⁴P) − E(⁴F) = 30`.
-/

namespace Coelestis.Inorganic.RacahD3QuartetsTest

open Coelestis.Inorganic

/-- The Racah quartet energies of `d³` as a function of the term `(L, 2S)`. -/
private noncomputable def quartetEnergy (F0 F2 F4 : ℝ) : ℕ × ℕ → ℝ := fun t =>
  if t = (3, 3) then 3 * racahA F0 F2 F4 - 15 * racahB F0 F2 F4 else 3 * racahA F0 F2 F4

/-- Test 1: the Racah quartet energies satisfy the diagonal-sum rule. -/
private theorem quartetEnergy_rule (F0 F2 F4 : ℝ) (a : ℤ) :
    d3BlockSum F0 F2 F4 a 3 =
      (d3QuartetTerms.map fun t =>
        ((termBox t).count (a, 3) : ℝ) * quartetEnergy F0 F2 F4 t).sum :=
  (d3_quartet_energies F0 F2 F4 _).mpr (by simp [quartetEnergy]) a

/-- Test 1: the Racah parameters of the witness point. -/
example : racahA 49 294 441 = 0 ∧ racahB 49 294 441 = 1 ∧ racahC 49 294 441 = 35 := by
  norm_num [racahA, racahB, racahC]

/-- Test 1: the Hund corollary applies at `B = 1`. -/
example : quartetEnergy 49 294 441 (3, 3) < quartetEnergy 49 294 441 (1, 3) :=
  d3_quartet_hund 49 294 441 _ (quartetEnergy_rule 49 294 441) (by norm_num [racahB])

/-- Test 2: block sizes. -/
example : ((microstates 2 3).filter (fun s => (totalML s, totalTwoMS s) = (3, 3))).card = 1 := by
  decide +kernel

example : ((microstates 2 3).filter (fun s => (totalML s, totalTwoMS s) = (1, 3))).card = 2 := by
  decide +kernel

/-- Test 2: block sums at `F⁰ = 49`, `F² = 294`, `F⁴ = 441`. -/
private theorem block33 : d3BlockSum 49 294 441 3 3 = -15 := by
  rw [d3BlockSum_eq, show d3BlockQ 0 3 3 = 3 by decide +kernel,
    show d3BlockQ 2 3 3 = -15 / 49 by decide +kernel,
    show d3BlockQ 4 3 3 = -72 / 441 by decide +kernel]
  norm_num

private theorem block13 : d3BlockSum 49 294 441 1 3 = -15 := by
  rw [d3BlockSum_eq, show d3BlockQ 0 1 3 = 6 by decide +kernel,
    show d3BlockQ 2 1 3 = -15 / 49 by decide +kernel,
    show d3BlockQ 4 1 3 = -219 / 441 by decide +kernel]
  norm_num

/-- Test 2: `E(⁴P) − E(⁴F) = (block(1,3) − block(3,3)) − block(3,3) = 15` from the tables alone. -/
example : (d3BlockSum 49 294 441 1 3 - d3BlockSum 49 294 441 3 3) -
    d3BlockSum 49 294 441 3 3 = 15 := by
  rw [block13, block33]; norm_num

/-- Test 3: the separation is `15` at `B = 1` and `30` at `B = 2`. -/
example (E : ℕ × ℕ → ℝ)
    (hRule : ∀ a : ℤ, d3BlockSum 49 294 441 a 3 =
      (d3QuartetTerms.map fun t => ((termBox t).count (a, 3) : ℝ) * E t).sum) :
    E (1, 3) - E (3, 3) = 15 := by
  rw [d3_quartet_separation 49 294 441 E hRule]; norm_num [racahB]

example : quartetEnergy 98 588 882 (1, 3) - quartetEnergy 98 588 882 (3, 3) = 30 := by
  rw [d3_quartet_separation 98 588 882 _ (quartetEnergy_rule 98 588 882)]; norm_num [racahB]

end Coelestis.Inorganic.RacahD3QuartetsTest
