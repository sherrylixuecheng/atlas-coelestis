import Mathlib

/-!
# CP-21 · Simon–Lieb cut on a zero-field diamond

The diamond has two parallel two-bond paths between its terminals.
Removing the common cosh factors leaves one factor 1+tσᵢσⱼ per
edge. Summing the four spins gives the exact terminal correlation
(ab+cd)/(1+abcd). The two individual path contributions are
the separator bound. A cut with arbitrary paths and separator
vertices needs the general random-line argument.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

def diamondSpin (b : Bool) : ℝ := if b then 1 else -1

def diamondWeight (a b c d : ℝ) (x y u v : Bool) : ℝ :=
  (1 + a * diamondSpin x * diamondSpin u) *
  (1 + b * diamondSpin u * diamondSpin y) *
  (1 + c * diamondSpin x * diamondSpin v) *
  (1 + d * diamondSpin v * diamondSpin y)

noncomputable def simonLiebDiamondCorrelation (a b c d : ℝ) : ℝ :=
  (∑ x : Bool, ∑ y : Bool, ∑ u : Bool, ∑ v : Bool,
    diamondSpin x * diamondSpin y * diamondWeight a b c d x y u v) /
  (∑ x : Bool, ∑ y : Bool, ∑ u : Bool, ∑ v : Bool,
    diamondWeight a b c d x y u v)

theorem simon_lieb_diamond_formula (a b c d : ℝ) :
    simonLiebDiamondCorrelation a b c d = (a * b + c * d) / (1 + a * b * c * d) := by
  have hnum : (∑ x : Bool, ∑ y : Bool, ∑ u : Bool, ∑ v : Bool,
      diamondSpin x * diamondSpin y * diamondWeight a b c d x y u v) =
      16 * (a * b + c * d) := by
    simp only [Fintype.sum_bool, diamondWeight, diamondSpin, if_true, Bool.false_eq_true, if_false]
    ring
  have hden : (∑ x : Bool, ∑ y : Bool, ∑ u : Bool, ∑ v : Bool,
      diamondWeight a b c d x y u v) = 16 * (1 + a * b * c * d) := by
    simp only [Fintype.sum_bool, diamondWeight, diamondSpin, if_true, Bool.false_eq_true, if_false]
    ring
  rw [simonLiebDiamondCorrelation, hnum, hden, mul_div_mul_left _ _ (by norm_num : (16 : ℝ) ≠ 0)]

theorem simon_lieb_diamond_cut (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    simonLiebDiamondCorrelation a b c d ≤ a * b + c * d := by
  rw [simon_lieb_diamond_formula]
  have h : 1 ≤ 1 + a * b * c * d := le_add_of_nonneg_right (by positivity)
  exact div_le_self (by positivity) h

end Coelestis.CriticalPhenomena
