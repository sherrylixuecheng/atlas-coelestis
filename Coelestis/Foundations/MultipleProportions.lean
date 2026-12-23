import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# FD-07 · Dalton's law of multiple proportions from integer formulas

**Theory.** When two elements `A` and `B` form several compounds, the masses of `B` that combine
with a fixed mass of `A` stand in a ratio of small whole numbers (Dalton, 1808). In the atomic
theory a compound `A_m B_n` contains `m` atoms of `A` and `n` atoms of `B` per formula unit, so
the mass of `B` combining with a mass `w` of `A` is `w · n M_B / (m M_A)`; for two compounds
`A_{m₁}B_{n₁}` and `A_{m₂}B_{n₂}` the ratio is `(n₁ m₂)/(n₂ m₁)`, a rational number whose
reduced numerator and denominator divide `n₁ m₂` and `n₂ m₁` and which does not depend on the
atomic masses or on the chosen mass of `A`.

**Setting and assumptions.** Stoichiometric (daltonide) compounds with positive integer
subscripts; every atom of an element has the same mass (`M_A > 0`, `M_B > 0`; one isotope mix);
samples consist of whole formula units. These are explicit hypotheses or definitions.

**Version.** The atomic-theory derivation of the law: sample mass ratios from formula units
(`sample_mass_ratio`), the ratio of combining masses (`multiple_proportions`), and its
rationality with divisibility bounds on the reduced form (`multiple_proportions_rat`).

**Proof sketch.** Cancel `w`, `M_A` and `M_B` in the quotient of combining masses; the reduced
fraction of `(n₁ m₂) /. (n₂ m₁)` has numerator dividing `n₁ m₂` and denominator dividing `n₂ m₁`.

**Not covered.** Non-stoichiometric (berthollide) compounds, isotopic variation of atomic
masses, mass defects of chemical binding, the historical inductive inference from data to atoms,
and the bound "small" beyond the divisibility statement.

Direction 21 (chemical foundations). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Foundations

/-- Mass of `B` that combines with mass `w` of `A` in the compound `A_m B_n`, with atomic masses
`M_A` and `M_B`: `w · n M_B / (m M_A)`. -/
noncomputable def combiningMass (w MA MB : ℝ) (m n : ℕ) : ℝ :=
  w * (n * MB) / (m * MA)

/-- **Masses in a sample of formula units.** A sample of `N > 0` formula units of `A_m B_n`
contains mass `N m M_A` of `A` and `N n M_B` of `B`; the mass of `B` per mass `w` of `A` is the
combining mass, independently of the sample size. -/
theorem sample_mass_ratio {MA MB w N : ℝ} {m n : ℕ} (hMA : 0 < MA) (hN : 0 < N) (hm : 0 < m) :
    w * (N * n * MB) / (N * m * MA) = combiningMass w MA MB m n := by
  unfold combiningMass
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp

/-- **Law of multiple proportions.** For compounds `A_{m₁}B_{n₁}` and `A_{m₂}B_{n₂}` with positive
subscripts and positive atomic masses, the masses of `B` combining with the same mass `w > 0`
of `A` are in the ratio `(n₁ m₂) : (n₂ m₁)`. -/
theorem multiple_proportions {w MA MB : ℝ} {m₁ n₁ m₂ n₂ : ℕ} (hw : 0 < w) (hMA : 0 < MA)
    (hMB : 0 < MB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂) :
    combiningMass w MA MB m₁ n₁ / combiningMass w MA MB m₂ n₂ =
      ((n₁ * m₂ : ℕ) : ℝ) / ((n₂ * m₁ : ℕ) : ℝ) := by
  unfold combiningMass
  have hm₁' : (0 : ℝ) < m₁ := by exact_mod_cast hm₁
  have hm₂' : (0 : ℝ) < m₂ := by exact_mod_cast hm₂
  have hn₂' : (0 : ℝ) < n₂ := by exact_mod_cast hn₂
  push_cast
  field_simp

/-- **Multiple proportions as a rational ratio.** The ratio of combining masses is a rational
number `q` whose reduced numerator divides `n₁ m₂` and whose reduced denominator divides
`n₂ m₁`. -/
theorem multiple_proportions_rat {w MA MB : ℝ} {m₁ n₁ m₂ n₂ : ℕ} (hw : 0 < w) (hMA : 0 < MA)
    (hMB : 0 < MB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂) :
    ∃ q : ℚ, combiningMass w MA MB m₁ n₁ / combiningMass w MA MB m₂ n₂ = (q : ℝ) ∧
      q.num ∣ ((n₁ * m₂ : ℕ) : ℤ) ∧ (q.den : ℤ) ∣ ((n₂ * m₁ : ℕ) : ℤ) := by
  refine ⟨Rat.divInt ((n₁ * m₂ : ℕ) : ℤ) ((n₂ * m₁ : ℕ) : ℤ), ?_, ?_, Rat.den_dvd _ _⟩
  · rw [multiple_proportions hw hMA hMB hm₁ hm₂ hn₂, ← Rat.intCast_div_eq_divInt]
    push_cast
    ring
  · have hden : ((n₂ * m₁ : ℕ) : ℤ) ≠ 0 := by
      have : 0 < n₂ * m₁ := Nat.mul_pos hn₂ hm₁
      exact_mod_cast this.ne'
    exact Rat.num_dvd _ hden

end Coelestis.Foundations
