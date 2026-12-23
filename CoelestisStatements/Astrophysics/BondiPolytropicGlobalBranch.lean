import Mathlib

/-!
# AC-32 · Global critical polytropic Bondi Mach branch (part of AC-16)

For a polytropic exponent γ strictly between 1 and 5/3, the critical
Bernoulli relation separates in x = r/r_s and the positive Mach number
m. Both separated functions are weighted sums of a positive and a
negative real power with a strict minimum at one. Every level above
the minimum has two roots. Select the supersonic root inside the sonic
radius and the subsonic root outside. The result concerns the reduced
Bernoulli relation and does not assert differentiability through x = 1.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Set Filter
open scoped Topology

noncomputable def bondiTwoPowers (a b x : ℝ) : ℝ :=
  b / (a + b) * x ^ a + a / (a + b) * x ^ (-b)

private theorem bondi_two_powers_derivative (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (bondiTwoPowers a b)
      (a * b / (a + b) * x ^ (-b - 1) * (x ^ (a + b) - 1)) x := by
  sorry

private theorem bondi_two_powers_shape (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (bondiTwoPowers a b) (Ioi 0) ∧
      StrictAntiOn (bondiTwoPowers a b) (Ioc 0 1) ∧
      StrictMonoOn (bondiTwoPowers a b) (Ici 1) ∧ bondiTwoPowers a b 1 = 1 := by
  sorry

private theorem bondi_two_powers_upper_point (a b H : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x : ℝ, 1 ≤ x ∧ H ≤ bondiTwoPowers a b x := by
  sorry

private theorem bondi_two_powers_lower_point (a b H : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ x ∈ Ioo (0 : ℝ) 1, H ≤ bondiTwoPowers a b x := by
  sorry

/-- Exponent in the separated critical Bernoulli relation. -/
noncomputable def bondiPolytropicExponent (γ : ℝ) : ℝ := 2 * (γ - 1) / (γ + 1)

/-- The normalized polytropic critical Bernoulli relation, selecting the
supersonic interior and subsonic exterior branches. -/
def IsBondiPolytropicMach (γ x m : ℝ) : Prop :=
  let b := bondiPolytropicExponent γ
  0 < m ∧ bondiTwoPowers (2 - b) b m = bondiTwoPowers (2 * b) (1 - 2 * b) x ∧
    (x < 1 → 1 < m) ∧ (1 < x → m < 1) ∧ (x = 1 → m = 1)

/-- The critical polytropic relation has a unique physical Mach root
at every positive radius for 1 < γ < 5/3. -/
theorem bondi_polytropic_mach_unique (γ x : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (hx : 0 < x) : ∃! m, IsBondiPolytropicMach γ x m := by
  sorry

/-- The selected Mach root satisfies the dimensionless critical Bernoulli
equation with the sound-speed ratio obtained from the critical mass flux. -/
theorem bondi_polytropic_mach_bernoulli (γ x m : ℝ)
    (hγ : 1 < γ) (hx : 0 < x) (hm : IsBondiPolytropicMach γ x m) :
    (m * x ^ 2) ^ (-bondiPolytropicExponent γ) * (m ^ 2 / 2 + 1 / (γ - 1)) =
      1 / (γ - 1) - 3 / 2 + 2 / x := by
  sorry

end Coelestis.Astrophysics
