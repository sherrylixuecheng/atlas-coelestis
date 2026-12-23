import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Haldane model gap-closing locus (CD-49, related to CD-14)

Use the real and imaginary parts of two unit Bloch phases. The in-plane
coefficients of the honeycomb Hamiltonian are proportional to the real
and imaginary parts of 1 + u + v, with nonzero nearest-neighbor hopping.
The mass coefficient uses the oriented sine terms for u, v and v/u.
The two-band degeneracy condition is simultaneous vanishing of all three
Pauli coefficients. The degree of the gapped Bloch map is outside this result.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- The oriented sine sum is evaluated on two unit Bloch phases. -/
def haldaneMass (m c x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  m + 2 * c * (y₁ - y₂ + y₂ * x₁ - x₂ * y₁)

/-- The two-band Hamiltonian closes its gap exactly at m² = 27c²,
where c is the imaginary part of the oriented next-nearest hopping. -/
theorem haldane_gap_closes_iff (m c : ℝ) :
    (∃ x₁ y₁ x₂ y₂ : ℝ, x₁ ^ 2 + y₁ ^ 2 = 1 ∧ x₂ ^ 2 + y₂ ^ 2 = 1 ∧
      1 + x₁ + x₂ = 0 ∧ y₁ + y₂ = 0 ∧ haldaneMass m c x₁ y₁ x₂ y₂ = 0) ↔
    m ^ 2 = 27 * c ^ 2 := by
  constructor
  · rintro ⟨x₁, y₁, x₂, y₂, hu, hv, hre, him, hm⟩
    have hx₂ : x₂ = -1 - x₁ := by linarith
    have hy₂ : y₂ = -y₁ := by linarith
    rw [hx₂, hy₂] at hv hm
    have hx₁ : x₁ = -(1 / 2 : ℝ) := by nlinarith
    rw [hx₁] at hu hm
    have hmass : m = -(6 * c * y₁) := by unfold haldaneMass at hm; nlinarith
    rw [hmass]
    linear_combination 36 * c ^ 2 * hu
  · intro hm
    let r : ℝ := Real.sqrt 3 / 2
    have hr : r ^ 2 = 3 / 4 := by
      dsimp [r]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hprod : (m + 6 * c * r) * (m - 6 * c * r) = 0 := by
      linear_combination hm - 36 * c ^ 2 * hr
    rcases mul_eq_zero.mp hprod with h | h
    · refine ⟨-(1/2), r, -(1/2), -r, ?_, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · norm_num
      · ring
      · unfold haldaneMass
        linear_combination h
    · refine ⟨-(1/2), -r, -(1/2), r, ?_, ?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · norm_num
      · ring
      · unfold haldaneMass
        linear_combination h

end Coelestis.CondensedMatter
