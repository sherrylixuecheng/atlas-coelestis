import Coelestis.Elasticity.DislocationPileUpMoments

/-!
# EA-13 · Shear stress ahead of a finite dislocation pile-up

In the discrete Eshelby–Frank–Nabarro model, the pinned dislocation is
leftmost and every dislocation contributes reciprocal shear stress
at a probe on the same slip line to its left. Use the probe distance
from the pin to split the excess stress into inverse distance,
inverse-square correction, and a nonnegative remainder bounded by
the second position moment times the inverse cube of the distance.
Under mobile glide equilibrium, the first and second moment
identities give explicit bounds in the load, strength, and count.

The analysis assumes a fixed finite configuration and the common
slip-line interaction. It does not derive a continuum limit or
describe stress off the slip line. Source model: Eshelby, Frank and
Nabarro (1951), DOI 10.1080/14786445108561060.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Leftward resolved shear at the probe located a distance d to the left
of the pinned dislocation. The sum includes the pinned dislocation. -/
noncomputable def discretePileUpExteriorStress {n : ℕ} (x : Fin (n + 1) → ℝ)
    (A τ d : ℝ) : ℝ :=
  τ + A * ∑ i, (d + (x i - x 0))⁻¹

/-- Resolve the exterior field into its first two inverse-distance terms
and an explicit remainder. -/
theorem discretePileUp_exterior_stress_expand {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ d : ℝ)
    (hx : ∀ i, x 0 ≤ x i) (hd : 0 < d) :
    discretePileUpExteriorStress x A τ d =
      τ + A * (((n : ℝ) + 1) / d - (∑ i, (x i - x 0)) / d ^ 2) +
        A * ∑ i, (x i - x 0) ^ 2 / (d ^ 2 * (d + (x i - x 0))) := by
  have hTerm (i : Fin (n + 1)) :
      (d + (x i - x 0))⁻¹ =
        1 / d - (x i - x 0) / d ^ 2 + (x i - x 0) ^ 2 / (d ^ 2 * (d + (x i - x 0))) := by
    have hden : 0 < d + (x i - x 0) := add_pos_of_pos_of_nonneg hd (sub_nonneg.mpr (hx i))
    field_simp [hd.ne', hden.ne'] <;> ring
  have hDipole : (∑ i, (x i - x 0) / d ^ 2) = (∑ i, (x i - x 0)) / d ^ 2 := by
    rw [Finset.sum_div]
  unfold discretePileUpExteriorStress
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hDipole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- The two-term estimate under mobile glide equilibrium is a lower
bound, with an error bounded by the equilibrium second moment. -/
theorem discretePileUp_equilibrium_exterior_stress_bounds {n : ℕ}
    (x : Fin (n + 1) → ℝ) (A τ d : ℝ)
    (hx : StrictMono x) (hA : 0 < A) (hτ : 0 < τ) (hd : 0 < d)
    (hMobile : ∀ i, i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    let M := A * (n : ℝ) * ((n : ℝ) + 1) / (2 * τ)
    let approx := τ + A * (((n : ℝ) + 1) / d - M / d ^ 2)
    approx ≤ discretePileUpExteriorStress x A τ d ∧
      discretePileUpExteriorStress x A τ d ≤ approx + A * ((A * (n : ℝ) / τ) * M / d ^ 3) := by
  dsimp only
  let y (i : Fin (n + 1)) := x i - x 0
  have hx₀ (i : Fin (n + 1)) : x 0 ≤ x i := hx.monotone (Fin.zero_le i)
  have hy (i : Fin (n + 1)) : 0 ≤ y i := sub_nonneg.mpr (hx₀ i)
  have hNonneg : 0 ≤ ∑ i, y i ^ 2 / (d ^ 2 * (d + y i)) := by
    exact Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (add_nonneg hd.le (hy i)))
  have hUpper : (∑ i, y i ^ 2 / (d ^ 2 * (d + y i))) ≤ (∑ i, y i ^ 2) / d ^ 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    apply div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hd _)
    rw [show d ^ 3 = d ^ 2 * d by ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hy i)) (sq_nonneg _)
  have hMom := discretePileUp_position_moments x A τ hx hτ hMobile
  rw [discretePileUp_exterior_stress_expand x A τ d hx₀ hd, hMom.1]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hA.le hNonneg)
  · have hSecond : (∑ i, y i ^ 2) =
        (A * (n : ℝ) / τ) * (A * (n : ℝ) * ((n : ℝ) + 1) / (2 * τ)) := by
      simpa only [y, hMom.1] using hMom.2
    rw [hSecond] at hUpper
    exact add_le_add_right (mul_le_mul_of_nonneg_left hUpper hA.le) _

end Coelestis.Elasticity
