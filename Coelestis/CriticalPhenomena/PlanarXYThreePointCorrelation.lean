import Mathlib.Algebra.QuadraticDiscriminant
import Coelestis.CriticalPhenomena.PlanarXYCorrelationGram
import Coelestis.CriticalPhenomena.PlanarXYFreeLimit

/-!
# CP-22 · Three-site constraints on free-box XY correlations

The two spins at x and y can be centered against the spin at z in the
three-site correlation Gram matrix. Positivity of the resulting quadratic
bounds the squared centered cross term by the product of its two diagonal
terms. A second choice of coefficients bounds the square of the sum of the
two correlations with z. The free-box limit preserves both inequalities.

The result concerns two-point correlations on three sites of the specified
planar rotor model. The inequalities give a local consistency constraint
and do not establish a temperature threshold or a decay law.
Catalogue id: CP-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Topology

namespace Coelestis.CriticalPhenomena

/-- Finite-volume constraints from the Gram matrix of the spins at three sites. -/
theorem planarXY_box_three_point_correlation (n : ℕ) (β : ℝ) (x y z : ℤ × ℤ) :
    let a := planarXYCorrelation n β x y
    let p := planarXYCorrelation n β x z
    let q := planarXYCorrelation n β y z
    (a - p * q) ^ 2 ≤ (1 - p ^ 2) * (1 - q ^ 2) ∧ (p + q) ^ 2 ≤ 2 * (1 + a) := by
  intro a p q
  let sites : Fin 3 → ℤ × ℤ := ![x, y, z]
  have hPSD := planarXY_correlation_gram n β sites
  have hQuad (t : ℝ) : 0 ≤ (1 - q ^ 2) * (t * t) + (2 * (a - p * q)) * t + (1 - p ^ 2) := by
    let v : Fin 3 → ℝ := ![1, t, -(p + t * q)]
    have h := hPSD.dotProduct_mulVec_nonneg v
    rw [star_trivial] at h
    have hs₀ : sites 0 = x := rfl
    have hs₁ : sites 1 = y := rfl
    have hs₂ : sites 2 = z := rfl
    have hv₀ : v 0 = 1 := rfl
    have hv₁ : v 1 = t := rfl
    have hv₂ : v 2 = -(p + t * q) := rfl
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
      hs₀, hs₁, hs₂, hv₀, hv₁, hv₂, planarXYCorrelation_self] at h
    rw [planarXYCorrelation_symm n β y x, planarXYCorrelation_symm n β z x,
      planarXYCorrelation_symm n β z y] at h
    change 0 ≤
      1 * (1 * 1 + a * t + p * (-(p + t * q))) +
      t * (a * 1 + 1 * t + q * (-(p + t * q))) +
      (-(p + t * q)) * (p * 1 + q * t + 1 * (-(p + t * q))) at h
    nlinarith only [h]
  have hd := discrim_le_zero hQuad
  unfold discrim at hd
  constructor
  · nlinarith only [hd]
  · nlinarith only [hQuad 1]

/-- The same three-site constraints hold for the canonical infinite-volume correlations. -/
theorem planarXY_free_three_point_correlation {β : ℝ} (hβ : 0 ≤ β) (x y z : ℤ × ℤ) :
    let a := FreeXY.freeCorrelation β x y
    let p := FreeXY.freeCorrelation β x z
    let q := FreeXY.freeCorrelation β y z
    (a - p * q) ^ 2 ≤ (1 - p ^ 2) * (1 - q ^ 2) ∧ (p + q) ^ 2 ≤ 2 * (1 + a) := by
  intro a p q
  have ha := FreeXY.freeCorrelation_tendsto hβ x y
  have hp := FreeXY.freeCorrelation_tendsto hβ x z
  have hq := FreeXY.freeCorrelation_tendsto hβ y z
  have hLeft := (ha.sub (hp.mul hq)).pow 2
  have hRight := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hp.pow 2)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (hq.pow 2))
  have hSum := (hp.add hq).pow 2
  have hPair := (((tendsto_const_nhds (x := (1 : ℝ))).add ha).const_mul (2 : ℝ))
  exact ⟨le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall fun n =>
      (planarXY_box_three_point_correlation n β x y z).1),
    le_of_tendsto_of_tendsto hSum hPair (Eventually.of_forall fun n =>
      (planarXY_box_three_point_correlation n β x y z).2)⟩

/-- Two correlations of at least r with a common site force a lower bound of 2r²−1. -/
theorem planarXY_free_correlation_lower_of_common_site {β r : ℝ}
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (x y z : ℤ × ℤ)
    (hp : r ≤ FreeXY.freeCorrelation β x z) (hq : r ≤ FreeXY.freeCorrelation β y z) :
    2 * r ^ 2 - 1 ≤ FreeXY.freeCorrelation β x y := by
  have hSum := (planarXY_free_three_point_correlation hβ x y z).2
  have hTwice : 2 * r ≤ FreeXY.freeCorrelation β x z + FreeXY.freeCorrelation β y z := by linarith
  have hSq := pow_le_pow_left₀ (show 0 ≤ 2 * r by positivity) hTwice 2
  nlinarith only [hSq, hSum]

end Coelestis.CriticalPhenomena
