import Coelestis.RateTheory.InstantonRateLaplace
import Mathlib.Algebra.Order.Star.Real

/-!
# RT-13 · Laplace method, Gaussian determinant and Im F: checks

The harmonic well `f(x) = x²/2` (`f'' = 1`) satisfies every hypothesis of the Laplace theorem;
for it the ratio `∫ e^{−f/ħ} / √(2πħ)` is exactly `1` at every `ħ > 0`, which we check directly.
The `2 × 2` identity Hessian gives the Gaussian integral `2πħ`. The rotated barrier
contribution with `Sb = 0`, `κ = −2π`, `ħ = 1` is `−i/2`. Finally the one-dimensional Im F
theorem is instantiated for the harmonic well with barrier action `1` and curvature `−1`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory.Test

theorem harmonic_hasDerivAt (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
  simpa using (hasDerivAt_pow 2 x).div_const 2

theorem harmonic_sep : ∀ δ > 0, ∃ η > 0, ∀ x : ℝ, δ ≤ |x - 0| →
    (fun y : ℝ => y ^ 2 / 2) 0 + η ≤ (fun y : ℝ => y ^ 2 / 2) x := by
  intro δ hδ
  refine ⟨δ ^ 2 / 2, by positivity, fun x hx => ?_⟩
  simp only [sub_zero] at hx
  have hSq : δ ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ hδ.le hx 2
  simp only
  linarith

theorem harmonic_int : Integrable (fun x : ℝ => Real.exp (-((fun y : ℝ => y ^ 2 / 2) x -
    (fun y : ℝ => y ^ 2 / 2) 0))) := by
  have h := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  congr 1
  ring

/-- Witness: the harmonic well with amplitude `cos` satisfies the Laplace hypotheses. -/
theorem harmonic_laplace :
    Tendsto (fun ħ => (∫ x, Real.cos x * Real.exp (-((x ^ 2 / 2) - (0 : ℝ) ^ 2 / 2) / ħ)) /
      Real.sqrt (2 * π * ħ / 1)) (𝓝[>] 0) (𝓝 (Real.cos 0)) :=
  laplace_asymptotic (fun y => y ^ 2 / 2) (fun y => y) Real.cos 0 1 1 harmonic_hasDerivAt
    (hasDerivAt_id' (0 : ℝ)) one_pos harmonic_sep harmonic_int
    Real.continuous_cos (fun x => Real.abs_cos_le_one x)

/-- Known answer: for the harmonic well the Laplace ratio is exactly `1` for every `ħ > 0`. -/
theorem harmonic_ratio_exact (ħ : ℝ) (hħ : 0 < ħ) :
    (∫ x : ℝ, 1 * Real.exp (-((x ^ 2 / 2) - (0 : ℝ) ^ 2 / 2) / ħ)) /
      Real.sqrt (2 * π * ħ / 1) = 1 := by
  have hInt : (∫ x : ℝ, 1 * Real.exp (-((x ^ 2 / 2) - (0 : ℝ) ^ 2 / 2) / ħ)) =
      ∫ x : ℝ, Real.exp (-(1 / (2 * ħ)) * x ^ 2) := by
    congr 1; funext x; rw [one_mul]; congr 1; field_simp; ring
  rw [hInt, integral_gaussian]
  have hArg : π / (1 / (2 * ħ)) = 2 * π * ħ / 1 := by field_simp
  rw [hArg, div_self (Real.sqrt_pos.2 (by positivity)).ne']

/-- Known answer: the identity Hessian on `ℝ²` gives `2πħ`. -/
example (ħ : ℝ) (hħ : 0 < ħ) :
    ∫ x : Fin 2 → ℝ, Real.exp (-(x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)) / (2 * ħ)) =
      2 * π * ħ := by
  rw [gaussian_integral_posDef 1 PosDef.one ħ hħ, det_one, div_one, Fintype.card_fin,
    Real.sqrt_sq (by positivity)]

/-- Known answer: the rotated barrier contribution for `Sb = 0`, `κ = −2π`, `ħ = 1`. -/
example : rotatedBarrierContribution 0 (-(2 * π)) 1 = -Complex.I / 2 := by
  rw [rotatedBarrierContribution_eq 0 _ 1 one_pos]
  have hArg : 2 * π * 1 / -(-(2 * π)) = 1 := by field_simp
  rw [hArg, Real.sqrt_one]
  simp
  ring

/-- Witness: the one-dimensional Im F theorem for the harmonic well, barrier action `1` and
barrier curvature `−1`. -/
theorem harmonic_imF :
    Tendsto (fun ħ => imFreeEnergyRate (fun y => y ^ 2 / 2) 1 (-1) ħ /
      (Real.sqrt (1 / (-(-1))) * Real.exp (-(1 - (fun y : ℝ => y ^ 2 / 2) 0) / ħ)))
      (𝓝[>] 0) (𝓝 1) :=
  imFreeEnergyRate_asymptotic (fun y => y ^ 2 / 2) (fun y => y) 0 1 1 (-1) harmonic_hasDerivAt
    (hasDerivAt_id' (0 : ℝ)) one_pos harmonic_sep harmonic_int (by norm_num)
    (by norm_num)

end Coelestis.RateTheory.Test
