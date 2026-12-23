import Coelestis.ContinuumMechanics.RayleighInflectionIdentity

namespace Coelestis.ContinuumMechanics

open Set

-- A zero-curvature profile and a nonzero trial shape meet the weak identity.
-- The example witnesses the assumptions of the integral result, independently
-- of the Euler eigenvalue problem that normally supplies the identity.
example : ∃ x ∈ Ioo (0 : ℝ) 1, (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  let φ (x : ℝ) : ℂ := (x * (1 - x) : ℝ)
  have hφ : ContinuousOn φ (Icc 0 1) :=
    (Complex.continuous_ofReal.comp (continuous_id.mul (continuous_const.sub
      continuous_id))).continuousOn
  exact rayleigh_inflection_of_imaginary_identity (a := 0) (b := 1) (cr := 0) (ci := 1)
    zero_lt_one one_ne_zero (fun _ => 0) (fun _ => 0) φ continuousOn_const
    continuousOn_const hφ (by norm_num [φ])
    ⟨1 / 2, by constructor <;> norm_num, by norm_num [φ]⟩ (by simp)

/-- A non-trivial odd profile on the channel `[-1, 1]`: `U(y) = y³` with curvature
`U'' = 6y`, the even mode `φ(y) = 1 - y²` vanishing at the wall, and phase speed
`c = 0 + 1·i`. The weighted curvature integrand is odd, so the imaginary identity
holds, and the theorem locates an inflection point inside the channel (here `y = 0`). -/
example : ∃ x ∈ Ioo (-1 : ℝ) 1, 6 * x = 0 := by
  let f : ℝ → ℝ := fun x =>
    6 * x * (‖(((1 - x ^ 2 : ℝ)) : ℂ)‖ ^ 2 / ((x ^ 3 - 0) ^ 2 + 1 ^ 2))
  have hodd : ∀ x, f (-x) = -f x := by
    intro x
    simp only [f, neg_sq]
    have : ((-x) ^ 3 - 0) ^ 2 = (x ^ 3 - 0) ^ 2 := by ring
    rw [this]
    ring
  have himag : (∫ x in (-1 : ℝ)..1, f x) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
    linarith
  have hφ : ContinuousOn (fun x : ℝ => (((1 - x ^ 2 : ℝ)) : ℂ)) (Icc (-1) 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_pow 2))).continuousOn
  exact rayleigh_inflection_of_imaginary_identity (a := -1) (b := 1) (cr := 0) (ci := 1)
    (by norm_num) one_ne_zero (fun x => x ^ 3) (fun x => 6 * x)
    (fun x : ℝ => (((1 - x ^ 2 : ℝ)) : ℂ)) (continuous_pow 3).continuousOn
    (continuous_const.mul continuous_id).continuousOn hφ (by norm_num)
    ⟨0, by constructor <;> norm_num, by norm_num⟩ himag

end Coelestis.ContinuumMechanics
