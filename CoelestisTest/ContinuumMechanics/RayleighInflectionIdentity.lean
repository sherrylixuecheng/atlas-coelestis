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

end Coelestis.ContinuumMechanics
