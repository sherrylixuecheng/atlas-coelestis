import Mathlib

/-!
# AM-28 · Density mixing and the Gross–Pitaevskii kinetic term

The equal-density mixture of two positive profiles is the square
root of the arithmetic mean of their squared amplitudes. Its
directional derivative is the normalized weighted mean of the two
derivatives. Cauchy–Schwarz bounds the squared derivative by their
mean. The repulsive quartic potential then gives a strictly lower
local energy wherever their densities differ. Integrating this
argument on the normalized continuum energy domain, proving
existence and proving positivity are separate steps.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

noncomputable def gpDensityMix (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt ((u x ^ 2 + v x ^ 2) / 2)

theorem gp_density_mix_hasDerivAt (u v : ℝ → ℝ) (x du dv : ℝ)
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x)
    (hpos : 0 < u x ^ 2 + v x ^ 2) :
    HasDerivAt (gpDensityMix u v) ((u x * du + v x * dv) / (2 * gpDensityMix u v x)) x := by
  have h2 : 0 < (u x ^ 2 + v x ^ 2) / 2 := by positivity
  have hin := (((hu.pow 2).add (hv.pow 2)).div_const 2)
  apply ((Real.hasDerivAt_sqrt h2.ne').comp x hin).congr_deriv
  unfold gpDensityMix
  ring

theorem gp_density_mix_strict_local_energy (a b da db g V : ℝ)
    (hpos : 0 < a ^ 2 + b ^ 2) (hg : 0 < g) (hdiff : a ^ 2 ≠ b ^ 2) :
    let c := Real.sqrt ((a ^ 2 + b ^ 2) / 2)
    let dc := (a * da + b * db) / (2 * c)
    dc ^ 2 + V * c ^ 2 + g * c ^ 4 <
      ((da ^ 2 + V * a ^ 2 + g * a ^ 4) + (db ^ 2 + V * b ^ 2 + g * b ^ 4)) / 2 := by
  let c := Real.sqrt ((a ^ 2 + b ^ 2) / 2)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hs : c ^ 2 = (a ^ 2 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hsc : (a * da + b * db) ^ 2 ≤ (a ^ 2 + b ^ 2) * (da ^ 2 + db ^ 2) := by
    nlinarith [sq_nonneg (a * db - b * da)]
  have hkin : ((a * da + b * db) / (2 * c)) ^ 2 ≤ (da ^ 2 + db ^ 2) / 2 := by
    rw [div_pow]
    apply (div_le_iff₀ (by positivity : 0 < (2 * c) ^ 2)).2
    rw [mul_pow, hs]
    nlinarith
  have hquartic : g * c ^ 4 < g * (a ^ 4 + b ^ 4) / 2 := by
    have he : g * (a ^ 4 + b ^ 4) / 2 - g * c ^ 4 =
        g * (a ^ 2 - b ^ 2) ^ 2 / 4 := by
      rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hs]
      ring
    have hp : 0 < g * (a ^ 2 - b ^ 2) ^ 2 / 4 := by
      exact div_pos (mul_pos hg (sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff))) (by norm_num)
    linarith
  change ((a * da + b * db) / (2 * c)) ^ 2 + V * c ^ 2 + g * c ^ 4 < _
  rw [hs]
  linarith

theorem gp_density_mix_sq_nonneg (u v : ℝ → ℝ) (x : ℝ) : 0 ≤ gpDensityMix u v x ^ 2 := by
  unfold gpDensityMix
  positivity

end Coelestis.AMOPhysics
