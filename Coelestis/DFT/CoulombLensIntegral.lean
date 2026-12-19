import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DF-32 · Radial Coulomb kernel from the equal-ball lens formula

The volume of the overlap of equal balls of radius r at separation d
is modeled by π(4r+d)(2r−d)²/12 when r≥d/2. Integrating this supplied
lens-volume formula against r⁻⁵ gives π/d. This is the radial
coefficient in the Coulomb ball-overlap representation; the
geometric derivation of the lens formula and the occupation integral
are separate steps.
-/
namespace Coelestis.DFT

open Real Set MeasureTheory

/-- The coefficient of the Coulomb kernel in the radial lens integral. -/
theorem coulomb_lens_radial_integral {d : ℝ} (hd : 0 < d) :
    (∫ r : ℝ in Ioi (d / 2), (π / 12) * (4 * r + d) * (2 * r - d) ^ 2 / r ^ 5)
      = π / d := by
  have ha : 0 < d / 2 := half_pos hd
  have h₂ := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha
  have h₃ := integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) ha
  have h₅ := integrableOn_Ioi_rpow_of_lt (a := -5) (by norm_num) ha
  calc
    _ = ∫ r : ℝ in Ioi (d / 2), (π / 12) *
        (16 * r ^ (-2 : ℝ) - 12 * d * r ^ (-3 : ℝ) + d ^ 3 * r ^ (-5 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr₀ : 0 < r := ha.trans hr
      change π / 12 * (4 * r + d) * (2 * r - d) ^ 2 / r ^ 5 =
        π / 12 * (16 * r ^ (-2 : ℝ) - 12 * d * r ^ (-3 : ℝ) + d ^ 3 * r ^ (-5 : ℝ))
      simp only [rpow_neg hr₀.le, rpow_ofNat]
      field_simp
      ring
    _ = _ := by
      let f : ℝ → ℝ := fun r ↦ 16 * r ^ (-2 : ℝ)
      let g : ℝ → ℝ := fun r ↦ 12 * d * r ^ (-3 : ℝ)
      let k : ℝ → ℝ := fun r ↦ d ^ 3 * r ^ (-5 : ℝ)
      have hfg : IntegrableOn (f - g) (Ioi (d / 2)) := (h₂.const_mul 16).sub (h₃.const_mul (12*d))
      have hSum : (∫ r in Ioi (d / 2), (f - g) r + k r) =
          (∫ r in Ioi (d / 2), (f - g) r) + (∫ r in Ioi (d / 2), k r) :=
        integral_add hfg (h₅.const_mul (d ^ 3))
      have hSub : (∫ r in Ioi (d / 2), (f - g) r) =
          (∫ r in Ioi (d / 2), f r) - (∫ r in Ioi (d / 2), g r) :=
        integral_sub (h₂.const_mul 16) (h₃.const_mul (12*d))
      change (∫ r in Ioi (d / 2), (π / 12) * ((f - g) r + k r)) = _
      rw [integral_const_mul, hSum, hSub]
      unfold f g k
      simp_rw [integral_const_mul]
      rw [integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha,
        integral_Ioi_rpow_of_lt (a := -3) (by norm_num) ha,
        integral_Ioi_rpow_of_lt (a := -5) (by norm_num) ha]
      norm_num [rpow_neg ha.le, rpow_ofNat]
      field_simp
      ring

end Coelestis.DFT
