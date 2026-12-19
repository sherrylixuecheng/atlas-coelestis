import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Positive mass in a spherical areal coordinate (GR-44)

For a time-symmetric three-dimensional metric written as
`dr² / f(r) + r² dΩ²`, with `f > 0` on the positive radii, the Hawking mass
and scalar curvature are given by the radial formulas below. We use these
coordinate formulas directly. Differentiating the Hawking mass gives
`m'(r) = r² R(r) / 4`, so nonnegative curvature makes it nondecreasing.
A continuous radial coefficient at the centre gives `m(0) = 0`; a finite
limit at infinity then bounds every Hawking mass from above. A zero limit
forces the Euclidean radial coefficient everywhere on the positive ray.

This formalizes the radial identities and comparison in the no-boundary
case of Lee–Sormani (arXiv:1104.2657, §2). The geometric curvature calculation
and the identification of the radial limit with the geometric ADM flux
are outside this model, as are nonspherical and non-time-symmetric data.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter Set
open scoped Topology

/-- Hawking mass of a round sphere of areal radius `r` in dimension three. -/
noncomputable def arealHawkingMass (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * (1 - f r) / 2

/-- Coordinate scalar curvature for a positive areal radius and radial coefficient `f`. -/
noncomputable def arealScalarCurvature (f f' : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (1 - f r - r * f' r) / r ^ 2

/-- The areal derivative of Hawking mass is radius squared times scalar curvature over four. -/
theorem arealHawkingMass_hasDerivAt {f f' : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hDeriv : HasDerivAt f (f' r) r) :
    HasDerivAt (arealHawkingMass f) (r ^ 2 * arealScalarCurvature f f' r / 4) r := by
  have h := ((hasDerivAt_id r).mul (hDeriv.const_sub 1)).div_const 2
  convert h using 1
  · rfl
  · simp only [arealScalarCurvature, id_eq]
    field_simp [ne_of_gt hr]
    ring

/-- For nonnegative radial scalar curvature the Hawking masses lie between zero and
their limit at infinity, which vanishes exactly when the positive-radius coefficient
is Euclidean. -/
theorem arealHawkingMass_bounds_and_rigidity {f f' : ℝ → ℝ} {M : ℝ}
    (hCentre : ContinuousWithinAt f (Ici 0) 0)
    (hDeriv : ∀ r > 0, HasDerivAt f (f' r) r)
    (hCurvature : ∀ r > 0, 0 ≤ arealScalarCurvature f f' r)
    (hLimit : Tendsto (arealHawkingMass f) atTop (𝓝 M)) :
    0 ≤ M ∧ (∀ r ≥ 0, 0 ≤ arealHawkingMass f r ∧ arealHawkingMass f r ≤ M) ∧
      (M = 0 ↔ ∀ r > 0, f r = 1) := by
  have hCont : ContinuousOn (arealHawkingMass f) (Ici 0) := by
    intro r hr
    have hf : ContinuousWithinAt f (Ici 0) r := by
      rcases eq_or_lt_of_le (mem_Ici.mp hr) with hr₀ | hr₀
      · exact hr₀ ▸ hCentre
      · exact (hDeriv r hr₀).continuousAt.continuousWithinAt
    exact (continuousWithinAt_id.mul (continuousWithinAt_const.sub hf)).div_const 2
  have hMon : MonotoneOn (arealHawkingMass f) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont ?_ ?_
    · rw [interior_Ici]
      exact fun r hr => (arealHawkingMass_hasDerivAt hr (hDeriv r hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro r hr
      rw [(arealHawkingMass_hasDerivAt hr (hDeriv r hr)).deriv]
      exact div_nonneg (mul_nonneg (sq_nonneg r) (hCurvature r hr)) (by norm_num)
  have hBounds (r : ℝ) (hr : 0 ≤ r) :
      0 ≤ arealHawkingMass f r ∧ arealHawkingMass f r ≤ M := by
    constructor
    · simpa [arealHawkingMass] using hMon (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hr hr
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds hLimit
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hMon hr (hr.trans hs) hs
  refine ⟨(hBounds 0 le_rfl).1.trans (hBounds 0 le_rfl).2, hBounds, ⟨?_, ?_⟩⟩
  · rintro rfl r hr
    have hZero : arealHawkingMass f r = 0 :=
      le_antisymm (hBounds r hr.le).2 (hBounds r hr.le).1
    have hProd : r * (1 - f r) = 0 := by
      unfold arealHawkingMass at hZero
      linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_left (ne_of_gt hr))).symm
  · intro hFlat
    have hZero : (arealHawkingMass f) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp [arealHawkingMass, hFlat r hr]
    exact tendsto_nhds_unique hLimit (tendsto_const_nhds.congr' hZero.symm)

end Coelestis.GeneralRelativity
