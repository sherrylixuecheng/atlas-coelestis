import CoelestisStatements.ChemicalEngineering.GraetzHilbertSchmidt

/-!
# CE-10 · Limiting Nusselt number of the full-spectrum Graetz series, without majorant inputs

Theory. The Graetz problem (fully developed Hagen–Poiseuille flow in a circular tube, uniform
wall temperature, axial conduction neglected). Consider the eigenfunction series
`θ(r,z) = ∑ c_q R_q(r) e^{−q z}` over **all** Graetz eigenvalues `q` (the zeros of the wall value
`Y(1; q)` of the CE-16 series), with weighted projection coefficients `c_q` of a positive
continuous inlet profile `f`.

Result (`graetz_full_spectrum_nusselt_limit`). The local Nusselt number of this series, defined
from its true wall derivative and mixing-cup integral, tends to `q₀/2`, where `q₀` is the
eigenvalue of the positive first mode, and `3.6565 < q₀/2 < 3.657`. No summability or
majorant hypothesis is assumed: they are discharged here.

Proof.
* The eigenvalue set is countable, since eigenvalues below any bound are finite (CE-10.14).
* Mode bounds on `[0,1]`: `R_q(r)² ≤ 4 q² ‖R_q‖²` (CE-10.16). At the axis `R_q(0) = 1`, so
  `‖R_q‖² ≥ 1/(4q²)`.
* Slope bound on `(0,2)` from the factorial coefficient bound of CE-16:
  `|R_q'(r)| ≤ 4 e^{8(1+q)}`.
* Coefficient bounds by Bessel's inequality (CE-10.9, CE-10.17): `|c_q| ‖R_q‖ ≤ ‖f‖` and
  `|c_q| ≤ 2 q ‖f‖`.
* Hence `|c_q| B_q e^{−q z} ≤ C e^{−q}` for `z ≥ 10`, which is summable by CE-10.15.
* CE-10.6 (in its `z ≥ z₀` form) then gives the limit.

Not covered: that this series is the solution of the Graetz PDE with inlet profile `f`
(completeness of the eigenfunctions in weighted `L²`, and the inlet limit `z → 0⁺`). The
majorant used here is crude and valid only for `z ≥ 10`, so the PDE statement of CE-10.8
(which needs every `z > 0`) is not discharged for the full spectrum.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Bound of the slope series from the factorial coefficient bound: `|Y'(x; q)| ≤ e^{8(1+|q|)}`
for `|x| ≤ 4`. -/
theorem graetzSeriesSlope_abs_le (q x : ℝ) (hx : |x| ≤ 4) :
    |graetzSeriesSlope q x| ≤ Real.exp (2 * (1 + |q|) * 4) := by
  sorry

/-- Slope bound of a regular profile on `(0,2)`. -/
theorem graetzModeSlope_abs_le (q r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 2) :
    |graetzModeSlope q r| ≤ 4 * Real.exp (2 * (1 + |q|) * 4) := by
  sorry

/-- Lower bound of the weighted norm of a normalized mode: `1 ≤ 4 q² ‖R_q‖²`. -/
theorem graetz_mode_norm_lower (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    1 ≤ 4 * q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 := by
  sorry

/-- Uniform bound of a normalized mode on `[0,1]`: `|R_q(r)| ≤ 2|q| ‖R_q‖ + 1`. -/
theorem graetz_mode_abs_le (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    |graetzMode q r| ≤ 2 * |q| *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1 := by
  sorry

/-- Bessel bounds for a projection coefficient: `|c_q| ‖R_q‖ ≤ ‖f‖` and `|c_q| ≤ 2|q| ‖f‖`. -/
theorem graetz_proj_coeff_bounds (f : ℝ → ℝ) (hf : Continuous f) (q : ℝ)
    (hWall : graetzSeries q 1 = 0) :
    |graetzProjCoeff f q| *
        Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) ≤
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) ∧
    |graetzProjCoeff f q| ≤
      2 * |q| * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) := by
  sorry

/-- **Limiting Nusselt number of the full-spectrum Graetz series.** For a positive continuous
inlet profile, the series over all Graetz eigenvalues with projection coefficients has local
Nusselt number tending to `q₀/2`, with `3.6565 < q₀/2 < 3.657`, where `q₀` is the eigenvalue
of the positive first mode. -/
theorem graetz_full_spectrum_nusselt_limit (f : ℝ → ℝ) (hf : Continuous f)
    (hfPos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    ∃ q₀ : ℝ, graetzSeries q₀ 1 = 0 ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q₀ x) ∧
      Tendsto (graetzLocalNusselt (fun q : {q : ℝ // graetzSeries q 1 = 0} => q.1) f) atTop
        (𝓝 (q₀ / 2)) ∧ 3.6565 < q₀ / 2 ∧ q₀ / 2 < 3.657 := by
  sorry

end Coelestis.ChemicalEngineering
