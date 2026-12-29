import CoelestisStatements.CondensedMatter.HaldaneTransitionForm

/-!
# CD-14 · Chern number ±1 of the occupied Haldane band

Version: the two-band Haldane Bloch Hamiltonian `d(k)·σ` in the phase-angle
coordinates of `HaldaneExteriorGauge`, on the Brillouin torus `[0,2π]²`, with
nonzero nearest-neighbour hopping normalized to one, onsite mass `m` and
oriented imaginary next-nearest hopping `c`. The occupied band is the lower
band, with projector `(1 - n·σ)/2` for `n = d/|d|`, and its Berry curvature is
`i tr(P [∂₁P, ∂₂P]) = n·(∂₁n × ∂₂n)/2` (`HaldaneOccupiedCurvature`).

Theorem. If `m² < 27c²` (the opposite-mass region), the Brillouin-zone
integral of the occupied curvature is `2π·sgn c`, so the Chern number
`(1/2π)∫Ω` is `sgn c`. Together with the exterior result
(`haldane_exterior_zero_berry_flux`) the Chern number equals the signed
valley index `haldaneNorthValleyIndex m c` at every gapped parameter.

Proof. The planar coefficients vanish only at the two valleys, which have
`sin k₂ = ∓√3/2`. Hence the band `k₂ ∈ [0,π]` meets only one pole of `n`
and the band `k₂ ∈ [π,2π]` only the other. On each band one of the two
charts of CD-90 is regular. On a band, the curvature is the curl of the
chart potential, and periodicity in `k₁` with the fundamental theorem of
calculus reduces its integral to the potential on the two edge lines. The
north–south difference on the lines `k₂ = 0` and `k₂ = π` is the planar
angular form (CD-90). On `k₂ = π` the planar vector is `(cos k₁, sin k₁)`,
which winds once. On `k₂ = 0` it is `(2 + cos k₁, sin k₁)`, whose angle
`arctan(sin k₁/(2 + cos k₁))` is periodic, so it does not wind.

Not covered: the identification of the Chern number with a Kubo Hall
conductance (CD-12), and the zero-net-flux lattice construction.
Catalogue: CD-14. Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.CondensedMatter

local notation "P₂" => ℝ × ℝ

/-- The chart potential is `C¹` wherever its chart is regular. -/
theorem haldane_potential_contDiffAt (v : P₂) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (k : P₂) (hp : 1 + Z k ≠ 0) : ContDiffAt ℝ 1 (haldaneChartPotential v X Y Z) k := by
  sorry

/-- The chart potential of a periodic texture is periodic. -/
theorem haldane_potential_periodic (v d : P₂) (X Y Z : P₂ → ℝ)
    (hpx : Function.Periodic X d) (hpy : Function.Periodic Y d)
    (hpz : Function.Periodic Z d) :
    Function.Periodic (haldaneChartPotential v X Y Z) d := by
  sorry

/-- The rotation `(x, y, z) ↦ (x, -y, -z)` preserves the occupied curvature. -/
theorem haldane_rotated_curvature (X Y Z : P₂ → ℝ) (k : P₂) :
    haldaneTextureCurvature X (fun p => -Y p) (fun p => -Z p) k =
      haldaneTextureCurvature X Y Z k := by
  sorry

/-- Curl integral over a band that is periodic in the first coordinate. -/
theorem haldane_band_curl_integral (T a b : ℝ) (hT : 0 ≤ T) (hab : a ≤ b)
    (A B D₁ D₂ : ℝ → ℝ → ℝ)
    (hA : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc a b, HasDerivAt (A x) (D₂ x y) y)
    (hB : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc a b, HasDerivAt (fun t => B t y) (D₁ x y) x)
    (hpB : ∀ y, B T y = B 0 y)
    (h₁ : ContinuousOn (Function.uncurry D₁) (Icc 0 T ×ˢ Icc a b))
    (h₂ : ContinuousOn (Function.uncurry D₂) (Icc 0 T ×ˢ Icc a b)) :
    (∫ x in (0 : ℝ)..T, ∫ y in a..b, (D₁ x y - D₂ x y)) =
      -∫ x in (0 : ℝ)..T, (A x b - A x a) := by
  sorry

/-- Band flux of a smooth unit texture through a regular chart. -/
theorem haldane_texture_band_flux (a b : ℝ) (hab : a ≤ b) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1)
    (hp : ∀ k : P₂, k.2 ∈ Icc a b → 1 + Z k ≠ 0)
    (hpx : Function.Periodic X (2 * Real.pi, 0)) (hpy : Function.Periodic Y (2 * Real.pi, 0))
    (hpz : Function.Periodic Z (2 * Real.pi, 0)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in a..b, haldaneTextureCurvature X Y Z (x, y)) =
      -∫ x in (0 : ℝ)..(2 * Real.pi),
        (haldaneChartPotential (1, 0) X Y Z (x, b) - haldaneChartPotential (1, 0) X Y Z (x, a)) := by
  sorry

/-- In the opposite-mass region the occupied-band Berry curvature of the Haldane
model integrates to `2π·sgn c` over the Brillouin torus. -/
theorem haldane_interior_berry_flux (m c : ℝ) (hm : m ^ 2 < 27 * c ^ 2) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) =
      2 * Real.pi * (if 0 < c then 1 else -1) := by
  sorry

/-- At every gapped parameter the Chern number of the occupied Haldane band,
`(1/2π)∫Ω`, equals the signed valley index: `sgn c` in the opposite-mass
region and `0` in the exterior. -/
theorem haldane_chern_eq_valley_index (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    (1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneTextureCurvature
          (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) =
      haldaneNorthValleyIndex m c := by
  sorry

end Coelestis.CondensedMatter
