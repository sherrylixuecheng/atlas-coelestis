import CoelestisStatements.CondensedMatter.HaldaneInteriorChern

/-!
# CD-12 · Integrality of the two-band Chern integral for a two-chart split

Version: a two-band Bloch Hamiltonian `d(k)·σ` through its normalized texture
`n = (X, Y, Z)`, a `C²` unit vector field on `ℝ²` that is `2π`-periodic in both
reduced momenta. The occupied-band Berry curvature is the projector curvature
`n·(∂₁n × ∂₂n)/2` of `HaldaneOccupiedCurvature`. The texture admits a horizontal
two-chart split: for some height `s ∈ [0, 2π]`, the north pole is avoided on
the band `k₂ ∈ [0, s]` and the south pole on the band `k₂ ∈ [s, 2π]`.

Theorem. Under these hypotheses the Brillouin-zone integral of the curvature is
`2π` times an integer. The Chern number `(1/2π)∫Ω` is an integer, the winding
number of the planar part `(X, Y)` along the line `k₂ = s` minus that along
`k₂ = 0`. With CD-12.4 the Kubo Hall conductance of such a texture is
`e²/h` times an integer, once the two curvature conventions are identified.

Proof. The band reduction of CD-14 (`haldane_texture_band_flux`), with the
south chart taken as the north chart of the rotated texture `(X, -Y, -Z)`. The
north–south potential difference on a line where both charts are regular is the
planar angular form. Its line integral is `2π` times an integer because, for a
`C¹` closed curve `γ` avoiding `0`, `γ · exp(-∫γ'/γ)` is constant.

Not covered: textures without such a split, rank-`r` projector families, and
the identification of `PointwiseEigenbasisData.berryCurvature` with the
projector curvature of a two-band family.
Catalogue: CD-12. Proof author: Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.CondensedMatter

local notation "P₂" => ℝ × ℝ

/-- The logarithmic derivative of a `C¹` closed curve that avoids `0`
integrates to `2πi` times an integer. -/
theorem closed_curve_log_deriv_integer (γ γ' : ℝ → ℂ) (T : ℝ)
    (hd : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ') (hne : ∀ t, γ t ≠ 0)
    (hper : γ T = γ 0) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..T, γ' t / γ t) = n * (2 * Real.pi * Complex.I) := by
  sorry

/-- The planar angular form of a `C¹` closed planar curve that avoids the
origin integrates to `2π` times an integer. -/
theorem closed_curve_angle_form_integer (x y x' y' : ℝ → ℝ) (T : ℝ)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hcx : Continuous x') (hcy : Continuous y') (hne : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0)
    (hpx : x T = x 0) (hpy : y T = y 0) :
    ∃ n : ℤ, (∫ t in (0 : ℝ)..T, (x t * y' t - y t * x' t) / (x t ^ 2 + y t ^ 2)) =
      2 * Real.pi * n := by
  sorry

/-- North minus south chart potential, wherever both charts are regular, is the
planar angular form of the texture. -/
theorem chart_potential_difference (v : P₂) (X Y Z : P₂ → ℝ) (k : P₂)
    (hu : X k ^ 2 + Y k ^ 2 + Z k ^ 2 = 1) (hN : 1 + Z k ≠ 0) (hS : 1 - Z k ≠ 0) :
    haldaneChartPotential v X Y Z k -
        haldaneChartPotential v X (fun p => -Y p) (fun p => -Z p) k =
      (X k * haldanePartial v Y k - Y k * haldanePartial v X k) / (X k ^ 2 + Y k ^ 2) := by
  sorry

/-- For a smooth periodic unit texture with a horizontal two-chart split, the
Brillouin-zone integral of the occupied-band curvature is `2π` times an
integer. -/
theorem texture_berry_flux_integer_of_chart_split (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k ^ 2 + Y k ^ 2 + Z k ^ 2 = 1)
    (hpx : ∀ d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂), Function.Periodic X d)
    (hpy : ∀ d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂), Function.Periodic Y d)
    (hpz : ∀ d ∈ ({(2 * Real.pi, 0), (0, 2 * Real.pi)} : Set P₂), Function.Periodic Z d)
    (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 2 * Real.pi)
    (hS : ∀ k : P₂, k.2 ∈ Icc 0 s → 1 - Z k ≠ 0)
    (hN : ∀ k : P₂, k.2 ∈ Icc s (2 * Real.pi) → 1 + Z k ≠ 0) :
    ∃ C : ℤ, (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature X Y Z (x, y)) = 2 * Real.pi * C := by
  sorry

end Coelestis.CondensedMatter
