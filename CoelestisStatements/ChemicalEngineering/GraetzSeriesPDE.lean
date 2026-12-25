import CoelestisStatements.ChemicalEngineering.GraetzSeriesNusselt

/-!
# CE-10 · The Graetz eigenfunction series solves the Graetz equation downstream

Theory. For the Graetz problem (fully developed Hagen–Poiseuille flow in a circular tube,
uniform wall temperature, axial conduction neglected), in units of the tube radius the
temperature satisfies `r (1 − r²) ∂θ/∂z = ∂/∂r (r ∂θ/∂r)` with `θ(1, z) = 0`.

Setting. `θ(r,z) = ∑ cᵢ Rᵢ(r) e^{−qᵢ z}` is the projection-coefficient series
`graetzSeriesTemperature` of `GraetzSeriesNusselt`, built from regular Graetz profiles with
`Y(1; qᵢ) = 0`. The hypotheses are the same as for the limiting Nusselt number: uniform
bounds `Bᵢ` on `|Rᵢ|` on `[0,1]` and on `|Rᵢ'|` on `(0,1)`, and summability of
`|cᵢ| Bᵢ e^{−qᵢ z}` for every `z > 0`.

Results. For every `z > 0`: the wall condition `θ(1,z) = 0` (`graetz_series_wall`), and for
every `r ∈ (0,1)` the flux `r ∂θ/∂r` is differentiable in `r` with derivative
`r (1 − r²) ∂θ/∂z` (`graetz_series_solves_pde`), where both partial derivatives are the true
derivatives of the series. Proof: termwise differentiation (`hasDerivAt_tsum_of_isPreconnected`)
in `z` on `(z/2, ∞)` and in `r` on `(0,1)`. The extra factor `qᵢ` from each
derivative is absorbed with `x e^{−x} ≤ 1`, i.e. `qᵢ e^{−2qᵢ s} ≤ s⁻¹ e^{−qᵢ s}`, which needs
`qᵢ ≥ 0`; that follows from the spectral bound `qᵢ > 7.313` (`graetz_series_eigenvalue_gt`).
No additional summability hypothesis is needed.

Not covered: the inlet limit `θ(·, z) → f` as `z → 0⁺` (this is where completeness of the
eigenfunctions enters), regularity on the axis `r = 0`, and existence and asymptotics of the
higher eigenvalues that would supply the majorants.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Wall condition of the series: `θ(1, z) = 0`. -/
theorem graetz_series_wall {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) (z : ℝ) :
    graetzSeriesTemperature q f 1 z = 0 := by
  sorry

/-- **The Graetz series solves the Graetz equation for `z > 0`.** For `r ∈ (0,1)`,
`∂/∂r (r ∂θ/∂r) = r (1 − r²) ∂θ/∂z`, with both partial derivatives existing. -/
theorem graetz_series_solves_pde {ι : Type*} (q B : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hBR : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hBS : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, |graetzModeSlope (q i) r| ≤ B i)
    (hSum : ∀ z, 0 < z →
      Summable fun i => |graetzProjCoeff f (q i)| * B i * Real.exp (-(q i * z)))
    (z r : ℝ) (hz : 0 < z) (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun z' => graetzSeriesTemperature q f r z') z ∧
      HasDerivAt (fun r' => r' * deriv (fun s => graetzSeriesTemperature q f s z) r')
        (graetzRadialWeight r * deriv (fun z' => graetzSeriesTemperature q f r z') z) r := by
  sorry

end Coelestis.ChemicalEngineering
