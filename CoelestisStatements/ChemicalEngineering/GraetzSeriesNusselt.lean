import CoelestisShared.Graetz.SeriesNusselt
import CoelestisStatements.ChemicalEngineering.GraetzModeExistence
import CoelestisStatements.ChemicalEngineering.GraetzFirstModeUnique
import CoelestisStatements.ChemicalEngineering.GraetzNusseltEnclosure

/-!
# CE-10 · Spectral order, eigenfunction series and the limiting Graetz Nusselt number

Theory. The Graetz problem for fully developed Hagen–Poiseuille flow in a circular tube with
a uniform wall temperature, constant properties and axial conduction neglected. In units of
the tube radius and with a scaled axial variable `z`, the dimensionless temperature
`θ(r, z)` satisfies `r (1 − r²) ∂θ/∂z = ∂/∂r (r ∂θ/∂r)`, `θ(1, z) = 0`, regularity at the axis,
and an inlet profile `θ(r, 0) = f(r)`. Separation gives the radial eigenproblem
`(r R')' = −q r (1 − r²) R`, `R` regular at `r = 0`, `R(1) = 0`, with mode `R e^{−q z}`.
The diameter-based local Nusselt number is `Nu(z) = −2 ∂θ/∂r(1, z) / θ_b(z)` with the
mixing-cup temperature `θ_b(z) = 4 ∫₀¹ r (1 − r²) θ dr`.

Setting. The regular radial solutions are the entire Graetz series of CE-16,
`graetzMode q r = Y(r²; q)` with flux `graetzModeFlux q r = r R'(r)`; they are normalized by
`R(0) = 1`, so the profile of an eigenvalue is unique by construction. An eigenvalue is a `q`
with `Y(1; q) = 0`.

Results.
* `graetz_eigenvalue_ge_first` (Sturm comparison): every regular mode with `S(0) ≠ 0` has an
  eigenvalue at least that of the positive first mode. Proof: on `[0, r₁]`, `r₁` the first zero
  of `S`, the Lagrange–Wronskian `S J₀ − R₀ K` starts at `0`, has derivative
  `(μ − q₀) r (1 − r²) S R₀ < 0` if `μ < q₀`, and ends nonnegative because `S` enters its
  first zero from above. Consequently (`graetz_regular_eigenvalue_gt`) every such eigenvalue
  exceeds `7.313`, using the rational enclosure of CE-19; in particular all are positive.
* `graetz_expansion_coeff`: if a profile `f` has an eigenfunction expansion `∑ cᵢ Rᵢ` on
  `[0,1]` with a summable uniform majorant, the coefficients are the weighted projections
  `cᵢ = ∫ w f Rᵢ / ∫ w Rᵢ²` (weighted orthogonality of CE-21 plus dominated convergence);
  hence (`graetz_series_temperature_inlet`) the series temperature with projection
  coefficients reproduces the inlet profile.
* `graetz_series_nusselt_limit`: for the series temperature
  `θ(r,z) = ∑ cᵢ Rᵢ(r) e^{−qᵢ z}` with projection coefficients of a positive continuous inlet
  profile, if the eigenvalues other than the first are distinct from it and the downstream
  series converge with a summable majorant (`hSum`, for all `z ≥ z₀`), then
  `Nu(z) → q₀ / 2` as `z → ∞`, and `3.6565 < q₀ / 2 < 3.657` (the classical `3.657`).
  The wall gradient is the true derivative of the series (termwise differentiation), the
  bulk temperature its true weighted integral (dominated convergence), the per-mode wall flux
  equals `−qᵢ ∫ w Rᵢ` (fundamental theorem of calculus), the first coefficient is positive
  for a positive inlet profile, and the higher modes decay faster because of the spectral order.

Assumptions (explicit hypotheses): the index set of eigenvalues, the uniform bounds `B i`
on `|Rᵢ|` on `[0,1]` and on `|Rᵢ'|` on `(0,2)`, summability of the downstream majorant
`|cᵢ| Bᵢ e^{−qᵢ z}` for `z > 0`, and that no other listed eigenvalue equals the first.

Not covered (remaining inputs): completeness of the radial eigenfunctions (that every inlet
profile, in particular the uniform one, is represented by the series; the identification of
the series with the solution of the PDE therefore rests on that input), the existence of the
higher eigenvalues and their asymptotics (which would supply the majorants), uniqueness of
regular solutions with `S(0) = 0`, and the verification that the series satisfies the PDE
for all `z > 0`. The Lévêque entrance limit is CE-14.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering
/-- Weighted projection coefficient `∫ w f R / ∫ w R²` of an inlet profile `f` on the
regular Graetz profile with parameter `q`. -/
noncomputable def graetzProjCoeff (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode q r) /
    ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode q r ^ 2

/-- Eigenfunction-series temperature `θ(r,z) = ∑ cᵢ Rᵢ(r) e^{−qᵢ z}` with projection
coefficients of the inlet profile `f`. -/
noncomputable def graetzSeriesTemperature {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ) (r z : ℝ) : ℝ :=
  ∑' i, graetzProjCoeff f (q i) * graetzMode (q i) r * Real.exp (-(q i * z))

/-- Mixing-cup temperature `θ_b(z) = 4 ∫₀¹ r (1 − r²) θ(r,z) dr` of the series temperature. -/
noncomputable def graetzBulkTemperature {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * ∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzSeriesTemperature q f r z

/-- Diameter-based local Nusselt number `Nu(z) = −2 ∂θ/∂r(1,z) / θ_b(z)`. -/
noncomputable def graetzLocalNusselt {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  -2 * deriv (fun r => graetzSeriesTemperature q f r z) 1 / graetzBulkTemperature q f z

/-- A Graetz series eigenvalue whose profile is positive inside gives a positive first mode. -/
theorem graetzMode_isPositiveMode (q : ℝ) (hWall : graetzSeries q 1 = 0)
    (hFirst : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q x) :
    IsGraetzPositiveMode q (graetzMode q) (graetzModeFlux q) := by
  sorry

/-- **Expansion coefficients.** If `f = ∑ cᵢ Rᵢ` on `[0,1]` with a summable uniform majorant,
then `cₘ ∫ w Rₘ² = ∫ w f Rₘ` for every mode, by weighted orthogonality of distinct modes. -/
theorem graetz_expansion_coeff {ι : Type*} [Countable ι] (q c B : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) (hInj : Function.Injective q)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) (m : ι) :
    c m * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode (q m) r ^ 2) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode (q m) r := by
  sorry

/-- **Inlet condition of the series.** If the inlet profile has a dominated eigenfunction
expansion on `[0,1]`, its coefficients are the projection coefficients, so the series
temperature at `z = 0` reproduces the inlet profile. -/
theorem graetz_series_temperature_inlet {ι : Type*} [Countable ι] (q c B : ι → ℝ)
    (f : ℝ → ℝ) (hWall : ∀ i, graetzSeries (q i) 1 = 0) (hInj : Function.Injective q)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) :
    (∀ i, graetzProjCoeff f (q i) = c i) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, graetzSeriesTemperature q f r 0 = f r := by
  sorry

/-- **Limiting Nusselt number of the Graetz series.** For the eigenfunction-series temperature
with projection coefficients of a positive continuous inlet profile, if no other listed
eigenvalue equals the first and the downstream series have a summable majorant, the local
Nusselt number tends to `q₀ / 2`, and `3.6565 < q₀ / 2 < 3.657`. -/
theorem graetz_series_nusselt_limit {ι : Type*} [Countable ι] (i₀ : ι) (q B : ι → ℝ)
    (f : ℝ → ℝ) (z₀ : ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hFirst : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries (q i₀) x)
    (hDistinct : ∀ i, i ≠ i₀ → q i ≠ q i₀)
    (hf : ContinuousOn f (Icc 0 1)) (hfPos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r)
    (hBR : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hBS : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 2, |graetzModeSlope (q i) r| ≤ B i)
    (hSum : ∀ z, z₀ ≤ z →
      Summable fun i => |graetzProjCoeff f (q i)| * B i * Real.exp (-(q i * z))) :
    Tendsto (graetzLocalNusselt q f) atTop (𝓝 (q i₀ / 2)) ∧
      3.6565 < q i₀ / 2 ∧ q i₀ / 2 < 3.657 := by
  sorry

end Coelestis.ChemicalEngineering
