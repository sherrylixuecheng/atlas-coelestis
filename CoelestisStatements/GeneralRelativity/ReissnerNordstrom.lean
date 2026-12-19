import GRLab.SSRicci
import Lightlike.GR.Schwarzschild

/-!
# GR-21 · The Reissner–Nordström metric solves the Einstein–Maxwell equations

The static, spherically symmetric field outside a point mass `M` with charge `Q` is the
Reissner–Nordström solution: in Schwarzschild coordinates `(t, r, θ, φ)`

  `ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`,  `f(r) = 1 − 2M/r + Q²/r²`,

together with the radial Coulomb field, the electromagnetic field tensor `F = dA` of the potential
`A = −(Q/r) dt`, whose only nonzero components are `F_{rt} = −F_{tr} = Q/r²`.

**Units and conventions.** Geometrized units `G = c = 1`, signature `(−, +, +, +)`, Gaussian
(unrationalized) electromagnetic units, so that the Coulomb potential of the charge is `Q/r` and the
Maxwell stress–energy tensor is

  `T_{μν} = (1/4π) (F_{μα} F_ν{}^α − ¼ g_{μν} F_{αβ} F^{αβ})`  (`emStressEnergy`).

The Einstein equations are `G_{μν} = 8π T_{μν}`. With this normalization the lapse is
`1 − 2M/r + Q²/r²` (a rationalized-units charge `q` would give `Q² = q²/4π`).

**Setting.** One coordinate chart: the open region `r > 0`, `f(r) ≠ 0`, `0 < θ < π` of `ℝ⁴`
(`rnRegion`), which contains the exterior `r > r₊`, the region between the horizons (if any), and
the interior `0 < r < r₋`. The metric is GRLab's `ssMetric f` (the general static spherical chart)
with `f = rnLapse M Q`. Curvature is computed from the generic coordinate formulas of
`GRLab.Curvature` — `Γ^a_{bc} = ½ g^{ad}(∂_b g_{dc} + ∂_c g_{db} − ∂_d g_{bc})`,
`R^a_{bcd} = ∂_c Γ^a_{db} − ∂_d Γ^a_{cb} + Γ^a_{ce} Γ^e_{db} − Γ^a_{de} Γ^e_{cb}`,
`R_{bd} = R^a_{bad}`, `R = g^{bd} R_{bd}`, `G_{bd} = R_{bd} − ½ R g_{bd}` — with GRLab's coordinate
partial derivative `pderiv` (the derivative along a coordinate line). No component table is
trusted: the Christoffel symbols and Ricci tensor are GRLab's theorems `christoffel_ss` and
`ricci_ss`, proved from these definitions for an arbitrary lapse.

The electromagnetic side is also defined generically for any chart metric `g` and any potential
`A` or field `F`: `F_{μν} = ∂_μ A_ν − ∂_ν A_μ` (`emFieldStrength`), `F^{μν} = g^{μα} g^{νβ} F_{αβ}`
(`raiseBoth`), the covariant divergence
`∇_μ F^{μν} = ∂_μ F^{μν} + Γ^μ_{μκ} F^{κν} + Γ^ν_{μκ} F^{μκ}` (`maxwellDivergence`) and the cyclic
sum `∂_κ F_{μν} + ∂_μ F_{νκ} + ∂_ν F_{κμ}` (`cyclicDerivative`, the components of `dF`).

**Results.**
* `rn_fieldStrength` (GR-21.1): for `r ≠ 0`, `F = dA` of `A = −(Q/r) dt` is the radial Coulomb
  field, `F_{rt} = Q/r²`, `F_{tr} = −Q/r²`, all other components zero.
* `rn_bianchi` (GR-21.2): `dF = 0` (homogeneous Maxwell equations) wherever `r ≠ 0`.
* `rn_maxwell` (GR-21.3): source-free Maxwell equations `∇_μ F^{μν} = 0` on `rnRegion`.
* `rn_einstein` (GR-21.4): Einstein's equations `G_{μν} = 8π T_{μν}` with the Maxwell
  stress–energy tensor, all sixteen components, on `rnRegion`.
* `rnMetric_nondegenerate` (GR-21.5): on `rnRegion` the metric is symmetric with determinant
  `−r⁴ sin²θ ≠ 0`.
* `rnMetric_zero_charge` (GR-21.6): for `Q = 0` the metric is exactly Lightlike's Schwarzschild
  metric `Lightlike.schMetric M` used by GR-07.

**Proof sketch.** GRLab's `ricci_ss` gives `R_tt = f(f″/2 + f′/r)`, `R_rr = −(f″/2 + f′/r)/f`,
`R_θθ = 1 − f − r f′`, `R_φφ = sin²θ R_θθ`; with the inverse metric one gets `R` and `G`. For the
Reissner–Nordström lapse these are explicit rational functions of `r`, and so is the Maxwell
tensor; each component is a field identity. Maxwell: `F^{tr} = Q/r²` on the region, and
`∂_r F^{rt} + (2/r) F^{rt} = 0`.

**Not covered.** Uniqueness (the charged Birkhoff theorem), horizons and their global structure,
the maximal extension, the signature of the metric, smoothness across `r = r_±` or the axis, and a
manifold-level (chart-independent) statement. The charge is purely electric (no magnetic monopole).

Catalogue id: GR-21.
-/

open GRLab Matrix Real

noncomputable section

namespace Coelestis.GeneralRelativity

/-- The Reissner–Nordström lapse `f(r) = 1 − 2M/r + Q²/r²`. -/
def rnLapse (M Q r : ℝ) : ℝ := 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- The Reissner–Nordström metric `diag(−f, f⁻¹, r², r² sin²θ)` in coordinates
`(t, r, θ, φ) = (y 0, y 1, y 2, y 3)`. -/
def rnMetric (M Q : ℝ) : MetricFn 4 := ssMetric (rnLapse M Q)

/-- The chart region `r > 0`, `f(r) ≠ 0`, `0 < θ < π`. -/
def rnRegion (M Q : ℝ) : Set (Fin 4 → ℝ) :=
  {y | 0 < y 1 ∧ rnLapse M Q (y 1) ≠ 0 ∧ 0 < y 2 ∧ y 2 < π}

/-- The Coulomb potential one-form `A = −(Q/r) dt`, components `A_μ`. -/
def rnPotential (Q : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ := ![-(Q / y 1), 0, 0, 0]

/-- The field tensor of a potential: `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`. -/
def emFieldStrength {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  pderiv μ (fun z => A z ν) y - pderiv ν (fun z => A z μ) y

/-- Both indices raised: `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
def raiseBoth {n : ℕ} (g : MetricFn n) (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (μ ν : Fin n) : ℝ :=
  ∑ α, ∑ β, (g y)⁻¹ μ α * (g y)⁻¹ ν β * F y α β

/-- Covariant divergence `∇_μ F^{μν} = ∂_μ F^{μν} + Γ^μ_{μκ} F^{κν} + Γ^ν_{μκ} F^{μκ}`. -/
def maxwellDivergence {n : ℕ} (g : MetricFn n) (F : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (ν : Fin n) : ℝ :=
  ∑ μ, pderiv μ (fun z => raiseBoth g F z μ ν) y +
    ∑ μ, ∑ κ, christoffel g y μ μ κ * raiseBoth g F y κ ν +
    ∑ μ, ∑ κ, christoffel g y ν μ κ * raiseBoth g F y μ κ

/-- Components of `dF`: `∂_κ F_{μν} + ∂_μ F_{νκ} + ∂_ν F_{κμ}`. -/
def cyclicDerivative {n : ℕ} (F : (Fin n → ℝ) → Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (κ μ ν : Fin n) : ℝ :=
  pderiv κ (fun z => F z μ ν) y + pderiv μ (fun z => F z ν κ) y + pderiv ν (fun z => F z κ μ) y

/-- Maxwell stress–energy tensor in Gaussian geometrized units,
`T_{μν} = (1/4π)(F_{μα} g^{αβ} F_{νβ} − ¼ g_{μν} F_{αβ} F^{αβ})`. -/
def emStressEnergy {n : ℕ} (g : MetricFn n) (F : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  (1 / (4 * π)) * (∑ α, ∑ β, F y μ α * (g y)⁻¹ α β * F y ν β -
    (1 / 4) * g y μ ν * ∑ α, ∑ β, F y α β * raiseBoth g F y α β)

/-- `f′(r) = 2M/r² − 2Q²/r³`. -/
def rnLapseD (M Q r : ℝ) : ℝ := 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3

/-- `F^{μν}` of the Coulomb field as a function of `r`: `F^{tr} = Q/r²`, `F^{rt} = −Q/r²`. -/
def rnUp (Q r : ℝ) (μ ν : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 1 then Q / r ^ 2 else if μ = 1 ∧ ν = 0 then -(Q / r ^ 2) else 0

/-- **Coulomb field.** `F = dA` for `A = −(Q/r) dt` has `F_{rt} = Q/r²`, `F_{tr} = −Q/r²`, and no
other nonzero component. -/
theorem rn_fieldStrength (Q : ℝ) {y : Fin 4 → ℝ} (hr : y 1 ≠ 0) (μ ν : Fin 4) :
    emFieldStrength (rnPotential Q) y μ ν =
      if μ = 1 ∧ ν = 0 then Q / y 1 ^ 2 else if μ = 0 ∧ ν = 1 then -(Q / y 1 ^ 2) else 0 := by
  sorry

/-- **Homogeneous Maxwell equations** `dF = 0` for the Coulomb field, wherever `r ≠ 0`. -/
theorem rn_bianchi (Q : ℝ) {y : Fin 4 → ℝ} (hr : y 1 ≠ 0) (κ μ ν : Fin 4) :
    cyclicDerivative (emFieldStrength (rnPotential Q)) y κ μ ν = 0 := by
  sorry

/-- **Source-free Maxwell equations** `∇_μ F^{μν} = 0` on the Reissner–Nordström background. -/
theorem rn_maxwell (M Q : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) (ν : Fin 4) :
    maxwellDivergence (rnMetric M Q) (emFieldStrength (rnPotential Q)) y ν = 0 := by
  sorry

/-- **Einstein–Maxwell equations** `G_{μν} = 8π T_{μν}` for the Reissner–Nordström metric and the
Coulomb field. -/
theorem rn_einstein (M Q : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) (μ ν : Fin 4) :
    einstein (rnMetric M Q) y μ ν =
      8 * π * emStressEnergy (rnMetric M Q) (emFieldStrength (rnPotential Q)) y μ ν := by
  sorry

/-- On the chart region the metric is symmetric and nondegenerate, `det g = −r⁴ sin²θ ≠ 0`. -/
theorem rnMetric_nondegenerate (M Q : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ rnRegion M Q) :
    IsSymmetricMetric (rnMetric M Q) ∧ (rnMetric M Q y).det = -(y 1 ^ 4 * sin (y 2) ^ 2) ∧
      (rnMetric M Q y).det ≠ 0 := by
  sorry

/-- **Zero charge.** For `Q = 0` the Reissner–Nordström metric is the Schwarzschild metric of
GR-07 (`Lightlike.schMetric`). -/
theorem rnMetric_zero_charge (M : ℝ) : rnMetric M 0 = Lightlike.schMetric M := by
  sorry

end Coelestis.GeneralRelativity
