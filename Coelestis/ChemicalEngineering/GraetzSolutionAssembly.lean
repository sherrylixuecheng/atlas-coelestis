import Coelestis.ChemicalEngineering.GraetzFlowSeries

/-!
# Graetz problem in a circular tube: assembly (CE-10)

Theory. Graetz (1882, 1885): for fully developed Hagen–Poiseuille flow in a circular tube with
constant properties, negligible axial conduction and a step to uniform wall temperature, the
dimensionless temperature `θ(r, z)` solves `r(1 − r²) ∂_z θ = ∂_r (r ∂_r θ)` with `θ = 0` on the
wall, and is the eigenfunction series `∑ c_q R_q(r) e^{−q z}` over the radial Graetz modes; the
Nusselt number tends to `q₀/2 ≈ 3.657`.

This module re-exposes, under one module, the results proved in
`GraetzSeriesNusselt` (eigenvalue bounds, projection coefficients, Nusselt limit under
summability), `GraetzSeriesPDE` (wall condition, PDE under majorants), `GraetzHilbertSchmidt`
(Bessel inequality, `∑ 1/q² ≤ 1`, counting and summability), `GraetzFullSpectrumNusselt`
(coefficient bounds, Nusselt limit for the full spectrum), `GraetzGreenOperator` (the compact
symmetric Green operator and its eigenvectors), `GraetzCompleteness` (injectivity, axis
uniqueness, completeness in weighted L²), `GraetzInletLimit` (orthonormal modes, the L² flow, the
inlet limit, unbounded eigenvalues) and `GraetzFlowSeries` (polynomial slope bound, the series
solves the Graetz problem), all in `Coelestis.ChemicalEngineering`. Each theorem below is a
wrapper with the hypotheses of the original intact.

Not covered: the Lévêque short-entrance limit `Nu ∝ Gz^{1/3}` of the Graetz solution (only the
separate linear-shear model, CE-14); uniqueness of the PDE solution; exact zero counting and
`q_k ∼ k²`; pointwise or uniform convergence at the inlet.

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

section
open Set Filter MeasureTheory
open scoped Topology Interval

/-- **Sturm comparison.** A regular radial mode that does not vanish on the axis has an
eigenvalue at least that of a positive first mode. -/
theorem gz_eigenvalue_ge_first (q₀ μ : ℝ) (R₀ J₀ S K : ℝ → ℝ)
    (hFirstMode : IsGraetzPositiveMode q₀ R₀ J₀)
    (hS : Continuous S) (hK : Continuous K) (hK₀ : K 0 = 0) (hS₁ : S 1 = 0)
    (hAxis : S 0 ≠ 0)
    (hEq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt S (K r / r) r ∧
      HasDerivAt K (-μ * (r * (1 - r ^ 2)) * S r) r) :
    q₀ ≤ μ :=
  graetz_eigenvalue_ge_first q₀ μ R₀ J₀ S K hFirstMode hS hK hK₀ hS₁ hAxis hEq

/-- Every regular Graetz eigenvalue whose mode does not vanish on the axis exceeds `7.313`;
in particular it is positive. -/
theorem gz_regular_eigenvalue_gt (μ : ℝ) (S K : ℝ → ℝ)
    (hS : Continuous S) (hK : Continuous K) (hK₀ : K 0 = 0) (hS₁ : S 1 = 0)
    (hAxis : S 0 ≠ 0)
    (hEq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt S (K r / r) r ∧
      HasDerivAt K (-μ * (r * (1 - r ^ 2)) * S r) r) :
    7313 / 1000 < μ :=
  graetz_regular_eigenvalue_gt μ S K hS hK hK₀ hS₁ hAxis hEq

/-- Every eigenvalue of the Graetz series (`Y(1; q) = 0`) exceeds `7.313`. -/
theorem gz_series_eigenvalue_gt (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    7313 / 1000 < q :=
  graetz_series_eigenvalue_gt q hWall

/-- **Expansion coefficients.** If `f = ∑ cᵢ Rᵢ` on `[0,1]` with a summable uniform majorant,
then `cₘ ∫ w Rₘ² = ∫ w f Rₘ` for every mode, by weighted orthogonality of distinct modes. -/
theorem gz_expansion_coeff {ι : Type*} [Countable ι] (q c B : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) (hInj : Function.Injective q)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) (m : ι) :
    c m * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * graetzMode (q m) r ^ 2) =
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzMode (q m) r :=
  graetz_expansion_coeff q c B f hWall hInj hB hcB hExp m

/-- **Inlet condition of the series.** If the inlet profile has a dominated eigenfunction
expansion on `[0,1]`, its coefficients are the projection coefficients, so the series
temperature at `z = 0` reproduces the inlet profile. -/
theorem gz_series_temperature_inlet {ι : Type*} [Countable ι] (q c B : ι → ℝ)
    (f : ℝ → ℝ) (hWall : ∀ i, graetzSeries (q i) 1 = 0) (hInj : Function.Injective q)
    (hB : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hcB : Summable fun i => |c i| * B i)
    (hExp : ∀ r ∈ Icc (0 : ℝ) 1, HasSum (fun i => c i * graetzMode (q i) r) (f r)) :
    (∀ i, graetzProjCoeff f (q i) = c i) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, graetzSeriesTemperature q f r 0 = f r :=
  graetz_series_temperature_inlet q c B f hWall hInj hB hcB hExp

/-- **Limiting Nusselt number of the Graetz series.** For the eigenfunction-series temperature
with projection coefficients of a positive continuous inlet profile, if no other listed
eigenvalue equals the first and the downstream series have a summable majorant, the local
Nusselt number tends to `q₀ / 2`, and `3.6565 < q₀ / 2 < 3.657`. -/
theorem gz_series_nusselt_limit {ι : Type*} [Countable ι] (i₀ : ι) (q B : ι → ℝ)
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
      3.6565 < q i₀ / 2 ∧ q i₀ / 2 < 3.657 :=
  graetz_series_nusselt_limit i₀ q B f z₀ hWall hFirst hDistinct hf hfPos hBR hBS hSum

end

section
open Set Filter
open scoped Topology

/-- Wall condition of the series: `θ(1, z) = 0`. -/
theorem gz_series_wall {ι : Type*} (q : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) (z : ℝ) :
    graetzSeriesTemperature q f 1 z = 0 :=
  graetz_series_wall q f hWall z

/-- **The Graetz series solves the Graetz equation for `z > 0`.** For `r ∈ (0,1)`,
`∂/∂r (r ∂θ/∂r) = r (1 − r²) ∂θ/∂z`, with both partial derivatives existing. -/
theorem gz_series_solves_pde {ι : Type*} (q B : ι → ℝ) (f : ℝ → ℝ)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0)
    (hBR : ∀ i, ∀ r ∈ Icc (0 : ℝ) 1, |graetzMode (q i) r| ≤ B i)
    (hBS : ∀ i, ∀ r ∈ Ioo (0 : ℝ) 1, |graetzModeSlope (q i) r| ≤ B i)
    (hSum : ∀ z, 0 < z →
      Summable fun i => |graetzProjCoeff f (q i)| * B i * Real.exp (-(q i * z)))
    (z r : ℝ) (hz : 0 < z) (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun z' => graetzSeriesTemperature q f r z') z ∧
      HasDerivAt (fun r' => r' * deriv (fun s => graetzSeriesTemperature q f s z) r')
        (graetzRadialWeight r * deriv (fun z' => graetzSeriesTemperature q f r z') z) r :=
  graetz_series_solves_pde q B f hWall hBR hBS hSum z r hz hr

end

section
open Set MeasureTheory

/-- **Weighted Bessel inequality** for a finite family of weighted-orthogonal continuous
functions on `[0,1]`. -/
theorem gz_weighted_bessel (g : ℝ → ℝ) (F : Finset ℝ) (e : ℝ → ℝ → ℝ)
    (hg : Continuous g) (he : ∀ k ∈ F, Continuous (e k))
    (hOrth : ∀ k ∈ F, ∀ j ∈ F, k ≠ j →
      (∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e j r) = 0)
    (hN : ∀ k ∈ F, 0 < ∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e k r) :
    ∑ k ∈ F, (∫ r in (0 : ℝ)..1, graetzRadialWeight r * g r * e k r) ^ 2 /
        (∫ r in (0 : ℝ)..1, graetzRadialWeight r * e k r * e k r) ≤
      ∫ r in (0 : ℝ)..1, graetzRadialWeight r * g r * g r :=
  graetz_weighted_bessel g F e hg he hOrth hN

/-- **Kernel identity.** A regular Graetz mode is reproduced by the logarithmic Green kernel:
`∫₀¹ w(s) k(r,s) R(s) ds = R(r) / q` for `0 < r ≤ 1`. -/
theorem gz_mode_kernel_identity (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzLogKernel r s * graetzMode q s) =
      graetzMode q r / q :=
  graetz_mode_kernel_identity q hWall hr

/-- **Hilbert–Schmidt bound.** For every finite set of distinct Graetz eigenvalues,
`∑ 1/q² ≤ 1`. -/
theorem gz_inv_sq_sum_le (F : Finset ℝ) (hF : ∀ q ∈ F, graetzSeries q 1 = 0) :
    ∑ q ∈ F, (q ^ 2)⁻¹ ≤ 1 :=
  graetz_inv_sq_sum_le F hF

/-- Distinct Graetz eigenvalues are square-summably sparse: `∑ 1/qᵢ²` converges. -/
theorem gz_eigenvalue_summable_inv_sq {ι : Type*} (q : ι → ℝ) (hInj : Function.Injective q)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) : Summable fun i => (q i ^ 2)⁻¹ :=
  graetz_eigenvalue_summable_inv_sq q hInj hWall

/-- At most `Q²` Graetz eigenvalues do not exceed `Q`. -/
theorem gz_eigenvalue_count_le (Q : ℝ) (F : Finset ℝ)
    (hF : ∀ q ∈ F, graetzSeries q 1 = 0 ∧ q ≤ Q) : (F.card : ℝ) ≤ Q ^ 2 :=
  graetz_eigenvalue_count_le Q F hF

/-- The Graetz eigenvalues not exceeding any bound form a finite set. -/
theorem gz_eigenvalues_le_finite (Q : ℝ) :
    {q : ℝ | graetzSeries q 1 = 0 ∧ q ≤ Q}.Finite :=
  graetz_eigenvalues_le_finite Q

/-- For `z > 0` the exponentials `e^{−qᵢ z}` of distinct eigenvalues are summable. -/
theorem gz_eigenvalue_exp_summable {ι : Type*} (q : ι → ℝ) (hInj : Function.Injective q)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) {z : ℝ} (hz : 0 < z) :
    Summable fun i => Real.exp (-(q i * z)) :=
  graetz_eigenvalue_exp_summable q hInj hWall hz

/-- Sup bound of a mode by its weighted norm: `R_q(r)² ≤ 4 q² ‖R_q‖²` on `(0,1]`. -/
theorem gz_mode_sq_le (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    graetzMode q r ^ 2 ≤
      4 * q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 :=
  graetz_mode_sq_le q hWall hr

end

section
open Set Filter
open scoped Topology

/-- Bessel bounds for a projection coefficient: `|c_q| ‖R_q‖ ≤ ‖f‖` and `|c_q| ≤ 2|q| ‖f‖`. -/
theorem gz_proj_coeff_bounds (f : ℝ → ℝ) (hf : Continuous f) (q : ℝ)
    (hWall : graetzSeries q 1 = 0) :
    |graetzProjCoeff f q| *
        Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) ≤
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) ∧
    |graetzProjCoeff f q| ≤
      2 * |q| * Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * f s * f s) :=
  graetz_proj_coeff_bounds f hf q hWall

/-- **Limiting Nusselt number of the full-spectrum Graetz series.** For a positive continuous
inlet profile, the series over all Graetz eigenvalues with projection coefficients has local
Nusselt number tending to `q₀/2`, with `3.6565 < q₀/2 < 3.657`, where `q₀` is the eigenvalue
of the positive first mode. -/
theorem gz_full_spectrum_nusselt_limit (f : ℝ → ℝ) (hf : Continuous f)
    (hfPos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r) :
    ∃ q₀ : ℝ, graetzSeries q₀ 1 = 0 ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q₀ x) ∧
      Tendsto (graetzLocalNusselt (fun q : {q : ℝ // graetzSeries q 1 = 0} => q.1) f) atTop
        (𝓝 (q₀ / 2)) ∧ 3.6565 < q₀ / 2 ∧ q₀ / 2 < 3.657 :=
  graetz_full_spectrum_nusselt_limit f hf hfPos

end

section
open MeasureTheory Set Filter Topology Metric BoundedContinuousFunction SturmLiouville

/-- **The symmetrized kernel is continuous on the closed unit square.** -/
theorem gz_symKernel_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => graetzSymKernel p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
  graetzSymKernel_continuousOn

/-- **The Graetz Green operator is compact** (Arzelà–Ascoli). -/
theorem gz_op_isCompactOperator : IsCompactOperator graetzOp :=
  graetzOp_isCompactOperator

theorem gz_op_isSymmetric : (graetzOp : HL →ₗ[ℝ] HL).IsSymmetric :=
  graetzOp_isSymmetric

/-- **Spectral theorem for the Graetz operator**: its eigenspaces span a dense subspace
of `L²(0,1)` (trivial orthogonal complement). -/
theorem gz_op_eigenspaces_dense :
    (⨆ μ, Module.End.eigenspace (graetzOp : Module.End ℝ HL) μ)ᗮ = ⊥ :=
  graetzOp_eigenspaces_dense

/-- **Every regular Graetz eigenvalue `q` gives the eigenvalue `1/q` of `graetzOp`.** -/
theorem gz_op_hasEigenvalue (q : ℝ) (hWall : graetzSeries q 1 = 0) :
    Module.End.HasEigenvalue (graetzOp : Module.End ℝ HL) (1 / q) :=
  graetzOp_hasEigenvalue q hWall

end

section
open MeasureTheory Set Filter Topology SturmLiouville
open scoped ContDiff Interval

/-- **The logarithmic kernel inverts `−(y Φ')'`.** -/
theorem gz_logKernel_inverts {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : Φ 1 = 0) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, graetzLogKernel x y * graetzTestSource Φ y) = Φ x :=
  graetz_logKernel_inverts hΦ h1 hx

/-- **The Graetz Green operator is injective.** -/
theorem gz_op_injective {f : HL} (hf : graetzOp f = 0) : f = 0 :=
  graetzOp_injective hf

/-- **Volterra form of the regular mode**: `R_q(x) = 1 + q ∫₀ˣ w(s) log(s/x) R_q(s) ds`
for `x > 0`. -/
theorem gz_mode_volterra (q : ℝ) {x : ℝ} (hx : 0 < x) :
    graetzMode q x = 1 + q * ∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * graetzMode q s :=
  graetz_mode_volterra q hx

/-- **Axis uniqueness: every eigenvector of `graetzOp` with nonzero eigenvalue `μ` is a multiple
of the symmetrized regular mode `√w · R_{1/μ}`, and the multiple vanishes unless `1/μ` is a
Graetz eigenvalue.** The proof rewrites the eigen-equation as a Volterra equation from the axis,
`U(x) = U(0) + (1/μ) ∫₀ˣ w(s) log(s/x) U(s) ds`, which `U(0) · R_{1/μ}` also solves
(`graetz_mode_volterra`); the difference obeys `|E(x)| ≤ M (x/|μ|)ⁿ / n!` for every `n`. -/
theorem gz_op_eigenvector_mode {f : HL} {μ : ℝ} (hμ : μ ≠ 0) (hf : graetzOp f = μ • f) :
    ∃ c : ℝ, f = c • graetzSymMode (1 / μ) ∧ c * graetzSeries (1 / μ) 1 = 0 :=
  graetzOp_eigenvector_mode hμ hf

/-- **Completeness of the Graetz modes.** The symmetrized regular modes `√w · R_q`, over all
Graetz eigenvalues `q` (`graetzSeries q 1 = 0`), have trivial orthogonal complement in
`L²(0,1)`. -/
theorem gz_modes_complete :
    (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1))ᗮ = ⊥ :=
  graetz_modes_complete

end

section
open MeasureTheory Set Filter Topology SturmLiouville Submodule

theorem gz_unitMode_orthonormal : Orthonormal ℝ graetzUnitMode :=
  graetzUnitMode_orthonormal

/-- The flow is the mode series. -/
theorem gz_flow_hasSum {z : ℝ} (hz : 0 ≤ z) (F : HL) :
    HasSum (fun i : GraetzIndex =>
      (Real.exp (-(i.1 * z)) * inner ℝ (graetzUnitMode i) F) • graetzUnitMode i)
      (graetzFlow z F) :=
  graetzFlow_hasSum hz F

/-- **Inlet limit**: `θ(z) → F` in `L²(0,1)` as `z → 0⁺`, for every inlet profile `F`. -/
theorem gz_inlet_limit (F : HL) :
    Tendsto (fun z => graetzFlow z F) (𝓝[>] 0) (𝓝 F) :=
  graetz_inlet_limit F

/-- **The Graetz eigenvalues are unbounded**: above every `Q` lies a Graetz eigenvalue. -/
theorem gz_eigenvalues_unbounded (Q : ℝ) : ∃ q : ℝ, graetzSeries q 1 = 0 ∧ Q < q :=
  graetz_eigenvalues_unbounded Q

end

section
open MeasureTheory Set Filter Topology SturmLiouville

/-- **Polynomial slope bound** of a normalized Graetz mode on `(0,1]`:
`|R_q'(r)| ≤ |q| (2|q| ‖R_q‖ + 1) r`. -/
theorem gz_modeSlope_abs_le_poly (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    |graetzModeSlope q r| ≤ |q| * (2 * |q| *
      Real.sqrt (∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2) + 1) * r :=
  graetzModeSlope_abs_le_poly q hWall hr

/-- **The full-spectrum Graetz series solves the Graetz equation for every `z > 0`.** For a
continuous inlet profile and `r ∈ (0,1)`, `∂_r (r ∂_r θ) = r (1 − r²) ∂_z θ`. -/
theorem gz_full_spectrum_solves_pde (f : ℝ → ℝ) (hf : Continuous f) (z r : ℝ)
    (hz : 0 < z) (hr : r ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ
        (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z ∧
      HasDerivAt
        (fun r' => r' * deriv (fun s => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f s z) r')
        (graetzRadialWeight r *
          deriv (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z) r :=
  graetz_full_spectrum_solves_pde f hf z r hz hr

/-- **The `L²` Graetz flow is the full-spectrum series.** For a continuous inlet profile `f` and
`z > 0`, the flow of `√w f` equals `√w · θ(·, z)` almost everywhere on `(0,1)`. -/
theorem gz_flow_eq_series (f : ℝ → ℝ) (hf : Continuous f) {z : ℝ} (hz : 0 < z) :
    (graetzFlow z (graetzInletVec f hf) : ℝ → ℝ) =ᵐ[vol01]
      fun r => Real.sqrt (graetzRadialWeight r) *
        graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z :=
  graetzFlow_eq_series f hf hz

/-- **Inlet limit for the full-spectrum series** in the weighted `L²` sense:
`∫₀¹ w (θ(·,z) − f)² → 0` as `z → 0⁺`. -/
theorem gz_series_inlet_limit (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun z => ∫ r in (0 : ℝ)..1, graetzRadialWeight r *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  graetz_series_inlet_limit f hf

/-- **The Graetz problem is solved by the full-spectrum eigenfunction series.** For a continuous
inlet profile `f`, `θ = graetzSeriesTemperature (all eigenvalues) f` satisfies the wall condition
`θ(1,z) = 0`; for `z > 0`, `0 < r < 1` it is differentiable in `z` and satisfies the Graetz equation
`∂_r (r ∂_r θ) = r (1 − r²) ∂_z θ`; and the inlet condition `θ(·, z) → f` holds in weighted `L²` as
`z → 0⁺`. -/
theorem gz_problem_solution (f : ℝ → ℝ) (hf : Continuous f) :
    (∀ z, graetzSeriesTemperature (fun q : GraetzIndex => q.1) f 1 z = 0) ∧
    (∀ z r, 0 < z → r ∈ Ioo (0 : ℝ) 1 →
      DifferentiableAt ℝ
          (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z ∧
      HasDerivAt
        (fun r' => r' * deriv (fun s => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f s z) r')
        (graetzRadialWeight r *
          deriv (fun z' => graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z') z) r) ∧
    Tendsto (fun z => ∫ r in (0 : ℝ)..1, graetzRadialWeight r *
        (graetzSeriesTemperature (fun q : GraetzIndex => q.1) f r z - f r) ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
  graetz_problem_solution f hf

end

end Coelestis.ChemicalEngineering
