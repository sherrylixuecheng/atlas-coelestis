import CoelestisStatements.CriticalPhenomena.BerlinKacShellLaplace
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# CP-19 · Berlin–Kac hard spherical constraint: Laplace estimate in finite volume

**Theory.** The Berlin–Kac spherical model integrates the Boltzmann weight
`exp ((1/2) ∑ i, λᵢ sᵢ²)` (couplings already diagonalised, inverse temperature absorbed)
over the *hard* constraint `∑ i, sᵢ² = N`, `N = card ι`, with the rotation-invariant surface
measure. Writing `s = √N ω` with `ω` on the unit sphere, this is
`Z_hard = ∫_{‖ω‖ = 1} exp ((N/2) ∑ i, λᵢ ωᵢ²) dσ(ω)`,
where `σ = volume.toSphere` is Mathlib's surface measure on the unit sphere of
`EuclideanSpace ℝ ι` (`σ(univ) = N · vol(unit ball)`). The physical surface measure on the
sphere of radius `√N` is `N^((N-1)/2) σ`, an `N`-dependent constant that is independent
of the couplings.

**Version proved.** Finite `N`, no thermodynamic limit, nondegenerate (uncondensed)
saddle. We identify `Z_hard` with the Gaussian saddle action
`Φ(z) = z N / 2 + ∑ i, log (2π / (z - λᵢ)) / 2` of CP-54 (`berlinKacGaussianAction`):

* `berlinKac_polar_shell`: generalized polar coordinates for an annulus
  `a ≤ ‖x‖ ≤ b` (`0 < a ≤ b`) in any finite-dimensional real normed space with a Haar
  measure: `∫_{annulus} h (x / ‖x‖) dμ = (∫ h dμ.toSphere) · ∫_a^b r^(n-1) dr`;
* `berlinKacShellPartition_eq_euclidean`: the soft-shell integral of CP-54 on `ι → ℝ`
  equals the same integral over the annulus `√(N(1-δ)) ≤ ‖x‖ ≤ √(N(1+δ))` in
  `EuclideanSpace ℝ ι`;
* `berlinKacShell_hard_bounds`: if `|λᵢ| ≤ Λ` and `0 < δ < 1`, then
  `e^{-ΛNδ/2} Z_hard ρ ≤ Z_δ ≤ e^{ΛNδ/2} Z_hard ρ`, where `Z_δ` is the CP-54 shell integral and
  `ρ = ∫_{√(N(1-δ))}^{√(N(1+δ))} r^(N-1) dr` (closed form in `berlinKacRadialFactor_eq`);
* `berlinKacHard_log_near_action`: under the CP-54 saddle hypotheses
  (`∑ (z - λᵢ)⁻¹ = N`, `m ≤ z - λᵢ`, `m > 0`, `4 exp(-δ² m N / 16) ≤ 1`) and `0 < δ < 1`,
  `|log Z_hard + log ρ - Φ(z)| ≤ (|z| + Λ) N δ / 2 + log 2`;
* `berlinKacHard_log_near_action_explicit`: for `N ≥ 2` the radial factor is removed,
  `|log Z_hard + (N/2) log N - Φ(z)| ≤ (|z| + Λ + 1) N δ / 2 + log 2 + log (N / (2δ))`.
  Dividing by `N`, the per-site hard-constraint free energy equals `(Φ(z) - (N/2) log N)/N`
  up to `(|z| + Λ + 1) δ / 2 + (log 2 + log (N/(2δ)))/N`, which is `o(1)` for, e.g.,
  `δ = N^(-1/3)` when `z`, `Λ` stay bounded and `m` stays bounded below.

**Proof sketch.** In polar coordinates `x = r ω`, the weight is `exp (r² Q(ω)/2)` with
`Q(ω) = ∑ λᵢ ωᵢ²`, `|Q(ω)| ≤ Λ`. On the shell `|r² - N| ≤ N δ`, so the weight lies within
`e^{±ΛNδ/2}` of `exp (N Q(ω)/2)`, which depends on the direction only; the polar
formula (Mathlib's `measurePreserving_homeomorphUnitSphereProd`) factorizes its integral as
`Z_hard · ρ`. Combine with the two-sided CP-54 estimate of `log Z_δ`. For the explicit
radial factor, `ρ = (b^N - a^N)/N` with `b² - a² = 2Nδ`, so
`2δ N^(N/2)/N ≤ ρ ≤ (N(1+δ))^(N/2)/N`.

**Assumptions.** `ι` finite and nonempty; diagonal couplings `λ` (the eigenvalues of the
real symmetric coupling matrix, cf. `berlinKacShell_matrix_eq`) bounded by `Λ`; a positive
gap `m` between the saddle multiplier and the spectrum, with `δ² m N` large.

**Not covered.** (The matrix form of `Z_hard`, by rotation invariance of `toSphere`, is the
appended `berlinKacHard_matrix_eq`.) The condensed regime where the gap `m` closes like `1/N` (the low-temperature phase for
`d > 2`), where this estimate degenerates; the thermodynamic limit on `ℤ^d` and the `d > 2`
transition criterion itself (see `BerlinKacInfrared`, `BerlinKacCondensedAction`).

Statement file: proofs are `sorry`; proved in `Coelestis.CriticalPhenomena.BerlinKacHardSphere`.

Catalogue: CP-19 (hard-constraint identification step).
-/

open MeasureTheory Metric Set Real

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Radial integral of the indicator of `[a, b]` against `r^k dr` on `(0, ∞)`. -/
theorem berlinKac_radial_integral (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r : Ioi (0 : ℝ), (Icc a b).indicator (fun _ => (1 : ℝ)) r.val
        ∂(Measure.volumeIoiPow k) = ∫ r in a..b, r ^ k :=
  sorry

/-- Generalized polar coordinates on an annulus `a ≤ ‖x‖ ≤ b` with `0 < a`: a function of the
direction `x / ‖x‖` integrates to its sphere integral times `∫_a^b r^(n-1) dr`. -/
theorem berlinKac_polar_shell (μ : Measure E) [μ.IsAddHaarMeasure] (h : E → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, h (‖x‖⁻¹ • x) ∂μ =
      (∫ ω : sphere (0 : E) 1, h ω ∂μ.toSphere) *
        ∫ r in a..b, r ^ (Module.finrank ℝ E - 1) :=
  sorry

end Polar

section Hard

variable {ι : Type*} [Fintype ι]

/-- Diagonal quadratic form `∑ i, λᵢ xᵢ²` on `EuclideanSpace ℝ ι`. -/
noncomputable def berlinKacQuad (lam : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, lam i * x i ^ 2

/-- Hard spherical-constraint partition integral, written on the unit sphere:
`∫_{‖ω‖=1} exp ((N/2) ∑ λᵢ ωᵢ²) dσ(ω)` with `σ = volume.toSphere`. With `s = √N ω` this is
the integral of `exp ((1/2) ∑ λᵢ sᵢ²)` over `∑ sᵢ² = N`, up to the coupling-independent
factor `N^((N-1)/2)` relating the two surface measures. -/
noncomputable def berlinKacHardPartition (lam : ι → ℝ) : ℝ :=
  ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1,
    Real.exp ((Fintype.card ι : ℝ) / 2 * berlinKacQuad lam ω)
    ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere

/-- Radial factor `∫_{√(N(1-δ))}^{√(N(1+δ))} r^(N-1) dr` of the soft shell. -/
noncomputable def berlinKacRadialFactor (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ :=
  ∫ r in √((Fintype.card ι : ℝ) * (1 - δ))..√((Fintype.card ι : ℝ) * (1 + δ)),
    r ^ (Fintype.card ι - 1)

/-- The soft shell as an annulus in `EuclideanSpace ℝ ι`. -/
def berlinKacEuclidShell (ι : Type*) [Fintype ι] (δ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | √((Fintype.card ι : ℝ) * (1 - δ)) ≤ ‖x‖ ∧ ‖x‖ ≤ √((Fintype.card ι : ℝ) * (1 + δ))}

lemma berlinKacQuad_smul (lam : ι → ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    berlinKacQuad lam (c • x) = c ^ 2 * berlinKacQuad lam x :=
  sorry

lemma abs_berlinKacQuad_le (lam : ι → ℝ) (Λ : ℝ) (hΛ : ∀ i, |lam i| ≤ Λ)
    (x : EuclideanSpace ℝ ι) : |berlinKacQuad lam x| ≤ Λ * ‖x‖ ^ 2 :=
  sorry

lemma continuous_berlinKacQuad (lam : ι → ℝ) : Continuous (berlinKacQuad lam) :=
  sorry

/-- Membership in the Euclidean annulus is the squared-norm shell condition. -/
lemma mem_berlinKacEuclidShell (δ : ℝ) (hδ0 : 0 ≤ δ) (x : EuclideanSpace ℝ ι) :
    x ∈ berlinKacEuclidShell ι δ ↔
      (Fintype.card ι : ℝ) * (1 - δ) ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (1 + δ) :=
  sorry

/-- The CP-54 shell integral on `ι → ℝ` is the same integral over the Euclidean annulus. -/
theorem berlinKacShellPartition_eq_euclidean (lam : ι → ℝ) (δ : ℝ) (hδ0 : 0 ≤ δ) :
    berlinKacShellPartition lam δ =
      ∫ x in berlinKacEuclidShell ι δ, Real.exp ((1 / 2) * berlinKacQuad lam x) :=
  sorry

lemma isCompact_berlinKacEuclidShell (δ : ℝ) : IsCompact (berlinKacEuclidShell ι δ) :=
  sorry

/-- **Shell versus hard sphere.** With couplings bounded by `Λ` and `0 < δ < 1`, the soft-shell
integral lies between `e^{∓ΛNδ/2}` times the hard-sphere integral times the radial factor. -/
theorem berlinKacShell_hard_bounds [Nonempty ι] (lam : ι → ℝ) (Λ δ : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.exp (-(Λ * (Fintype.card ι : ℝ) * δ / 2)) *
          (berlinKacHardPartition lam * berlinKacRadialFactor ι δ) ≤
        berlinKacShellPartition lam δ ∧
      berlinKacShellPartition lam δ ≤
        Real.exp (Λ * (Fintype.card ι : ℝ) * δ / 2) *
          (berlinKacHardPartition lam * berlinKacRadialFactor ι δ) :=
  sorry

lemma berlinKacHardPartition_nonneg (lam : ι → ℝ) : 0 ≤ berlinKacHardPartition lam :=
  sorry

lemma berlinKacRadialFactor_nonneg (δ : ℝ) (hδ0 : 0 ≤ δ) : 0 ≤ berlinKacRadialFactor ι δ :=
  sorry

/-- **Hard-constraint Laplace estimate.** Under the CP-54 saddle hypotheses, the logarithm of
the hard-sphere integral plus the logarithm of the radial factor is the Gaussian saddle
action up to `(|z| + Λ) N δ / 2 + log 2`. -/
theorem berlinKacHard_log_near_action [Nonempty ι] (lam : ι → ℝ) (Λ δ z m : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    0 < berlinKacHardPartition lam ∧ 0 < berlinKacRadialFactor ι δ ∧
      |Real.log (berlinKacHardPartition lam) + Real.log (berlinKacRadialFactor ι δ) -
          berlinKacGaussianAction lam z| ≤
        (|z| + Λ) * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 :=
  sorry

/-- Closed form of the radial factor: `(b^N - a^N) / N` with `a = √(N(1-δ))`, `b = √(N(1+δ))`. -/
theorem berlinKacRadialFactor_eq [Nonempty ι] (δ : ℝ) :
    berlinKacRadialFactor ι δ =
      (√((Fintype.card ι : ℝ) * (1 + δ)) ^ Fintype.card ι -
        √((Fintype.card ι : ℝ) * (1 - δ)) ^ Fintype.card ι) / Fintype.card ι :=
  sorry

/-- Two-sided bound on the radial factor for `N ≥ 2`, `0 ≤ δ`:
`2 δ (√N)^N / N ≤ ρ ≤ (√(N(1+δ)))^N / N`. -/
theorem berlinKacRadialFactor_bounds [Nonempty ι] (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hN2 : 2 ≤ Fintype.card ι) :
    2 * δ * √(Fintype.card ι : ℝ) ^ Fintype.card ι / Fintype.card ι ≤
        berlinKacRadialFactor ι δ ∧
      berlinKacRadialFactor ι δ ≤
        √((Fintype.card ι : ℝ) * (1 + δ)) ^ Fintype.card ι / Fintype.card ι :=
  sorry

/-- **Explicit hard-constraint estimate** (`N ≥ 2`): the radial factor replaced by
`(N/2) log N`,
`|log Z_hard + (N/2) log N - Φ(z)| ≤ (|z| + Λ + 1) N δ / 2 + log 2 + log (N / (2δ))`. -/
theorem berlinKacHard_log_near_action_explicit [Nonempty ι] (lam : ι → ℝ) (Λ δ z m : ℝ)
    (hΛ : ∀ i, |lam i| ≤ Λ) (hm : 0 < m) (hgap : ∀ i, m ≤ z - lam i)
    (hsaddle : ∑ i, (z - lam i)⁻¹ = (Fintype.card ι : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN2 : 2 ≤ Fintype.card ι)
    (hlarge : 4 * Real.exp (-(δ ^ 2 * m * (Fintype.card ι : ℝ) / 16)) ≤ 1) :
    |Real.log (berlinKacHardPartition lam) +
          (Fintype.card ι : ℝ) / 2 * Real.log (Fintype.card ι) -
          berlinKacGaussianAction lam z| ≤
      (|z| + Λ + 1) * (Fintype.card ι : ℝ) * δ / 2 + Real.log 2 +
        Real.log ((Fintype.card ι : ℝ) / (2 * δ)) :=
  sorry

end Hard

-- ==== appended: R-LEDGER-G (Claude Opus 5.5 medium, 2026-12-25) ====

section Rotation

open Matrix

/-- **Rotation invariance of the surface measure** on the unit sphere of `EuclideanSpace ℝ ι`:
for every linear isometry `L`, `∫ h (L ω) dσ = ∫ h ω dσ`. Proof: both sides times
`∫_1^2 r^(N-1) dr` are annulus integrals (`berlinKac_polar_shell`), and `L` preserves
the annulus and Lebesgue measure. -/
theorem berlinKac_toSphere_integral_isometry {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → ℝ) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1, h (L ω)
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1, h ω
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
  sorry

/-- The quadratic form of a real symmetric matrix in its orthonormal eigenbasis:
`x ⬝ A x = ∑ λᵢ ⟨vᵢ, x⟩²`. -/
theorem berlinKac_dot_mulVec_eq_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ ι) :
    WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x) =
      berlinKacQuad hA.eigenvalues (hA.eigenvectorBasis.repr x) :=
  sorry

/-- **Matrix form of the hard-sphere partition integral.** For a real symmetric coupling
matrix `A`, `∫_{‖ω‖=1} exp ((N/2) ω ⬝ A ω) dσ` equals the diagonal-coupling integral
`berlinKacHardPartition` at the eigenvalues of `A`. -/
theorem berlinKacHard_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ ι) 1,
        Real.exp ((Fintype.card ι : ℝ) / 2 *
          (WithLp.ofLp (ω : EuclideanSpace ℝ ι) ⬝ᵥ (A *ᵥ WithLp.ofLp (ω : EuclideanSpace ℝ ι))))
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere =
      berlinKacHardPartition hA.eigenvalues :=
  sorry

end Rotation

end Coelestis.CriticalPhenomena
