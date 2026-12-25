import CoelestisStatements.ParticlePhysics.AxialAnomalySpectralFlow
import CoelestisStatements.ParticlePhysics.ChiralTrace
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Local axial anomaly in Fujikawa form (PP-10)

Theory: the Adler–Bell–Jackiw anomaly as a local Ward identity, obtained from Fujikawa's
regularized chirality density, in `d = 2` and `d = 4` Minkowski dimensions with an abelian
gauge field, and its consistency with the spectral-flow derivation of
`ParticlePhysics.AxialAnomalySpectralFlow`.

Conventions. Signature `(+, −, …)`, `D_μ = ∂_μ + i e A_μ`, `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`,
`σ^{μν} = ½[γ^μ, γ^ν]`, `D̸² = D² + E` with `E = (ie/2) σ^{μν} F_{μν}`.
`d = 2`: `γ⁰ = [[0,1],[1,0]]`, `γ¹ = [[0,1],[−1,0]]`, `γ⁵ = γ⁰γ¹ = diag(−1, 1)`, `ε^{01} = +1`.
`d = 4`: Physlib's chiral-basis `γ^μ` and `γ⁵ = iγ⁰γ¹γ²γ³ = diag(−1,−1,1,1)` (`γ⁵ = +1` is
right-handed), `ε^{0123} = −1`.

Named analytic inputs (not derived).
* Fujikawa Jacobian: `∂_μ j₅^μ(x) = −2 lim_{s→0⁺} tr[γ⁵ K_s(x, x)]`, with `K_s = e^{s D̸²}`.
  This identity is not proved and does not appear in Lean: no axial current is defined, and
  reading `−2 lim K` as `∂_μ j₅^μ` is the physical interpretation of the theorems below.
* Seeley–DeWitt expansion (a hypothesis `hHeat` of the theorems; `K` is otherwise arbitrary) of the diagonal of `K_s`, after Wick rotation of the spatial momenta:
  `tr[γ⁵ K_s(x, x)] = i^{d−1} (4πs)^{−d/2} (Σ_{k ≤ d/2} s^k tr γ⁵ a_k(x) + s^{d/2} R(s))` with
  `R(s) → 0`, `a₀ = 1`, `a₁ = E`, `a₂ = ½E² + (1/6)□E + (1/12)Ω_{μν}Ω^{μν}`, `Ω = ieF·1`.
  The `□E` term is represented by `E` built from an arbitrary antisymmetric `G = □F`, and
  `Ω_{μν}Ω^{μν}` by an arbitrary scalar `ω`.

Derived: the chirality traces from the Clifford algebra (explicit matrices): `tr γ⁵ = 0`, in
`d = 4` `tr γ⁵ E = 0` (no divergent terms survive), `σ^{μν}F_{μν}` is twice the ordered Clifford
contraction, `tr γ⁵ a₂ = 4ie² Pf(F)`, `ε^{μνρσ}F_{μν}F_{ρσ} = −8 Pf(F)`, and, for any `K` obeying
the assumed expansion, the cutoff limits `−2 lim K = (e/π) ε^{μν} ∂_μ A_ν` (`d = 2`,
`chiralTrace_heatCoeffs_limit_two`) and `−2 lim K = (e²/16π²) ε^{μνρσ} F_{μν} F_{ρσ}` (`d = 4`,
`chiralTrace_heatCoeffs_limit_four`). The genuine content is the trace computation. Consistency: for a constant-in-space electric field in `d = 2`, or parallel `E`, `B`
along `z` in `d = 4` (`F₀₃ = E`, `F₁₂ = −B`, density `e² E B/(2π²)`), the space-time integral of
the local density equals the regularized spectral-flow change of the axial charge.

Not covered: the Jacobian of the fermion path-integral measure (Fujikawa's identity) and the
heat-kernel expansion are inputs; Wick rotation is encoded in the factor `i^{d−1}`; no
regulator independence; non-abelian and gravitational anomalies; the triangle diagram.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Filter Topology MeasureTheory Fermion.Dirac

noncomputable section

/-! ## d = 2 -/

/-- Two-dimensional gamma matrices `γ⁰ = σ₁`, `γ¹ = iσ₂`. -/
def gammaTwo (μ : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, 1; -1, 0]] μ

/-- Two-dimensional chirality `γ⁵ = γ⁰γ¹`. -/
def gammaFiveTwo : Matrix (Fin 2) (Fin 2) ℂ := gammaTwo 0 * gammaTwo 1

/-- `σ^{μν} = ½[γ^μ, γ^ν]` in two dimensions. -/
def sigmaTwo (μ ν : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (gammaTwo μ * gammaTwo ν - gammaTwo ν * gammaTwo μ)

/-- Field strength from the gradient `dA μ ν = ∂_μ A_ν`. -/
def fieldOfGradient (dA : Fin 2 → Fin 2 → ℂ) (μ ν : Fin 2) : ℂ := dA μ ν - dA ν μ

/-- The heat-kernel endomorphism `E = (ie/2) σ^{μν} F_{μν}` in two dimensions. -/
def heatEndoTwo (e : ℝ) (F : Fin 2 → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I * e / 2) • ∑ μ, ∑ ν, F μ ν • sigmaTwo μ ν

/-- Two-dimensional Levi-Civita symbol, `ε^{01} = +1`. -/
def leviTwo (μ ν : Fin 2) : ℂ := (Int.sign ((ν : ℤ) - μ) : ℂ)

/-- Right-hand side of the two-dimensional anomalous Ward identity, `(e/π) ε^{μν} ∂_μ A_ν`. -/
def wardDensityTwo (e : ℝ) (dA : Fin 2 → Fin 2 → ℂ) : ℂ :=
  (e / Real.pi : ℂ) * ∑ μ, ∑ ν, leviTwo μ ν * dA μ ν

/-- Clifford relations of the two-dimensional matrices: `(γ⁰)² = 1`, `(γ¹)² = −1`,
anticommutation, and `γ⁵ = diag(−1, 1)`. -/
theorem gammaTwo_clifford :
    gammaTwo 0 * gammaTwo 0 = 1 ∧ gammaTwo 1 * gammaTwo 1 = -1 ∧
      gammaTwo 0 * gammaTwo 1 + gammaTwo 1 * gammaTwo 0 = 0 ∧
      gammaFiveTwo = !![-1, 0; 0, 1] := by
  sorry

/-- Chirality traces in two dimensions: `tr γ⁵ = 0` and `tr γ⁵ E = 2ie F₀₁`. -/
theorem chiralTraceTwo (e : ℝ) (dA : Fin 2 → Fin 2 → ℂ) :
    Matrix.trace (gammaFiveTwo * 1) = 0 ∧
      Matrix.trace (gammaFiveTwo * heatEndoTwo e (fieldOfGradient dA)) =
        2 * Complex.I * e * fieldOfGradient dA 0 1 := by
  sorry

/-- Chiral trace of the heat-kernel coefficients, `d = 2`. If `K` has the assumed
Seeley–DeWitt form (hypothesis `hHeat`; `K` stands for `tr[γ⁵ K_s(x, x)]`), the chiral traces of
`a₀`, `a₁` give `−2 lim_{s→0⁺} K(s) = (e/π) ε^{μν} ∂_μ A_ν`. The Seeley–DeWitt expansion is a
hypothesis, and the Fujikawa identity `∂_μ j₅^μ = −2 lim K` is not proved. -/
theorem chiralTrace_heatCoeffs_limit_two (e : ℝ) (dA : Fin 2 → Fin 2 → ℂ) (K R : ℝ → ℂ)
    (hHeat : ∀ s : ℝ, 0 < s → K s = Complex.I * ((4 * Real.pi * s : ℝ) : ℂ)⁻¹ *
      (Matrix.trace (gammaFiveTwo * 1) +
        (s : ℂ) * Matrix.trace (gammaFiveTwo * heatEndoTwo e (fieldOfGradient dA)) +
        (s : ℂ) * R s))
    (hRem : Tendsto R (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => -2 * K s) (𝓝[>] 0) (𝓝 (wardDensityTwo e dA)) := by
  sorry

/-! ## d = 4 -/

/-- Lorentz index `μ = 0, 1, 2, 3` as Physlib's `Fin 1 ⊕ Fin 3`. -/
def lorentzIndex (μ : Fin 4) : Fin 1 ⊕ Fin 3 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] μ

/-- Upper-index gamma matrices `γ^μ`, `μ = 0, 1, 2, 3` (Physlib's chiral basis). -/
def gammaUp (μ : Fin 4) : Module.End ℂ Fermion.Dirac := gamma (lorentzIndex μ)

/-- `σ^{μν} = ½[γ^μ, γ^ν]`. -/
def sigmaUp (μ ν : Fin 4) : Module.End ℂ Fermion.Dirac :=
  (1 / 2 : ℂ) • (gammaUp μ * gammaUp ν - gammaUp ν * gammaUp μ)

/-- Antisymmetric field strength `F_{μν}` with lower-index components `f₀₁, …, f₂₃`. -/
def fieldTensor (f01 f02 f03 f12 f13 f23 : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![0, f01, f02, f03], ![-f01, 0, f12, f13], ![-f02, -f12, 0, f23], ![-f03, -f13, -f23, 0]]

/-- The heat-kernel endomorphism `E = (ie/2) σ^{μν} F_{μν}`. -/
def heatEndoFour (e : ℝ) (F : Fin 4 → Fin 4 → ℂ) : Module.End ℂ Fermion.Dirac :=
  (Complex.I * e / 2) • ∑ μ, ∑ ν, F μ ν • sigmaUp μ ν

/-- Second Seeley–DeWitt coefficient `a₂ = ½E² + (1/6)□E + (1/12)Ω_{μν}Ω^{μν}`, with
`□E` built from `G = □F` and the scalar `ω = Ω_{μν}Ω^{μν}`. -/
def heatCoeffTwo (e : ℝ) (F G : Fin 4 → Fin 4 → ℂ) (ω : ℂ) : Module.End ℂ Fermion.Dirac :=
  (1 / 2 : ℂ) • (heatEndoFour e F * heatEndoFour e F) + (1 / 6 : ℂ) • heatEndoFour e G +
    (ω / 12) • 1

/-- Four-dimensional Levi-Civita symbol with `ε^{0123} = −1`. -/
def leviFour (μ ν ρ σ : Fin 4) : ℂ :=
  -((Int.sign ((ν : ℤ) - μ) * Int.sign ((ρ : ℤ) - μ) * Int.sign ((σ : ℤ) - μ) *
    Int.sign ((ρ : ℤ) - ν) * Int.sign ((σ : ℤ) - ν) * Int.sign ((σ : ℤ) - ρ) : ℤ) : ℂ)

/-- Right-hand side of the four-dimensional Ward identity, `(e²/16π²) ε^{μνρσ} F_{μν} F_{ρσ}`. -/
def wardDensityFour (e : ℝ) (F : Fin 4 → Fin 4 → ℂ) : ℂ :=
  ((e ^ 2 / (16 * Real.pi ^ 2) : ℝ) : ℂ) *
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, leviFour μ ν ρ σ * F μ ν * F ρ σ

/-- `σ^{μν} F_{μν}` (all ordered pairs) is twice the ordered Clifford contraction
`Σ_{μ<ν} F_{μν} γ^μγ^ν`. -/
theorem sigma_contraction_eq_clifford (f01 f02 f03 f12 f13 f23 : ℂ) :
    ∑ μ, ∑ ν, fieldTensor f01 f02 f03 f12 f13 f23 μ ν • sigmaUp μ ν =
      (2 : ℂ) • fieldStrengthClifford f01 f02 f03 f12 f13 f23 := by
  sorry

/-- `ε^{μνρσ} F_{μν} F_{ρσ} = −8 Pf(F)` with `Pf(F) = F₀₁F₂₃ − F₀₂F₁₃ + F₀₃F₁₂`. -/
theorem levi_contraction (f01 f02 f03 f12 f13 f23 : ℂ) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, leviFour μ ν ρ σ * fieldTensor f01 f02 f03 f12 f13 f23 μ ν *
        fieldTensor f01 f02 f03 f12 f13 f23 ρ σ =
      -8 * (f01 * f23 - f02 * f13 + f03 * f12) := by
  sorry

/-- Chirality traces of the Seeley–DeWitt coefficients in four dimensions: the `s⁻²` and `s⁻¹`
terms have zero chirality trace and `tr γ⁵ a₂ = 4ie² Pf(F)`. -/
theorem chiral_traces_heat_coeffs (e : ℝ) (f01 f02 f03 f12 f13 f23 : ℂ)
    (G : Fin 4 → Fin 4 → ℂ) (g01 g02 g03 g12 g13 g23 : ℂ)
    (hG : G = fieldTensor g01 g02 g03 g12 g13 g23) (ω : ℂ) :
    chiralSpinTrace 1 = 0 ∧
      chiralSpinTrace (heatEndoFour e (fieldTensor f01 f02 f03 f12 f13 f23)) = 0 ∧
      chiralSpinTrace (heatCoeffTwo e (fieldTensor f01 f02 f03 f12 f13 f23) G ω) =
        4 * Complex.I * e ^ 2 * (f01 * f23 - f02 * f13 + f03 * f12) := by
  sorry

/-- Chiral trace of the heat-kernel coefficients, `d = 4`. If `K` has the assumed
Seeley–DeWitt form (hypothesis `hHeat`), the chiral traces `tr γ⁵ a₀ = tr γ⁵ a₁ = 0` cancel the
divergent `s⁻²` and `s⁻¹` terms and `tr γ⁵ a₂ = 4ie² Pf(F)` gives
`−2 lim_{s→0⁺} K(s) = (e²/16π²) ε^{μνρσ} F_{μν} F_{ρσ}`. The Seeley–DeWitt expansion is a
hypothesis, and the Fujikawa identity `∂_μ j₅^μ = −2 lim K` is not proved. -/
theorem chiralTrace_heatCoeffs_limit_four (e : ℝ) (f01 f02 f03 f12 f13 f23 : ℂ)
    (g01 g02 g03 g12 g13 g23 ω : ℂ) (K R : ℝ → ℂ)
    (hHeat : ∀ s : ℝ, 0 < s → K s = Complex.I ^ 3 * ((4 * Real.pi * s : ℝ) : ℂ)⁻¹ ^ 2 *
      (chiralSpinTrace 1 +
        (s : ℂ) * chiralSpinTrace (heatEndoFour e (fieldTensor f01 f02 f03 f12 f13 f23)) +
        (s : ℂ) ^ 2 * chiralSpinTrace (heatCoeffTwo e (fieldTensor f01 f02 f03 f12 f13 f23)
          (fieldTensor g01 g02 g03 g12 g13 g23) ω) +
        (s : ℂ) ^ 2 * R s))
    (hRem : Tendsto R (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => -2 * K s) (𝓝[>] 0)
      (𝓝 (wardDensityFour e (fieldTensor f01 f02 f03 f12 f13 f23))) := by
  sorry

/-! ## Consistency with spectral flow -/

/-- Temporal-gauge gradient in two dimensions for a spatially constant field: `∂₀A₁ = E`
(`A₀ = 0`, `A₁ = −A`, `E = −dA/dt`), all other components zero. -/
def temporalGradientTwo (E : ℝ) : Fin 2 → Fin 2 → ℂ := ![![0, (E : ℂ)], ![0, 0]]

/-- Parallel electric and magnetic fields along `z`: `F₀₃ = E`, `F₁₂ = −B`. -/
def parallelField (E B : ℝ) : Fin 4 → Fin 4 → ℂ := fieldTensor 0 0 E (-B) 0 0

/-- Known values of the local densities: `(e/π) E` in two dimensions and `e² E B/(2π²)` for
parallel fields in four dimensions. -/
theorem ward_densities_constant_fields (e E B : ℝ) :
    wardDensityTwo e (temporalGradientTwo E) = ((e / Real.pi * E : ℝ) : ℂ) ∧
      wardDensityFour e (parallelField E B) = ((e ^ 2 * E * B / (2 * Real.pi ^ 2) : ℝ) : ℂ) := by
  sorry

/-- Consistency in two dimensions: the space-time integral over `[t₀, t₁] × [0, L]` of the
local Fujikawa density equals the cutoff limit of the regularized spectral-flow change of the
axial charge. -/
theorem fujikawa_matches_spectral_flow_two {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e L (A t₁)) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (∫ t in t₀..t₁, L * (wardDensityTwo e (temporalGradientTwo (E t))).re)) := by
  sorry

/-- Consistency in four dimensions: with parallel `E(t)` and constant `B` along `z`, flux
`eBLₓL_y = 2πN`, the space-time integral of the local density `(e²/16π²) εFF` over
`[t₀, t₁] × V` equals the cutoff limit of the lowest-Landau-level spectral-flow change of the
axial charge (degeneracy counted). -/
theorem fujikawa_matches_spectral_flow_four {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx) (hLz : 0 < Lz)
    (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁)
    (hGap₀ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₀))
    (hGap₁ : ∀ n : ℤ, (n : ℝ) ≠ fluxPhase e Lz (A t₁)) :
    Tendsto (fun δ => ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        regAxialChange e Lz (A t₀) (A t₁) δ) (𝓝[>] 0)
      (𝓝 (∫ t in t₀..t₁, (Lx * Ly * Lz) * (wardDensityFour e (parallelField (E t) B)).re)) := by
  sorry

end

end Coelestis.ParticlePhysics
