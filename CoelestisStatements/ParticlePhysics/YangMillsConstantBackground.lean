import CoelestisStatements.ParticlePhysics.YangMillsOneLoopHeatKernel
import CoelestisStatements.ParticlePhysics.AxialAnomalySpectralFlow
import CoelestisStatements.AdvancedQuantum.LandauLevels
import CoelestisStatements.RateTheory.InstantonRateLaplace
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false

/-!
# One-loop Yang–Mills in a covariantly constant background (PP-13)

For the one-loop beta function a covariantly constant background suffices. In that setting this
module derives, rather than assumes, the ingredients that `YangMillsOneLoopHeatKernel` took as
named inputs.

* **Fluctuation operator.** `gluon_fluctuation_operator`: the quadratic part of the Yang–Mills
  action plus the background-Feynman-gauge term is the quadratic form of `-D² δ_ρσ - 2 ad F_ρσ`,
  as an algebraic identity for any trace-skew covariant derivative whose commutator is the
  curvature; `gluon_fluctuation_operator_adjoint` discharges those hypotheses for `D_μ = ad A_μ`
  with constant `A_μ`.
* **Heat trace from the spectrum.** PP-10's guiding-centre count (`landau_degeneracy`) and the
  level sum `Σ e^{-s(2n+1)b} = 1/(2 sinh sb)` give the plane heat trace `(b/4πs)/sinh(sb)`
  (`landau_plane_heat_trace`); the free plane is a Gaussian integral (`free_plane_heat_trace`).
  The small-`s` expansions (`planeFactor_tendsto`, `tendsto_exp_second_order`) give the `s⁰`
  coefficient `Σ(-b²/6 + e²/2)`, which equals `seeleyDeWittA2 Ω E`
  (`constantBackground_heatKernel_coefficient`). QA-37's Landau levels are the
  covariant-Laplacian eigenvalues (`landauLevel_covariantLaplacian`).
* **Proper time.** Frullani's integral gives `log λ` (`properTime_log_eigenvalue`); the cutoff
  form `∫_{1/Λ²}^{1/μ²} ds/s = log(Λ²/μ²)` is `properTime_log` in `YangMillsOneLoopHeatKernel`.
* **Statistical weights.** A real Gaussian gives `½ log det A` (`boson_gaussian_weight`, from
  RT-13); in the exterior algebra `Π_i (Aθ)_i = det A · θ_1⋯θ_n`, the finite Berezin Gaussian
  (`grassmann_wedge_det`); a Dirac determinant gives `½ log |det D̸²|`
  (`dirac_determinant_weight`).

Setting: natural units; flat Euclidean 4-space; the constant abelian (Cartan) background is
diagonal, with field strength `b_j` in the `0–1` plane and spin couplings `e_j`.
Not covered: the continuum effective action as the limit of mode-truncated Gaussian integrals,
the reduction of a general covariantly constant SU(3) background to Cartan charge sectors, and the
Berezin integral as a linear functional on the whole exterior algebra (only the top-degree
identity is proved).
-/

namespace Coelestis.ParticlePhysics

open Filter Topology Matrix

section Fluctuation

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Field strength of background plus fluctuation, `F_μν + D_μ a_ν - D_ν a_μ + [a_μ, a_ν]`
  (coupling absorbed into the fields). -/
def fluctFieldStrength (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ) (a : Fin 4 → Matrix N N ℂ) (μ ν : Fin 4) :
    Matrix N N ℂ :=
  F μ ν + (D μ (a ν) - D ν (a μ)) + (a μ * a ν - a ν * a μ)

/-- Yang–Mills Lagrangian density `Σ_μν tr(F_μν F_μν)` of background plus fluctuation. -/
def ymDensity (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ) (a : Fin 4 → Matrix N N ℂ) : ℂ :=
  ∑ μ, ∑ ν, trace (fluctFieldStrength D F a μ ν * fluctFieldStrength D F a μ ν)

/-- Background-gauge condition `D_μ a_μ`; the gauge-fixing term is `tr((D_μ a_μ)²)`. -/
def backgroundGauge (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (a : Fin 4 → Matrix N N ℂ) : Matrix N N ℂ :=
  ∑ μ, D μ (a μ)

/-- **Gluon fluctuation operator from the second variation.** Given a covariant derivative that
  is skew for the trace pairing and whose commutator is the background curvature, the quadratic
  part of the Yang–Mills action plus the background-Feynman-gauge term (twice the gauge-fixing
  square) equals `-2 Σ_ν tr(a_ν (D² a_ν + 2 [F_νμ, a_μ]))`, i.e. the operator `-D² δ - 2 ad F`.
  The left side isolates the quadratic part as the even part minus the background and the
  quartic term. -/
theorem gluon_fluctuation_operator (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ)
    (F : Fin 4 → Fin 4 → Matrix N N ℂ)
    (hSkew : ∀ μ x y, trace (D μ x * y) = -trace (x * D μ y))
    (hCurv : ∀ μ ν x, D μ (D ν x) - D ν (D μ x) = F μ ν * x - x * F μ ν)
    (hAnti : ∀ μ ν, F ν μ = -F μ ν) (a : Fin 4 → Matrix N N ℂ) :
    (ymDensity D F a + ymDensity D F (-a)) / 2 - ymDensity D F 0
        - ∑ μ, ∑ ν, trace ((a μ * a ν - a ν * a μ) * (a μ * a ν - a ν * a μ))
        + 2 * trace (backgroundGauge D a * backgroundGauge D a) =
      -2 * ∑ ν, trace (a ν * (∑ ρ, D ρ (D ρ (a ν)) +
        (2 : ℂ) • ∑ μ, (F ν μ * a μ - a μ * F ν μ))) := by
  sorry
/-- Covariant derivative of a constant background `A_μ` acting in the adjoint:
  `D_μ x = [A_μ, x]`. -/
def adjointCovDeriv (A : Fin 4 → Matrix N N ℂ) (μ : Fin 4) : Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ :=
  LinearMap.mulLeft ℂ (A μ) - LinearMap.mulRight ℂ (A μ)

/-- The background-Feynman-gauge gluon operator for a constant (in general non-abelian)
  background `A_μ`, with field strength `F_μν = [A_μ, A_ν]`: the hypotheses of
  `gluon_fluctuation_operator` are derived, not assumed. -/
theorem gluon_fluctuation_operator_adjoint (A : Fin 4 → Matrix N N ℂ)
    (a : Fin 4 → Matrix N N ℂ) :
    (ymDensity (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ) a +
        ymDensity (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ) (-a)) / 2
        - ymDensity (adjointCovDeriv A) (fun μ ν => A μ * A ν - A ν * A μ) 0
        - ∑ μ, ∑ ν, trace ((a μ * a ν - a ν * a μ) * (a μ * a ν - a ν * a μ))
        + 2 * trace (backgroundGauge (adjointCovDeriv A) a * backgroundGauge (adjointCovDeriv A) a) =
      -2 * ∑ ν, trace (a ν * (∑ ρ, adjointCovDeriv A ρ (adjointCovDeriv A ρ (a ν)) +
        (2 : ℂ) • ∑ μ, ((A ν * A μ - A μ * A ν) * a μ - a μ * (A ν * A μ - A μ * A ν)))) := by
  sorry
end Fluctuation

/-! ## Proper-time representation -/

/-- **Frullani proper-time representation**: for `λ > 0`,
  `∫_ε^T (e^{-s} - e^{-sλ}) / s ds → log λ` as `ε → 0⁺`, `T → ∞`. -/
theorem properTime_log_eigenvalue (lam : ℝ) (hLam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ => ∫ s in p.1..p.2, s⁻¹ * (Real.exp (-s) - Real.exp (-(lam * s))))
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (Real.log lam)) := by
  sorry
/-- Landau-level sum `Σ_n e^{-s(2n+1)b}`. -/
noncomputable def landauLevelSum (b s : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-(s * ((2 * n + 1) * b)))

/-- The geometric Landau sum: `Σ_n e^{-s(2n+1)b} = 1 / (2 sinh(s b))` for `b, s > 0`. -/
theorem landauLevelSum_eq (b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    landauLevelSum b s = 1 / (2 * Real.sinh (s * b)) := by
  sorry
/-- Small-argument expansion `x / sinh x = 1 - x²/6 + o(x²)`. -/
theorem tendsto_div_sinh :
    Tendsto (fun x : ℝ => (x / Real.sinh x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (-1 / 6)) := by
  sorry
/-- Ratio of the heat trace in a plane with constant field strength `b` to the free one:
  `s b / sinh(s b)` (`1` when `b = 0`). -/
noncomputable def planeFactor (b s : ℝ) : ℝ := if b = 0 then 1 else s * b / Real.sinh (s * b)

/-- `s b / sinh(s b) = 1 - s² b²/6 + o(s²)`: this is the origin of `(1/12) tr Ω_μν Ω_μν`. -/
theorem planeFactor_tendsto (b : ℝ) :
    Tendsto (fun s => (planeFactor b s - 1) / s ^ 2) (𝓝[>] 0) (𝓝 (-b ^ 2 / 6)) := by
  sorry
/-- Landau heat trace per unit area (natural units): with flux quantization the guiding-centre
  count of PP-10 gives the degeneracy per area, and the levels `(2n + 1) e B` give
  `(N / (LₓL_y)) Σ_n e^{-s(2n+1)eB} = planeFactor (eB) s / (4π s)`. -/
theorem landau_plane_heat_trace {e B Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ)
    (hN : 0 < N) (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) (hField : 0 < e * B)
    (s : ℝ) (hs : 0 < s) :
    ((landauGuidingCentres e B Lx Ly).ncard : ℝ) / (Lx * Ly) * landauLevelSum (e * B) s =
      planeFactor (e * B) s / (4 * Real.pi * s) := by
  sorry
/-- The Landau levels of QA-37 are the eigenvalues `(2n + 1) e B / ħ` of the covariant
  Laplacian `-D² = 2 m H / ħ²`. -/
theorem landauLevel_covariantLaplacian (m e B : ℝ) (hMass : m ≠ 0) (n : ℕ) :
    2 * m * Coelestis.AdvancedQuantum.landauLevel m e B n / (Constants.ℏ : ℝ) ^ 2 =
      (2 * n + 1) * (e * B / (Constants.ℏ : ℝ)) := by
  sorry
/-- `e^{s e} = 1 + s e + s² e²/2 + o(s²)`: this is the origin of `½ tr E²`. -/
theorem tendsto_exp_second_order (e : ℝ) :
    Tendsto (fun s : ℝ => (Real.exp (s * e) - 1 - s * e) / s ^ 2) (𝓝[>] 0) (𝓝 (e ^ 2 / 2)) := by
  sorry
/-- `16π² s²` times the heat-trace density of `Δ = -D² - E` for a constant abelian background:
  component `j` has field strength `b j` in the `0–1` plane (Landau factor), free motion in the
  `2–3` plane, and constant spin coupling `e j`. -/
noncomputable def constantBackgroundHeatTrace {k : ℕ} (b e : Fin k → ℝ) (s : ℝ) : ℝ :=
  ∑ j, planeFactor (b j) s / (4 * Real.pi * s) * (1 / (4 * Real.pi * s)) * Real.exp (s * e j)

/-- The free transverse factor from the Gaussian integral:
  `(∫ dk e^{-s k²})² / (2π)² = 1 / (4π s)`. -/
theorem free_plane_heat_trace (s : ℝ) (hs : 0 < s) :
    (∫ x : ℝ, Real.exp (-s * x ^ 2)) ^ 2 / (2 * Real.pi) ^ 2 = 1 / (4 * Real.pi * s) := by
  sorry
/-- Each summand of `constantBackgroundHeatTrace` is the product of spectral data: the Landau
  heat trace per area in the `0–1` plane (PP-10 degeneracy, levels `(2n+1)b`), the free Gaussian
  factor in the `2–3` plane, and the spin factor `e^{s e}`. -/
theorem heatTrace_component_spectral {e B Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) (N : ℕ)
    (hN : 0 < N) (hFlux : e * B * Lx * Ly = 2 * Real.pi * N) (hField : 0 < e * B)
    (eSpin s : ℝ) (hs : 0 < s) :
    planeFactor (e * B) s / (4 * Real.pi * s) * (1 / (4 * Real.pi * s)) * Real.exp (s * eSpin) =
      ((landauGuidingCentres e B Lx Ly).ncard : ℝ) / (Lx * Ly) * landauLevelSum (e * B) s *
        ((∫ x : ℝ, Real.exp (-s * x ^ 2)) ^ 2 / (2 * Real.pi) ^ 2) * Real.exp (s * eSpin) := by
  sorry
/-- The `s²` coefficient of `16π² s² K(s)` for the constant background is
  `Σ_j (-b_j²/6 + e_j²/2)`, derived from the spectrum. -/
theorem constantBackground_a2 {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun s => (16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s - k
        - s * ∑ j, e j) / s ^ 2) (𝓝[>] 0) (𝓝 (∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2))) := by
  sorry
/-- The curvature of the constant abelian background in the `0–1` plane, `Ω₀₁ = -i b`. -/
noncomputable def planeCurvature {k : ℕ} (b : Fin k → ℝ) (μ ν : Fin 4) :
    Matrix (Fin k) (Fin k) ℂ :=
  if μ = 0 ∧ ν = 1 then diagonal (fun j => -Complex.I * b j)
  else if μ = 1 ∧ ν = 0 then diagonal (fun j => Complex.I * b j) else 0

/-- The Seeley–DeWitt formula `tr((1/12) Ω_μν Ω_μν + ½ E²)` evaluated on the constant
  background gives the same number as the spectral expansion. -/
theorem seeleyDeWittA2_plane {k : ℕ} (b e : Fin k → ℝ) :
    seeleyDeWittA2 (planeCurvature b) (diagonal fun j => (e j : ℂ)) =
      ((∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2) : ℝ) : ℂ) := by
  sorry
/-- **The heat-kernel coefficient for constant backgrounds is a theorem**: the `s⁰` coefficient of
  `16π² s² Tr e^{-sΔ}` (after removing the `s⁻²` and `s⁻¹` terms) equals
  `seeleyDeWittA2 Ω E = tr((1/12) Ω_{μν}Ω_{μν} + ½ E²)`. -/
theorem constantBackground_heatKernel_coefficient {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun s => (((16 * Real.pi ^ 2 * s ^ 2 * constantBackgroundHeatTrace b e s - k
        - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (seeleyDeWittA2 (planeCurvature b) (diagonal fun j => (e j : ℂ)))) := by
  sorry
/-! ## Statistical weights from finite-dimensional Gaussian integrals -/

/-- Bosonic weight: a real Gaussian integral gives `-log Z = ½ log det A - (n/2) log 2π`
  (from RT-13's `gaussian_integral_posDef`). -/
theorem boson_gaussian_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) :
    -Real.log (∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (A *ᵥ x)) / (2 * 1))) =
      1 / 2 * Real.log A.det - Fintype.card ι / 2 * Real.log (2 * Real.pi) := by
  sorry
/-- Grassmann (Berezin) Gaussian: in the exterior algebra the product of the `n` linear forms
  `(Aθ)_i = Σ_j A_ij θ_j` is `det A` times `θ_1 ∧ ⋯ ∧ θ_n`; with the Berezin normalisation
  `∫ θ_1 ⋯ θ_n = 1` this is `∫ Π_i (Aθ)_i = det A`. -/
theorem grassmann_wedge_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.ιMulti ℂ n (fun i => A i) =
      A.det • ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.basisFun ℂ (Fin n) i) := by
  sorry
/-- Dirac weight: `log |det D̸| = ½ log |det D̸²|`, so a Grassmann integral over a Dirac field
  (`det D̸`) contributes `-½ log det D̸²` to `Γ = -log Z`. -/
theorem dirac_determinant_weight {n : ℕ} (Dm : Matrix (Fin n) (Fin n) ℂ) :
    Real.log ‖Dm.det‖ = 1 / 2 * Real.log ‖(Dm * Dm).det‖ := by
  sorry
end Coelestis.ParticlePhysics
