import CoelestisStatements.ParticlePhysics.YangMillsConstantBackground
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian

set_option autoImplicit false

/-!
# PP-13: regularised mode sums, general constant backgrounds and the matching condition

Fourth step of the PP-13 derivation chain; it removes three inputs left by
`YangMillsConstantBackground`.

1. **Continuum limit of the mode sum.** On a circle of length `L` the explicit mode sum
   `(1/L) Σ_{n∈ℤ} e^{-s(2πn/L)²}` equals `(4πs)^{-1/2} θ(L²/(4πs))` by Poisson summation
   (`circleHeatTrace_eq`), and `θ → 1` (`thetaSum_tendsto_one`), so the mode sum tends to the
   Gaussian integral (`circleHeatTrace_tendsto`). For the constant background on a Landau plane
   times a free torus of side `L`, the proper-time-regularised one-loop action density
   `-½ ∫_{1/Λ²}^{1/μ²} ds/s K_L(s)` converges as `L → ∞` to the continuum action
   (`modeAction_tendsto`, dominated convergence). Its `Λ`-dependence is `Λ ∂Γ/∂Λ = -K(1/Λ²)`
   (`continuumAction_hasDerivAt`) and, after the quartic and quadratic power terms,
   `16π² Λ ∂Γ/∂Λ → -a₂` (`continuumAction_log_coefficient`): the coefficient of `log(Λ²/μ²)` is
   `-a₂/(32π²)` with `a₂ = seeleyDeWittA2`.
2. **General covariantly constant backgrounds.** Covariant constancy forces commuting curvature
   components (`covariantlyConstant_commute`); commuting Hermitian matrices are simultaneously
   unitarily diagonalisable (`exists_unitary_simultaneous_diag`, from Mathlib's joint
   eigenspaces); the Seeley–DeWitt density is unitarily invariant (`seeleyDeWittA2_unitary_conj`);
   hence every such background reduces to Cartan charge sectors with the same `a₂`
   (`covariantlyConstant_cartan_reduction`, `seeleyDeWittA2_diagonal`). Fields in two planes are
   handled by the product of plane factors (`twoPlane_a2`, `twoPlane_heatKernel_coefficient`,
   `twoPlane_component_spectral`).
3. **Matching.** The renormalisation condition `1/g(μ)² = 1/g₀² + (b₀/(8π²)) log(μ/Λ)` is
   equivalent to `g(Λ) = g₀` with `μ dg/dμ = -b₀ g³/(16π²)` (`matching_iff_beta`); the
   definition `effectiveInvCouplingSq` is this condition with `b₀ = 2C`
   (`effectiveInvCouplingSq_eq_matching`).

4. **Mode-by-mode form.** For positive Landau fields, the mode-sum heat trace is the explicit
   sum of `e^{-sλ}` over sectors and torus modes `(n, m₃, m₄)` with degeneracy weight `b/(2πL²)`
   (`hasSum_sector_modes`, `hasSum_modeHeatTrace`); exchanging that sum with the proper-time
   integral (dominated convergence for series, nonnegative integrands) writes the regularised
   action as the sum of per-mode weights `-½ ∫ ds/s e^{-sλ}` (`modeAction_eq_sum_modeWeights`),
   and each weight differs from the reference weight by `½ log λ` once the cut-offs are removed
   (`modeWeight_sub_tendsto`, Frullani).

Setting: natural units, flat Euclidean four dimensions; the Landau plane is the exact
flux-quantised torus of PP-10; the free plane is a square torus of side `L → ∞`.
Not covered here: the orthogonal normal form of one sector's field strength (proved in
`YangMillsSectorNormalForm`), and the limit of the Landau-plane torus at non-quantised sizes.
-/

namespace Coelestis.ParticlePhysics

open Filter Topology Real

/-- Jacobi theta sum `θ(t) = Σ_{n ∈ ℤ} e^{-π t n²}`. -/
noncomputable def thetaSum (t : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-π * t * (n : ℝ) ^ 2)

/-- `θ` is antitone on `t > 0`. -/
theorem thetaSum_le {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t) : thetaSum t ≤ thetaSum t₀ := by
  sorry

/-- `θ(t) ≥ 1` (the `n = 0` term). -/
theorem one_le_thetaSum {t : ℝ} (ht : 0 < t) : 1 ≤ thetaSum t := by
  sorry

/-- `θ(t) → 1` as `t → ∞`: only the `n = 0` term survives. -/
theorem thetaSum_tendsto_one : Tendsto thetaSum atTop (𝓝 1) := by
  sorry

/-- Heat trace per unit length of `-d²/dx²` on a circle of length `L`: the explicit mode sum
  `(1/L) Σ_{n ∈ ℤ} e^{-s (2πn/L)²}`. -/
noncomputable def circleHeatTrace (L s : ℝ) : ℝ :=
  1 / L * ∑' n : ℤ, Real.exp (-(s * (2 * π * n / L) ^ 2))

/-- Poisson summation: the circle mode sum is the continuum value times a theta factor,
  `(1/√(4πs)) θ(L²/(4πs))`. -/
theorem circleHeatTrace_eq {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    circleHeatTrace L s = 1 / Real.sqrt (4 * π * s) * thetaSum (L ^ 2 / (4 * π * s)) := by
  sorry

/-- **Riemann-sum limit of the mode sum**: as `L → ∞` the circle heat trace per length tends to
  the Gaussian-integral value `1/√(4πs)`. -/
theorem circleHeatTrace_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L => circleHeatTrace L s) atTop (𝓝 (1 / Real.sqrt (4 * π * s))) := by
  sorry

/-- The explicit mode sum on `T² × T²_L`: Landau plane (exact per area under flux quantization,
  `landau_plane_heat_trace`) times the free plane as a square torus of side `L` (two circle mode
  sums), times the spin factor. -/
noncomputable def modeHeatTrace {k : ℕ} (b e : Fin k → ℝ) (L s : ℝ) : ℝ :=
  ∑ j, planeFactor (b j) s / (4 * π * s) * circleHeatTrace L s ^ 2 * Real.exp (s * e j)

theorem modeHeatTrace_eq {k : ℕ} (b e : Fin k → ℝ) {L s : ℝ} (hL : 0 < L) (hs : 0 < s) :
    modeHeatTrace b e L s =
      thetaSum (L ^ 2 / (4 * π * s)) ^ 2 * constantBackgroundHeatTrace b e s := by
  sorry

/-- As the free-plane torus grows, the mode-sum heat trace tends to the continuum one. -/
theorem modeHeatTrace_tendsto {k : ℕ} (b e : Fin k → ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun L => modeHeatTrace b e L s) atTop (𝓝 (constantBackgroundHeatTrace b e s)) := by
  sorry

/-- Proper-time regularised one-loop action density of the mode sum, `-½ ∫_{1/Λ²}^{1/μ²} ds/s K_L(s)`. -/
noncomputable def modeAction {k : ℕ} (b e : Fin k → ℝ) (L Λ μ : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in (1 / Λ ^ 2)..(1 / μ ^ 2), s⁻¹ * modeHeatTrace b e L s

/-- The continuum counterpart, with the heat trace derived from the spectrum. -/
noncomputable def continuumAction {k : ℕ} (b e : Fin k → ℝ) (Λ μ : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in (1 / Λ ^ 2)..(1 / μ ^ 2), s⁻¹ * constantBackgroundHeatTrace b e s

/-- **Continuum limit of the regularised mode sum.** For fixed cut-offs `Λ, μ > 0` the
  proper-time-regularised one-loop action density of the explicit mode sum converges, as the
  torus grows, to the continuum action built from the spectral heat trace. -/
theorem modeAction_tendsto {k : ℕ} (b e : Fin k → ℝ) {Λ μ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ) :
    Tendsto (fun L => modeAction b e L Λ μ) atTop (𝓝 (continuumAction b e Λ μ)) := by
  sorry

/-- Proper-time FTC: `Λ ∂Γ/∂Λ = -K(1/Λ²)` for the continuum action. -/
theorem continuumAction_hasDerivAt {k : ℕ} (b e : Fin k → ℝ) {Λ μ : ℝ} (hΛ : 0 < Λ)
    (hμ : 0 < μ) :
    HasDerivAt (fun Λ' => continuumAction b e Λ' μ)
      (-constantBackgroundHeatTrace b e (1 / Λ ^ 2) / Λ) Λ := by
  sorry

/-- **The `log Λ` coefficient of the regularised action is the spectral `a₂`.** After removing
  the quartic and quadratic power divergences,
  `16π² Λ ∂Γ/∂Λ + kΛ⁴ + Λ² Σe → -a₂` with `a₂ = Σ_j (-b_j²/6 + e_j²/2) = seeleyDeWittA2 Ω E`;
  i.e. `Γ = -(a₂/(32π²)) log(Λ²/μ²) + power terms + o(1)`. -/
theorem continuumAction_log_coefficient {k : ℕ} (b e : Fin k → ℝ) :
    Tendsto (fun Λ : ℝ => 16 * π ^ 2 * (-constantBackgroundHeatTrace b e (1 / Λ ^ 2)) +
        k * Λ ^ 4 + Λ ^ 2 * ∑ j, e j) atTop (𝓝 (-∑ j, (-b j ^ 2 / 6 + e j ^ 2 / 2))) := by
  sorry

/-- `16π² s²` times the heat-trace density for a constant abelian background with field
  strengths `b j` in the `0–1` plane and `c j` in the `2–3` plane (both Landau planes). -/
noncomputable def twoPlaneHeatTrace {k : ℕ} (b c e : Fin k → ℝ) (s : ℝ) : ℝ :=
  ∑ j, planeFactor (b j) s / (4 * π * s) * (planeFactor (c j) s / (4 * π * s)) *
    Real.exp (s * e j)

/-- Two-plane spectral coefficient: `Σ_j (-b_j²/6 - c_j²/6 + e_j²/2)`. -/
theorem twoPlane_a2 {k : ℕ} (b c e : Fin k → ℝ) :
    Tendsto (fun s => (16 * π ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
        - s * ∑ j, e j) / s ^ 2) (𝓝[>] 0)
      (𝓝 (∑ j, (-b j ^ 2 / 6 - c j ^ 2 / 6 + e j ^ 2 / 2))) := by
  sorry

/-- Curvature of a constant abelian background with field `b` in the `0–1` plane and `c` in the
  `2–3` plane. -/
noncomputable def twoPlaneCurvature {k : ℕ} (b c : Fin k → ℝ) (μ ν : Fin 4) :
    Matrix (Fin k) (Fin k) ℂ :=
  if μ = 0 ∧ ν = 1 then Matrix.diagonal (fun j => -Complex.I * b j)
  else if μ = 1 ∧ ν = 0 then Matrix.diagonal (fun j => Complex.I * b j)
  else if μ = 2 ∧ ν = 3 then Matrix.diagonal (fun j => -Complex.I * c j)
  else if μ = 3 ∧ ν = 2 then Matrix.diagonal (fun j => Complex.I * c j) else 0

theorem seeleyDeWittA2_twoPlane {k : ℕ} (b c e : Fin k → ℝ) :
    seeleyDeWittA2 (twoPlaneCurvature b c) (Matrix.diagonal fun j => (e j : ℂ)) =
      ((∑ j, (-b j ^ 2 / 6 - c j ^ 2 / 6 + e j ^ 2 / 2) : ℝ) : ℂ) := by
  sorry

/-- Two-plane heat-kernel coefficient equals `seeleyDeWittA2`. -/
theorem twoPlane_heatKernel_coefficient {k : ℕ} (b c e : Fin k → ℝ) :
    Tendsto (fun s => (((16 * π ^ 2 * s ^ 2 * twoPlaneHeatTrace b c e s - k
        - s * ∑ j, e j) / s ^ 2 : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (seeleyDeWittA2 (twoPlaneCurvature b c) (Matrix.diagonal fun j => (e j : ℂ)))) := by
  sorry

/-- **Renormalisation condition ⇔ beta function.** For a positive differentiable coupling
  `g(μ)` on `μ > 0`, the matching condition `1/g(μ)² = 1/g₀² + (b₀/(8π²)) log(μ/Λ)` holds for all
  `μ > 0` iff `g(Λ) = g₀` and `μ dg/dμ = -b₀ g³/(16π²)` for all `μ > 0`. -/
theorem matching_iff_beta (g g' : ℝ → ℝ) (g₀ Λ b₀ : ℝ) (hg₀ : 0 < g₀) (hΛ : 0 < Λ)
    (hPos : ∀ μ, 0 < μ → 0 < g μ) (hDeriv : ∀ μ, 0 < μ → HasDerivAt g (g' μ) μ) :
    (∀ μ, 0 < μ → 1 / g μ ^ 2 = 1 / g₀ ^ 2 + b₀ / (8 * π ^ 2) * Real.log (μ / Λ)) ↔
      (g Λ = g₀ ∧ ∀ μ, 0 < μ → μ * g' μ = -b₀ * g μ ^ 3 / (16 * π ^ 2)) := by
  sorry

/-- Each two-plane summand is the product of two Landau-plane heat traces per area (PP-10
  degeneracy and Landau levels in each plane) and the spin factor. -/
theorem twoPlane_component_spectral {e B₁ B₂ L₁ L₂ L₃ L₄ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hL₃ : 0 < L₃) (hL₄ : 0 < L₄) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : e * B₁ * L₁ * L₂ = 2 * π * N₁) (hFlux₂ : e * B₂ * L₃ * L₄ = 2 * π * N₂)
    (hField₁ : 0 < e * B₁) (hField₂ : 0 < e * B₂) (eSpin s : ℝ) (hs : 0 < s) :
    planeFactor (e * B₁) s / (4 * π * s) * (planeFactor (e * B₂) s / (4 * π * s)) *
        Real.exp (s * eSpin) =
      ((landauGuidingCentres e B₁ L₁ L₂).ncard : ℝ) / (L₁ * L₂) * landauLevelSum (e * B₁) s *
        (((landauGuidingCentres e B₂ L₃ L₄).ncard : ℝ) / (L₃ * L₄) * landauLevelSum (e * B₂) s) *
        Real.exp (s * eSpin) := by
  sorry

/-- The matching definition of `YangMillsOneLoopHeatKernel` is the renormalisation condition of
  `matching_iff_beta` with `b₀ = 2C`. -/
theorem effectiveInvCouplingSq_eq_matching (g₀ Λ C μ : ℝ) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    effectiveInvCouplingSq g₀ Λ C μ = 1 / g₀ ^ 2 + 2 * C / (8 * π ^ 2) * Real.log (μ / Λ) := by
  sorry

section CartanReduction

open Matrix Function

/-- Joint eigenbasis: a commuting family of symmetric operators on a finite-dimensional complex
  inner-product space has an orthonormal basis of joint eigenvectors. -/
theorem exists_joint_eigenbasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} (T : ι → E →ₗ[ℂ] E) (hSymm : ∀ i, (T i).IsSymmetric)
    (hComm : Pairwise (Commute on T)) :
    ∃ v : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E,
      ∀ k i, ∃ c : ℂ, T i (v k) = c • v k := by
  sorry

/-- **Simultaneous unitary diagonalisation** of a commuting family of Hermitian matrices. -/
theorem exists_unitary_simultaneous_diag {N : Type*} [Fintype N] [DecidableEq N] {ι : Type*}
    (A : ι → Matrix N N ℂ) (hHerm : ∀ i, (A i).IsHermitian)
    (hComm : ∀ i j, Commute (A i) (A j)) :
    ∃ U : Matrix N N ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      ∀ i, ∃ d : N → ℂ, star U * A i * U = diagonal d := by
  sorry

/-- The Seeley–DeWitt density is invariant under a unitary change of colour/spin frame. -/
theorem seeleyDeWittA2_unitary_conj {N : Type*} [Fintype N] [DecidableEq N] (U : Matrix N N ℂ)
    (hU' : U * star U = 1) (Ω : Fin 4 → Fin 4 → Matrix N N ℂ)
    (E : Matrix N N ℂ) :
    seeleyDeWittA2 (fun μ ν => star U * Ω μ ν * U) (star U * E * U) = seeleyDeWittA2 Ω E := by
  sorry

/-- A covariantly constant curvature has commuting components: if `D_ρ Ω_μν = 0` and
  `[D_ρ, D_σ] = ad Ω_ρσ`, then `[Ω_ρσ, Ω_μν] = 0`. -/
theorem covariantlyConstant_commute {N : Type*} [Fintype N] [DecidableEq N]
    (D : Fin 4 → Matrix N N ℂ →ₗ[ℂ] Matrix N N ℂ) (Ω : Fin 4 → Fin 4 → Matrix N N ℂ)
    (hCurv : ∀ μ ν x, D μ (D ν x) - D ν (D μ x) = Ω μ ν * x - x * Ω μ ν)
    (hConst : ∀ ρ μ ν, D ρ (Ω μ ν) = 0) (ρ σ μ ν : Fin 4) :
    Commute (Ω ρ σ) (Ω μ ν) := by
  sorry

/-- The Seeley–DeWitt density of a diagonal (Cartan) background, sector by sector. -/
theorem seeleyDeWittA2_diagonal {N : Type*} [Fintype N] [DecidableEq N]
    (f : Fin 4 → Fin 4 → N → ℂ) (eps : N → ℂ) :
    seeleyDeWittA2 (fun μ ν => diagonal (f μ ν)) (diagonal eps) =
      ∑ j, (1 / 12 * ∑ μ, ∑ ν, f μ ν j ^ 2 + 1 / 2 * eps j ^ 2) := by
  sorry

/-- **Reduction of a covariantly constant background to Cartan charge sectors.** If the
  curvature components are skew-Hermitian and commute with each other and with the Hermitian
  endomorphism `E`, one unitary frame diagonalises all of them, and the Seeley–DeWitt density
  equals that of the resulting diagonal (abelian, sector-by-sector) background. -/
theorem covariantlyConstant_cartan_reduction {N : Type*} [Fintype N] [DecidableEq N]
    (Ω : Fin 4 → Fin 4 → Matrix N N ℂ) (E : Matrix N N ℂ)
    (hSkew : ∀ μ ν, (Ω μ ν)ᴴ = -Ω μ ν) (hEHerm : E.IsHermitian)
    (hComm : ∀ μ ν ρ σ, Commute (Ω μ ν) (Ω ρ σ)) (hCommE : ∀ μ ν, Commute E (Ω μ ν)) :
    ∃ U : Matrix N N ℂ, star U * U = 1 ∧ U * star U = 1 ∧
      ∃ f : Fin 4 → Fin 4 → N → ℂ, ∃ eps : N → ℂ,
        (∀ μ ν, star U * Ω μ ν * U = diagonal (f μ ν)) ∧ star U * E * U = diagonal eps ∧
        seeleyDeWittA2 Ω E = seeleyDeWittA2 (fun μ ν => diagonal (f μ ν)) (diagonal eps) := by
  sorry

end CartanReduction

/-! ## Mode-by-mode form of the regularised action -/

/-- Eigenvalue of `Δ = -D² - E` on the torus mode `(n, m₃, m₄)` of one sector: Landau level `n`
  in the field `b`, free momenta `2πm/L` in the other plane, spin coupling `e`. -/
noncomputable def torusEigenvalue (b e L : ℝ) (x : ℕ × ℤ × ℤ) : ℝ :=
  (2 * x.1 + 1) * b + (2 * π * x.2.1 / L) ^ 2 + (2 * π * x.2.2 / L) ^ 2 - e

/-- Proper-time-regularised one-mode weight `-½ ∫_ε^T ds/s e^{-sλ}`. -/
noncomputable def modeWeight (lam ε T : ℝ) : ℝ :=
  -(1 / 2) * ∫ s in ε..T, s⁻¹ * Real.exp (-(s * lam))

/-- The heat-trace density of one sector is the sum of `e^{-sλ}` over all torus modes. -/
theorem hasSum_sector_modes (b e L s : ℝ) (hb : 0 < b) (hL : 0 < L) (hs : 0 < s) :
    HasSum (fun x : ℕ × ℤ × ℤ => Real.exp (-(s * torusEigenvalue b e L x)))
      (landauLevelSum b s * (L * circleHeatTrace L s) ^ 2 * Real.exp (s * e)) := by
  sorry

/-- The mode-sum heat trace as an explicit sum over sectors and torus modes, with weight
  `b/(2πL²)` per mode (the Landau degeneracy per area over the torus area). -/
theorem hasSum_modeHeatTrace {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L s : ℝ}
    (hL : 0 < L) (hs : 0 < s) :
    HasSum (fun x : ℕ × ℤ × ℤ =>
        ∑ j, b j / (2 * π * L ^ 2) * Real.exp (-(s * torusEigenvalue (b j) (e j) L x)))
      (modeHeatTrace b e L s) := by
  sorry

/-- **Sum–integral exchange.** The proper-time-regularised action of the mode sum is the sum over
  all torus modes (and sectors) of the per-mode weights `-½ ∫ ds/s e^{-sλ}`, weighted by the
  Landau degeneracy per area over the torus area. -/
theorem modeAction_eq_sum_modeWeights {k : ℕ} (b e : Fin k → ℝ) (hb : ∀ j, 0 < b j) {L Λ μ : ℝ}
    (hL : 0 < L) (hΛ : 0 < Λ) (hμ : 0 < μ) :
    HasSum (fun x : ℕ × ℤ × ℤ =>
        ∑ j, b j / (2 * π * L ^ 2) *
          modeWeight (torusEigenvalue (b j) (e j) L x) (1 / Λ ^ 2) (1 / μ ^ 2))
      (modeAction b e L Λ μ) := by
  sorry

/-- The per-mode weight is the regularised `½ log λ` of a bosonic Gaussian mode: relative to a
  reference eigenvalue `1`, `w(λ) - w(1) → ½ log λ` as the cut-offs are removed (Frullani). -/
theorem modeWeight_sub_tendsto (lam : ℝ) (hLam : 0 < lam) :
    Tendsto (fun p : ℝ × ℝ => modeWeight lam p.1 p.2 - modeWeight 1 p.1 p.2)
      ((𝓝[>] 0) ×ˢ atTop) (𝓝 (1 / 2 * Real.log lam)) := by
  sorry

end Coelestis.ParticlePhysics
