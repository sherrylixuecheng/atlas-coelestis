import CoelestisStatements.ParticlePhysics.YangMillsModeGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option autoImplicit false

/-!
# PP-13: eigenvalue versus proper-time cut-off at finite cut-off, and Nielsen–Olesen modes

Seventh step of the PP-13 derivation chain. It compares the two regularisations of the one-loop
action directly at finite cut-off, and characterises the non-positive (Nielsen–Olesen) modes.

* **Per-mode comparison.** For `λ > 0` and cut-offs `ε, T > 0` the proper-time weight
  `w(λ) = -½ ∫_ε^T ds/s e^{-sλ}` satisfies
  `|w(λ) - w(1) - ½ log λ| ≤ ½ ε |λ - 1| + ½ e^{-T m} |λ - 1| / m`, `m = min 1 λ`
  (`modeWeight_sub_log_bound`): a quantitative Frullani identity, with an explicit ultraviolet
  and infrared error at every finite cut-off.
* **Finite truncations.** Summed over a finite set of positive modes, the proper-time action
  and `-log` of the normalised Gaussian integral over the same modes differ by at most the sum of
  the per-mode errors (`truncated_modeWeights_gaussian_bound`).
* **Sharp eigenvalue cut-off on the torus.** The modes of one sector with `λ ≤ Λ²` form an explicit
  finite set (`cutoffModes`, `mem_cutoffModes`). For a sector without Nielsen–Olesen modes
  (`e < b`) and `0 < μ ≤ Λ`, the proper-time action `Γ_PT(Λ, μ)` equals
  `g·(-log Z_{λ ≤ Λ²} + #{λ ≤ Λ²}·w(1))` up to an explicit error: the per-mode errors below the
  cut-off plus `½ log(Λ²/μ²)` times the heat sum at `s = 1/Λ²`, which bounds every mode above
  the cut-off (`sector_eigenvalueCutoff_comparison`). Here `g = b/(2πL²)` is the Landau
  degeneracy per mode and `Z_{λ ≤ Λ²}` the Gaussian integral over the modes below the cut-off.
* **Nielsen–Olesen modes.** Every torus eigenvalue is at least `b - e` (`torusEigenvalue_ge`,
  attained by the lowest mode, `torusEigenvalue_lowest`), so all modes are positive iff `e < b`
  (`allModes_pos_iff`); the non-positive modes form an explicit finite set
  (`nielsenOlesen_modes_finite`); the gluon spin coupling `e = 2b` always has one, with
  `λ = -b` (`gluon_nielsenOlesen_mode`). A non-positive mode has no Gaussian integral
  (`gaussian_not_integrable_of_nonpos`) and its proper-time weight diverges to `-∞` as the
  infrared cut-off is removed (`modeWeight_tendsto_atBot_of_nonpos`). For `Re z > 0` the complex
  Gaussian is `√(2π) e^{-½ log z}` (`complex_gaussian_mode`), so the continued weight is
  `½ log z`; at `λ < 0` its boundary value from the upper half-plane is `½ log|λ| + iπ/2`
  (`nielsenOlesen_boundary_value`), and a finite truncation acquires the imaginary part
  `(π/2)·#{λ < 0}` (`truncated_imaginary_part`).

Setting: one abelian sector on the flux-quantised Landau plane times a square torus of side `L`,
natural units, eigenvalues `(2n+1)b + (2πm₃/L)² + (2πm₄/L)² - e`. Not covered: the large-`Λ`
asymptotics of the sharp eigenvalue cut-off (lattice-point counting on the torus), so the error
bound here is explicit but of the size of the power divergences; a comparison that includes
Nielsen–Olesen modes, which have no real Gaussian integral; the choice of the upper-half-plane
continuation (the sign of the imaginary part) is a prescription, not derived.
-/

namespace Coelestis.ParticlePhysics

open Matrix Filter Topology MeasureTheory

/-! ## (1) Per-mode comparison at finite cut-offs -/

/-- **Quantitative per-mode Frullani bound at finite cut-offs.** For `λ > 0` and any proper-time
  cut-offs `ε, T > 0`, the regularised weight relative to the reference eigenvalue `1` differs
  from `½ log λ` by at most an ultraviolet term `½ ε |λ - 1|` and an infrared term
  `½ e^{-T m} |λ - 1| / m`, `m = min 1 λ`. -/
theorem modeWeight_sub_log_bound (lam ε T : ℝ) (hLam : 0 < lam) (hε : 0 < ε) (hT : 0 < T) :
    |modeWeight lam ε T - modeWeight 1 ε T - 1 / 2 * Real.log lam| ≤
      1 / 2 * (ε * |lam - 1|) +
        1 / 2 * (Real.exp (-(T * min 1 lam)) * |lam - 1| / min 1 lam) := by
  sorry

/-- Per-mode error bound used below. -/
noncomputable def modeCutoffError (lam ε T : ℝ) : ℝ :=
  1 / 2 * (ε * |lam - 1|) + 1 / 2 * (Real.exp (-(T * min 1 lam)) * |lam - 1| / min 1 lam)

/-- **Finite truncation, finite cut-offs.** For finitely many positive modes, the
  proper-time-regularised action (relative to the reference eigenvalue `1`) and `-log` of the
  normalised Gaussian integral over those modes differ by at most the sum of the per-mode
  errors, at every `ε, T > 0`. -/
theorem truncated_modeWeights_gaussian_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (hPos : ∀ i, 0 < lam i) (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T) :
    |∑ i, (modeWeight (lam i) ε T - modeWeight 1 ε T) -
        -Real.log ((∫ x : ι → ℝ, Real.exp (-(x ⬝ᵥ (diagonal lam *ᵥ x)) / (2 * 1))) /
          Real.sqrt ((2 * Real.pi) ^ Fintype.card ι))| ≤
      ∑ i, modeCutoffError (lam i) ε T := by
  sorry

/-! ## (2) The eigenvalue cut-off on the torus -/

/-- Modes `(n, m₃, m₄)` of one sector with eigenvalue at most `Λ²` (the sharp eigenvalue
  cut-off), as an explicit finite set: a box large enough to contain them, filtered. -/
noncomputable def cutoffModes (b e L Λ : ℝ) : Finset (ℕ × ℤ × ℤ) :=
  ((Finset.range (⌈(Λ ^ 2 + e) / (2 * b)⌉₊ + 1)) ×ˢ
      (Finset.Icc (-⌈L * Real.sqrt (max (Λ ^ 2 + e) 0) / (2 * Real.pi)⌉)
          ⌈L * Real.sqrt (max (Λ ^ 2 + e) 0) / (2 * Real.pi)⌉ ×ˢ
        Finset.Icc (-⌈L * Real.sqrt (max (Λ ^ 2 + e) 0) / (2 * Real.pi)⌉)
          ⌈L * Real.sqrt (max (Λ ^ 2 + e) 0) / (2 * Real.pi)⌉)).filter
    fun x => torusEigenvalue b e L x ≤ Λ ^ 2

/-- The eigenvalue cut-off set is exactly the set of modes with `λ ≤ Λ²`. -/
theorem mem_cutoffModes {b e L Λ : ℝ} (hb : 0 < b) (hL : 0 < L) (x : ℕ × ℤ × ℤ) :
    x ∈ cutoffModes b e L Λ ↔ torusEigenvalue b e L x ≤ Λ ^ 2 := by
  sorry

/-- Single-sector proper-time-regularised action on the torus. -/
noncomputable def sectorModeAction (b e L Λ μ : ℝ) : ℝ :=
  modeAction (fun _ : Fin 1 => b) (fun _ => e) L Λ μ

/-- The heat sum `Σ_x e^{-sλ_x}` of one sector over all torus modes. -/
noncomputable def sectorHeatSum (b e L s : ℝ) : ℝ :=
  landauLevelSum b s * (L * circleHeatTrace L s) ^ 2 * Real.exp (s * e)

/-- **Direct comparison of the eigenvalue and proper-time cut-offs at finite cut-off.** For one
  sector with no Nielsen–Olesen mode (`e < b`), cut-offs `0 < μ ≤ Λ` and `ε = 1/Λ², T = 1/μ²`, the
  proper-time-regularised action equals, up to an explicit error, the Landau degeneracy `g`
  times the sharp eigenvalue cut-off action `-log Z_{λ ≤ Λ²}` of the Gaussian over the modes
  below the cut-off, plus the mode-counting term `#{λ ≤ Λ²} · w(1)`. The error is the sum of the
  per-mode errors below the cut-off plus `½ log(Λ²/μ²)` times the heat sum at `s = ε`, which
  bounds all modes above the cut-off. -/
theorem sector_eigenvalueCutoff_comparison {b e L Λ μ : ℝ} (hb : 0 < b) (heb : e < b)
    (hL : 0 < L) (hμ : 0 < μ) (hμΛ : μ ≤ Λ) :
    |sectorModeAction b e L Λ μ - b / (2 * Real.pi * L ^ 2) *
        (-Real.log ((∫ y : cutoffModes b e L Λ → ℝ, Real.exp (-(y ⬝ᵥ
            (diagonal (fun x : cutoffModes b e L Λ => torusEigenvalue b e L x) *ᵥ y)) / (2 * 1))) /
          Real.sqrt ((2 * Real.pi) ^ Fintype.card (cutoffModes b e L Λ))) +
        (cutoffModes b e L Λ).card * modeWeight 1 (1 / Λ ^ 2) (1 / μ ^ 2))| ≤
      b / (2 * Real.pi * L ^ 2) *
        (∑ x ∈ cutoffModes b e L Λ, modeCutoffError (torusEigenvalue b e L x) (1 / Λ ^ 2)
            (1 / μ ^ 2) +
          1 / 2 * Real.log ((1 / μ ^ 2) / (1 / Λ ^ 2)) * sectorHeatSum b e L (1 / Λ ^ 2)) := by
  sorry

/-! ## (3) Nielsen–Olesen modes -/

/-- Every torus eigenvalue is at least the lowest one, `b - e`. -/
theorem torusEigenvalue_ge {b e L : ℝ} (hb : 0 ≤ b) (x : ℕ × ℤ × ℤ) :
    b - e ≤ torusEigenvalue b e L x := by
  sorry

/-- The lowest mode `(0, 0, 0)` has eigenvalue `b - e`. -/
theorem torusEigenvalue_lowest (b e L : ℝ) : torusEigenvalue b e L (0, 0, 0) = b - e := by
  sorry

/-- **No Nielsen–Olesen mode iff `e < b`.** All torus modes of a sector are positive exactly when
  the spin coupling is below the lowest Landau level. -/
theorem allModes_pos_iff {b e L : ℝ} (hb : 0 ≤ b) :
    (∀ x, 0 < torusEigenvalue b e L x) ↔ e < b := by
  sorry

/-- **The Nielsen–Olesen modes form an explicit finite set**: `{x | λ_x ≤ 0}` is the
  eigenvalue cut-off set at `Λ = 0`. -/
theorem nielsenOlesen_modes_finite {b e L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    {x | torusEigenvalue b e L x ≤ 0} = ↑(cutoffModes b e L 0) := by
  sorry

/-- **Gluon spin coupling.** For the gluon sector the spin term is `e = 2b`, so the lowest mode
  has `λ = -b < 0`: Nielsen–Olesen modes are present for every field `b > 0`. -/
theorem gluon_nielsenOlesen_mode {b L : ℝ} (hb : 0 < b) :
    torusEigenvalue b (2 * b) L (0, 0, 0) = -b ∧ torusEigenvalue b (2 * b) L (0, 0, 0) < 0 := by
  sorry

/-- **A non-positive mode has no Gaussian integral.** For `λ ≤ 0` the mode integrand
  `e^{-λy²/2}` is not integrable on `ℝ`. -/
theorem gaussian_not_integrable_of_nonpos {lam : ℝ} (hLam : lam ≤ 0) :
    ¬ Integrable (fun y : ℝ => Real.exp (-(lam * y ^ 2) / 2)) := by
  sorry

/-- **The proper-time weight of a non-positive mode diverges in the infrared**: for `λ ≤ 0` the
  weight `-½ ∫_ε^T ds/s e^{-sλ}` tends to `-∞` as `T → ∞`. -/
theorem modeWeight_tendsto_atBot_of_nonpos {lam ε : ℝ} (hLam : lam ≤ 0) (hε : 0 < ε) :
    Tendsto (fun T => modeWeight lam ε T) atTop atBot := by
  sorry

/-- **Complex Gaussian of a mode.** For `Re z > 0`,
  `∫ e^{-z y²/2} dy = √(2π) e^{-½ log z}` (principal branch), so the analytically continued
  per-mode weight is `½ log z`. -/
theorem complex_gaussian_mode {z : ℂ} (hz : 0 < z.re) :
    ∫ y : ℝ, Complex.exp (-(z / 2) * (y : ℂ) ^ 2) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(1 / 2) * Complex.log z) := by
  sorry

/-- **Boundary value at a Nielsen–Olesen mode.** For `λ < 0` the continued weight `½ log z`
  tends, as `z → λ` from the closed upper half-plane, to `½ log |λ| + iπ/2`: its real part is the
  Frullani weight of `|λ|`, and the imaginary part `π/2` per mode is the instability. -/
theorem nielsenOlesen_boundary_value {lam : ℝ} (hLam : lam < 0) :
    Tendsto (fun z : ℂ => 1 / 2 * Complex.log z) (𝓝[{z : ℂ | 0 ≤ z.im}] (lam : ℂ))
      (𝓝 (1 / 2 * Real.log |lam| + Real.pi / 2 * Complex.I)) := by
  sorry

/-- **Imaginary part of a truncated sector.** For a finite set of modes with nonzero eigenvalues,
  the continued truncated action `Σ ½ log(λ_x + iη)` tends, as `η → 0⁺`, to
  `Σ ½ log |λ_x| + (π/2)·#{x : λ_x < 0} · i`. -/
theorem truncated_imaginary_part {ι : Type*} (S : Finset ι) (lam : ι → ℝ)
    (hNe : ∀ x ∈ S, lam x ≠ 0) :
    Tendsto (fun η : ℝ => ∑ x ∈ S, 1 / 2 * Complex.log ((lam x : ℂ) + η * Complex.I))
      (𝓝[>] 0)
      (𝓝 (((∑ x ∈ S, 1 / 2 * Real.log |lam x| : ℝ) : ℂ) +
        Real.pi / 2 * ((S.filter fun x => lam x < 0).card : ℂ) * Complex.I)) := by
  sorry

end Coelestis.ParticlePhysics
