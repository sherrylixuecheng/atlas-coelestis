import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import CoelestisStatements.PhaseTransformations.RegularSolution

/-!
# PT-13 · Linear spinodal instability (statement)

**Theory.** (Cahn 1961, "On spinodal decomposition".) Near a homogeneous composition `c₀`, a small
composition fluctuation `u = c − c₀` obeys the linearized Cahn–Hilliard equation
`∂ₜu = M ∇²(f'' u − 2κ ∇²u)`, with mobility `M`, curvature `f'' = f''(c₀)` of the free energy of
mixing per unit volume, and gradient-energy coefficient `κ` (the free-energy density contains
`κ |∇c|²`). A Fourier mode `u = A e^{R t} cos(k x + φ)` solves it exactly when the amplification
factor is
`R(k) = −M k² (f'' + 2κ k²)`.
Hence, for `M, κ > 0`:
* some mode grows (`R(k) > 0`) iff `f'' < 0`: the mixture is unstable to infinitesimal fluctuations
  exactly inside the spinodal; if `f'' ≥ 0` no mode grows;
* the unstable band is `0 < |k| < k_c` with `k_c = √(−f''/(2κ))`, where `R(k_c) = 0`;
* the fastest-growing mode is `k_m = √(−f''/(4κ)) = k_c/√2`: `R'(k_m) = 0`,
  `R(k) ≤ R(k_m) = M f''²/(8κ)` for every `k`, with equality only at `k = ±k_m`;
* for the regular solution of PT-09, a homogeneous mixture of composition `c ∈ (0, 1)` has a growing
  mode iff `kT < 2Ω c(1 − c)`, i.e. iff it lies between the two spinodal compositions.

**Setting.** Real numbers; one space dimension `x` (a plane wave `cos(k·r + φ)` in three dimensions
reduces to this along the wave vector, with `k = |k|`). The equation is encoded by the predicate
`IsLinearCahnHilliardSolution M f2 κ u`: for every `t, x`, `t ↦ u t x` has derivative
`M ∂ₓ²(f2 u − 2κ ∂ₓ²u)` at `t`, where `∂ₓ²` is Mathlib's `deriv (deriv ·)`. `f2` stands for `f''(c₀)`,
a real parameter. `M > 0`, `κ > 0`, `f2 < 0` (or `≤ 0`) are explicit hypotheses where used. The
regular-solution free energy and its second derivative are those of PT-09
(`regularSolutionFreeEnergy`, `deriv_deriv_regularSolutionFreeEnergy`). No library defines the
Cahn–Hilliard equation; FormalChem's Flory–Huggins spinodal is a thermodynamic (not kinetic)
statement, so nothing is reused from it.

**Not covered here.** The derivation of the linearized equation from the full nonlinear
Cahn–Hilliard equation (PT-12) and its linearization about `c₀`; that the Fourier modes span all
solutions (Fourier analysis, boundary conditions, superposition); concentration-dependent mobility,
elastic coherency strain and thermal noise (Cook); nonlinear coarsening and late-stage kinetics;
the statement that the long-time pattern is dominated by `k_m`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/SpinodalInstability.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real

/-- Growth rate of a Fourier mode of wavenumber `k` in the linearized Cahn–Hilliard equation:
`R(k) = −M k² (f'' + 2κ k²)`. -/
def spinodalGrowthRate (M f2 κ k : ℝ) : ℝ := -M * k ^ 2 * (f2 + 2 * κ * k ^ 2)

/-- Fourier mode `u(t, x) = A e^{R t} cos(k x + φ)`. -/
noncomputable def spinodalMode (A R k φ : ℝ) (t x : ℝ) : ℝ := A * exp (R * t) * cos (k * x + φ)

/-- `u` solves the one-dimensional linearized Cahn–Hilliard equation
`∂ₜu = M ∂ₓ²(f'' u − 2κ ∂ₓ²u)` at every time `t` and position `x`. -/
def IsLinearCahnHilliardSolution (M f2 κ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, HasDerivAt (fun s => u s x)
    (M * deriv (deriv fun y => f2 * u t y - 2 * κ * deriv (deriv (u t)) y) x) t

/-- Critical wavenumber `k_c = √(−f''/(2κ))`, the upper edge of the unstable band. -/
noncomputable def spinodalCriticalWavenumber (f2 κ : ℝ) : ℝ := √(-f2 / (2 * κ))

/-- Fastest-growing wavenumber `k_m = √(−f''/(4κ))`. -/
noncomputable def spinodalFastestWavenumber (f2 κ : ℝ) : ℝ := √(-f2 / (4 * κ))

/-- The Fourier mode with `R = R(k)` solves the linearized Cahn–Hilliard equation. -/
theorem spinodalMode_isLinearCahnHilliardSolution (M f2 κ A k φ : ℝ) :
    IsLinearCahnHilliardSolution M f2 κ (spinodalMode A (spinodalGrowthRate M f2 κ k) k φ) := by
  sorry

/-- A Fourier mode that is not identically zero solves the linearized Cahn–Hilliard equation iff
its growth rate is `R(k) = −M k²(f'' + 2κk²)`: the dispersion relation. -/
theorem spinodalMode_isLinearCahnHilliardSolution_iff {M f2 κ A R k φ : ℝ}
    (hne : ∃ x, spinodalMode A R k φ 0 x ≠ 0) :
    IsLinearCahnHilliardSolution M f2 κ (spinodalMode A R k φ) ↔
      R = spinodalGrowthRate M f2 κ k := by
  sorry

/-- Positive growth rate: for `M, κ > 0`, `R(k) > 0` iff `k ≠ 0` and `k² < −f''/(2κ)`. -/
theorem spinodalGrowthRate_pos_iff {M f2 κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    0 < spinodalGrowthRate M f2 κ k ↔ k ≠ 0 ∧ k ^ 2 < -f2 / (2 * κ) := by
  sorry

/-- Spinodal criterion: for `M, κ > 0`, some Fourier mode grows iff `f'' < 0`. -/
theorem exists_spinodalGrowthRate_pos_iff {M f2 κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    (∃ k, 0 < spinodalGrowthRate M f2 κ k) ↔ f2 < 0 := by
  sorry

/-- Stability outside the spinodal: if `f'' ≥ 0` (and `M, κ ≥ 0`) no mode grows. -/
theorem spinodalGrowthRate_nonpos {M f2 κ : ℝ} (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hf : 0 ≤ f2) (k : ℝ) :
    spinodalGrowthRate M f2 κ k ≤ 0 := by
  sorry

/-- The unstable band is `0 < |k| < k_c` with `k_c = √(−f''/(2κ))`. -/
theorem spinodalGrowthRate_pos_iff_abs_lt {M f2 κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    0 < spinodalGrowthRate M f2 κ k ↔ 0 < |k| ∧ |k| < spinodalCriticalWavenumber f2 κ := by
  sorry

/-- The growth rate vanishes at the critical wavenumber when `f'' ≤ 0`. -/
theorem spinodalGrowthRate_criticalWavenumber {M f2 κ : ℝ} (hκ : 0 < κ) (hf : f2 ≤ 0) :
    spinodalGrowthRate M f2 κ (spinodalCriticalWavenumber f2 κ) = 0 := by
  sorry

/-- Derivative of the dispersion relation: `R'(k) = −2Mk(f'' + 4κk²)`. -/
theorem hasDerivAt_spinodalGrowthRate (M f2 κ k : ℝ) :
    HasDerivAt (spinodalGrowthRate M f2 κ) (-2 * M * k * (f2 + 4 * κ * k ^ 2)) k := by
  sorry

/-- `k_m` is a stationary point of `R`. -/
theorem hasDerivAt_spinodalGrowthRate_fastest {M f2 κ : ℝ} (hκ : 0 < κ) (hf : f2 ≤ 0) :
    HasDerivAt (spinodalGrowthRate M f2 κ) 0 (spinodalFastestWavenumber f2 κ) := by
  sorry

/-- Maximal growth rate `R(k_m) = M f''² / (8κ)`. -/
theorem spinodalGrowthRate_fastest {M f2 κ : ℝ} (hκ : 0 < κ) (hf : f2 ≤ 0) :
    spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) = M * f2 ^ 2 / (8 * κ) := by
  sorry

/-- `k_m` is the fastest-growing mode: `R(k) ≤ R(k_m)` for every wavenumber `k`. -/
theorem spinodalGrowthRate_le_fastest {M f2 κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hf : f2 ≤ 0)
    (k : ℝ) :
    spinodalGrowthRate M f2 κ k ≤ spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) := by
  sorry

/-- The maximum is attained only at `k = ±k_m` (for `M > 0`). -/
theorem spinodalGrowthRate_eq_fastest_iff {M f2 κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) (hf : f2 ≤ 0) :
    spinodalGrowthRate M f2 κ k = spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) ↔
      k = spinodalFastestWavenumber f2 κ ∨ k = -spinodalFastestWavenumber f2 κ := by
  sorry

/-- `k_m = k_c / √2`. -/
theorem spinodalFastestWavenumber_eq {f2 κ : ℝ} (hκ : 0 < κ) :
    spinodalFastestWavenumber f2 κ = spinodalCriticalWavenumber f2 κ / √2 := by
  sorry

/-- Regular solution (PT-09): a homogeneous mixture of composition `c ∈ (0, 1)` has a growing
Fourier mode iff it lies inside the spinodal, `kT < 2Ω c(1 − c)`. Here `f''` is the second
derivative of `regularSolutionFreeEnergy Ω kT` at `c`. (PT-09 works per site; dividing `f''` by the
site volume to get Cahn's per-volume `f''` does not change its sign, so the criterion is unaffected.) -/
theorem regularSolution_exists_spinodalGrowthRate_pos_iff {M κ Ω kT c : ℝ} (hM : 0 < M)
    (hκ : 0 < κ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ k, 0 < spinodalGrowthRate M (deriv (deriv (regularSolutionFreeEnergy Ω kT)) c) κ k) ↔
      kT < 2 * Ω * (c * (1 - c)) := by
  sorry

end Coelestis.PhaseTransformations
