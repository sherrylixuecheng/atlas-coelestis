import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Coelestis.PhaseTransformations.RegularSolution

/-!
# PT-13 · Linear spinodal instability (proof)

Proofs of the statements in `CoelestisStatements/PhaseTransformations/SpinodalInstability.lean`,
under the same names. Catalogue id PT-13.

**Proof sketch.** Two `x`-derivatives of `cos(kx + φ)` multiply it by `−k²`, so on the mode
`u = A e^{Rt} cos(kx + φ)` the right-hand side `M ∂ₓ²(f''u − 2κ ∂ₓ²u)` equals
`−Mk²(f'' + 2κk²) u`, while `∂ₜu = R u`; the two agree for all `t, x` iff `R = R(k)` (evaluate at a
point where the mode is non-zero). Writing `q = k² ≥ 0`, `R = −2Mκ q² − M f'' q` is a downward
parabola in `q` with roots `0` and `−f''/(2κ)` and vertex at `q = −f''/(4κ)`, where it equals
`M f''²/(8κ)`; this gives the unstable band, the fastest mode and its uniqueness up to sign. For the
regular solution, `f''(c) = −2Ω + kT/(c(1 − c))` (PT-09) is negative iff `kT < 2Ω c(1 − c)`.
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

/-- Two derivatives of `b cos(k y + φ)` in `y`. -/
private lemma deriv_deriv_cos (b k φ : ℝ) :
    deriv (deriv fun y => b * cos (k * y + φ)) = fun y => -(b * k ^ 2) * cos (k * y + φ) := by
  have h1 : deriv (fun y => b * cos (k * y + φ)) = fun y => -(b * k) * sin (k * y + φ) := by
    funext y
    have := (((hasDerivAt_id y).const_mul k).add_const φ).cos.const_mul b
    simp only [id, mul_one] at this
    rw [this.deriv]; ring
  rw [h1]; funext y
  have := (((hasDerivAt_id y).const_mul k).add_const φ).sin.const_mul (-(b * k))
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

private lemma rhs_mode (M f2 κ A R k φ t : ℝ) :
    (fun x => M * deriv (deriv fun y => f2 * spinodalMode A R k φ t y -
        2 * κ * deriv (deriv (spinodalMode A R k φ t)) y) x) =
      fun x => spinodalGrowthRate M f2 κ k * spinodalMode A R k φ t x := by
  have hu : spinodalMode A R k φ t = fun y => (A * exp (R * t)) * cos (k * y + φ) := rfl
  have hin : (fun y => f2 * spinodalMode A R k φ t y -
      2 * κ * deriv (deriv (spinodalMode A R k φ t)) y) =
      fun y => ((f2 + 2 * κ * k ^ 2) * (A * exp (R * t))) * cos (k * y + φ) := by
    rw [hu, deriv_deriv_cos]; funext y; ring
  rw [hin, deriv_deriv_cos]; funext x
  simp only [spinodalGrowthRate, spinodalMode]; ring

/-- The Fourier mode with `R = R(k)` solves the linearized Cahn–Hilliard equation. -/
theorem spinodalMode_isLinearCahnHilliardSolution (M f2 κ A k φ : ℝ) :
    IsLinearCahnHilliardSolution M f2 κ (spinodalMode A (spinodalGrowthRate M f2 κ k) k φ) := by
  intro t x
  have h := congrFun (rhs_mode M f2 κ A (spinodalGrowthRate M f2 κ k) k φ t) x
  rw [h]
  have := (((hasDerivAt_id t).const_mul (spinodalGrowthRate M f2 κ k)).exp.const_mul A).mul_const
    (cos (k * x + φ))
  simp only [id, mul_one] at this
  exact this.congr_deriv (by simp only [spinodalMode]; ring)

/-- A Fourier mode that is not identically zero solves the linearized Cahn–Hilliard equation iff
its growth rate is `R(k) = −M k²(f'' + 2κk²)`: the dispersion relation. -/
theorem spinodalMode_isLinearCahnHilliardSolution_iff {M f2 κ A R k φ : ℝ}
    (hne : ∃ x, spinodalMode A R k φ 0 x ≠ 0) :
    IsLinearCahnHilliardSolution M f2 κ (spinodalMode A R k φ) ↔
      R = spinodalGrowthRate M f2 κ k := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hne
    have h0 := h 0 x
    have h1 := congrFun (rhs_mode M f2 κ A R k φ 0) x
    rw [h1] at h0
    have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul R).exp.const_mul A).mul_const (cos (k * x + φ))
    simp only [id, mul_one] at h2
    have heq := h0.unique h2
    simp only [spinodalMode] at heq hx
    have : (spinodalGrowthRate M f2 κ k - R) * (A * exp (R * 0) * cos (k * x + φ)) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hx
  · rintro rfl; exact spinodalMode_isLinearCahnHilliardSolution M f2 κ A k φ

/-- Positive growth rate: for `M, κ > 0`, `R(k) > 0` iff `k ≠ 0` and `k² < −f''/(2κ)`. -/
theorem spinodalGrowthRate_pos_iff {M f2 κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    0 < spinodalGrowthRate M f2 κ k ↔ k ≠ 0 ∧ k ^ 2 < -f2 / (2 * κ) := by
  unfold spinodalGrowthRate
  rw [lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    have hk : k ≠ 0 := by rintro rfl; simp at h
    refine ⟨hk, ?_⟩
    have hk2 : 0 < M * k ^ 2 := by positivity
    by_contra hc
    push Not at hc
    have : 0 ≤ f2 + 2 * κ * k ^ 2 := by nlinarith
    nlinarith
  · rintro ⟨hk, hlt⟩
    have hk2 : 0 < M * k ^ 2 := by positivity
    have : f2 + 2 * κ * k ^ 2 < 0 := by nlinarith
    nlinarith

/-- Spinodal criterion: for `M, κ > 0`, some Fourier mode grows iff `f'' < 0`. -/
theorem exists_spinodalGrowthRate_pos_iff {M f2 κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    (∃ k, 0 < spinodalGrowthRate M f2 κ k) ↔ f2 < 0 := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hk0, hlt⟩ := (spinodalGrowthRate_pos_iff hM hκ).mp hk
    have : 0 < k ^ 2 := by positivity
    have : 0 < -f2 / (2 * κ) := lt_trans this hlt
    have : 0 < -f2 := by
      have h2 : 0 < 2 * κ := by positivity
      exact (div_pos_iff_of_pos_right h2).mp this
    linarith
  · intro hf
    refine ⟨spinodalFastestWavenumber f2 κ, (spinodalGrowthRate_pos_iff hM hκ).mpr ⟨?_, ?_⟩⟩
    · unfold spinodalFastestWavenumber
      exact (Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))).ne'
    · unfold spinodalFastestWavenumber
      rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
      exact div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)

/-- Stability outside the spinodal: if `f'' ≥ 0` (and `M, κ ≥ 0`) no mode grows. -/
theorem spinodalGrowthRate_nonpos {M f2 κ : ℝ} (hM : 0 ≤ M) (hκ : 0 ≤ κ) (hf : 0 ≤ f2) (k : ℝ) :
    spinodalGrowthRate M f2 κ k ≤ 0 := by
  unfold spinodalGrowthRate
  have : 0 ≤ M * k ^ 2 * (f2 + 2 * κ * k ^ 2) := by positivity
  linarith

/-- The unstable band is `0 < |k| < k_c` with `k_c = √(−f''/(2κ))`. -/
theorem spinodalGrowthRate_pos_iff_abs_lt {M f2 κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    0 < spinodalGrowthRate M f2 κ k ↔ 0 < |k| ∧ |k| < spinodalCriticalWavenumber f2 κ := by
  rw [spinodalGrowthRate_pos_iff hM hκ, abs_pos, spinodalCriticalWavenumber,
    Real.lt_sqrt (abs_nonneg k), sq_abs]

/-- The growth rate vanishes at the critical wavenumber when `f'' ≤ 0`. -/
theorem spinodalGrowthRate_criticalWavenumber {M f2 κ : ℝ} (hκ : 0 < κ) (hf : f2 ≤ 0) :
    spinodalGrowthRate M f2 κ (spinodalCriticalWavenumber f2 κ) = 0 := by
  unfold spinodalGrowthRate spinodalCriticalWavenumber
  rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
  field_simp; ring

/-- Derivative of the dispersion relation: `R'(k) = −2Mk(f'' + 4κk²)`. -/
theorem hasDerivAt_spinodalGrowthRate (M f2 κ k : ℝ) :
    HasDerivAt (spinodalGrowthRate M f2 κ) (-2 * M * k * (f2 + 4 * κ * k ^ 2)) k := by
  have h : spinodalGrowthRate M f2 κ = fun k => -M * f2 * k ^ 2 + (-2 * M * κ) * k ^ 4 := by
    funext k; unfold spinodalGrowthRate; ring
  rw [h]
  have := ((hasDerivAt_pow 2 k).const_mul (-M * f2)).add ((hasDerivAt_pow 4 k).const_mul (-2 * M * κ))
  convert this using 1; push_cast; ring

/-- `k_m` is a stationary point of `R`. -/
theorem hasDerivAt_spinodalGrowthRate_fastest {M f2 κ : ℝ} (hκ : 0 < κ) (hf : f2 ≤ 0) :
    HasDerivAt (spinodalGrowthRate M f2 κ) 0 (spinodalFastestWavenumber f2 κ) := by
  convert hasDerivAt_spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) using 1
  unfold spinodalFastestWavenumber
  rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
  field_simp; ring

/-- Maximal growth rate `R(k_m) = M f''² / (8κ)`. -/
theorem spinodalGrowthRate_fastest {M f2 κ : ℝ} (hκ : 0 < κ) (hf : f2 ≤ 0) :
    spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) = M * f2 ^ 2 / (8 * κ) := by
  unfold spinodalGrowthRate spinodalFastestWavenumber
  rw [Real.sq_sqrt (div_nonneg (by linarith) (by positivity))]
  field_simp; ring

/-- Key identity: `R(k) = M f''²/(8κ) − 2Mκ (k² − k_m²)²` with `k_m² = −f''/(4κ)`. -/
private lemma growthRate_eq_vertex {M f2 κ : ℝ} (hκ : 0 < κ) (k : ℝ) :
    spinodalGrowthRate M f2 κ k =
      M * f2 ^ 2 / (8 * κ) - 2 * M * κ * (k ^ 2 + f2 / (4 * κ)) ^ 2 := by
  unfold spinodalGrowthRate; field_simp; ring

/-- `k_m` is the fastest-growing mode: `R(k) ≤ R(k_m)` for every wavenumber `k`. -/
theorem spinodalGrowthRate_le_fastest {M f2 κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) (hf : f2 ≤ 0)
    (k : ℝ) :
    spinodalGrowthRate M f2 κ k ≤ spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) := by
  rw [spinodalGrowthRate_fastest hκ hf, growthRate_eq_vertex hκ]
  have : 0 ≤ 2 * M * κ * (k ^ 2 + f2 / (4 * κ)) ^ 2 := by positivity
  linarith

/-- The maximum is attained only at `k = ±k_m` (for `M > 0`). -/
theorem spinodalGrowthRate_eq_fastest_iff {M f2 κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) (hf : f2 ≤ 0) :
    spinodalGrowthRate M f2 κ k = spinodalGrowthRate M f2 κ (spinodalFastestWavenumber f2 κ) ↔
      k = spinodalFastestWavenumber f2 κ ∨ k = -spinodalFastestWavenumber f2 κ := by
  have hkm : spinodalFastestWavenumber f2 κ ^ 2 = -f2 / (4 * κ) := by
    unfold spinodalFastestWavenumber
    exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  rw [spinodalGrowthRate_fastest hκ hf, growthRate_eq_vertex hκ, ← sq_eq_sq_iff_eq_or_eq_neg, hkm]
  have hMκ : 0 < 2 * M * κ := by positivity
  constructor
  · intro h
    have h1 : 2 * M * κ * (k ^ 2 + f2 / (4 * κ)) ^ 2 = 0 := by linarith
    have h2 := (mul_eq_zero.mp h1).resolve_left hMκ.ne'
    have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    rw [neg_div]; linarith
  · intro h
    rw [h, neg_div]; ring

/-- `k_m = k_c / √2`. -/
theorem spinodalFastestWavenumber_eq {f2 κ : ℝ} (hκ : 0 < κ) :
    spinodalFastestWavenumber f2 κ = spinodalCriticalWavenumber f2 κ / √2 := by
  unfold spinodalFastestWavenumber spinodalCriticalWavenumber
  rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; field_simp; ring

/-- Regular solution (PT-09): a homogeneous mixture of composition `c ∈ (0, 1)` has a growing
Fourier mode iff it lies inside the spinodal, `kT < 2Ω c(1 − c)`. Here `f''` is the second
derivative of `regularSolutionFreeEnergy Ω kT` at `c`. (PT-09 works per site; dividing `f''` by the
site volume to get Cahn's per-volume `f''` does not change its sign, so the criterion is unaffected.) -/
theorem regularSolution_exists_spinodalGrowthRate_pos_iff {M κ Ω kT c : ℝ} (hM : 0 < M)
    (hκ : 0 < κ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    (∃ k, 0 < spinodalGrowthRate M (deriv (deriv (regularSolutionFreeEnergy Ω kT)) c) κ k) ↔
      kT < 2 * Ω * (c * (1 - c)) := by
  rw [exists_spinodalGrowthRate_pos_iff hM hκ, deriv_deriv_regularSolutionFreeEnergy Ω kT hc]
  have hcc : 0 < c * (1 - c) := mul_pos hc.1 (by linarith [hc.2])
  rw [add_comm, ← lt_neg_iff_add_neg, neg_mul, neg_neg, div_lt_iff₀ hcc]

end Coelestis.PhaseTransformations
