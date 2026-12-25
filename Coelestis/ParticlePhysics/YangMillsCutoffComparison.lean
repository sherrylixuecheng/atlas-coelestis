import Coelestis.ParticlePhysics.YangMillsModeGaussian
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

private lemma uIcc_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.uIcc a c) :
    0 < t := by
  rw [Set.mem_uIcc] at ht
  rcases ht with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hc h.1

private lemma kernel_intervalIntegrable {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntervalIntegrable (fun t : ℝ => t⁻¹ * Real.exp (-t)) volume a c := by
  refine ContinuousOn.intervalIntegrable ?_
  exact (continuousOn_inv₀.mono fun t ht => (uIcc_pos ha hc ht).ne').mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

private lemma inv_intervalIntegrable {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntervalIntegrable (fun t : ℝ => t⁻¹) volume a c :=
  (continuousOn_inv₀.mono fun _t ht => (uIcc_pos ha hc ht).ne').intervalIntegrable

/-- Substitution `t = sλ` in the per-mode proper-time integral. -/
private lemma modeWeight_eq_kernel (lam ε T : ℝ) (hLam : 0 < lam) :
    modeWeight lam ε T = -(1 / 2) * ∫ t in ε * lam..T * lam, t⁻¹ * Real.exp (-t) := by
  have h := intervalIntegral.integral_comp_mul_right (a := ε) (b := T)
    (fun t : ℝ => t⁻¹ * Real.exp (-t)) hLam.ne'
  have hEq : (∫ s in ε..T, s⁻¹ * Real.exp (-(s * lam))) =
      lam * ∫ s in ε..T, (s * lam)⁻¹ * Real.exp (-(s * lam)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_comm lam s⁻¹, mul_assoc s⁻¹,
      mul_inv_cancel₀ hLam.ne', mul_one]
  rw [modeWeight, hEq, h, smul_eq_mul, ← mul_assoc lam, mul_inv_cancel₀ hLam.ne', one_mul]

/-- **Quantitative per-mode Frullani bound at finite cut-offs.** For `λ > 0` and any proper-time
  cut-offs `ε, T > 0`, the regularised weight relative to the reference eigenvalue `1` differs
  from `½ log λ` by at most an ultraviolet term `½ ε |λ - 1|` and an infrared term
  `½ e^{-T m} |λ - 1| / m`, `m = min 1 λ`. -/
theorem modeWeight_sub_log_bound (lam ε T : ℝ) (hLam : 0 < lam) (hε : 0 < ε) (hT : 0 < T) :
    |modeWeight lam ε T - modeWeight 1 ε T - 1 / 2 * Real.log lam| ≤
      1 / 2 * (ε * |lam - 1|) +
        1 / 2 * (Real.exp (-(T * min 1 lam)) * |lam - 1| / min 1 lam) := by
  set f : ℝ → ℝ := fun t => t⁻¹ * Real.exp (-t) with hf
  have hm : 0 < min 1 lam := lt_min one_pos hLam
  have hεl : 0 < ε * lam := mul_pos hε hLam
  have hTl : 0 < T * lam := mul_pos hT hLam
  rw [modeWeight_eq_kernel lam ε T hLam, modeWeight_eq_kernel 1 ε T one_pos, mul_one, mul_one]
  -- split `∫_{ελ}^{Tλ} = ∫_{ελ}^{ε} + ∫_ε^T + ∫_T^{Tλ}`
  have hSplit : (∫ t in ε * lam..T * lam, f t) =
      (∫ t in ε * lam..ε, f t) + (∫ t in ε..T, f t) + ∫ t in T..T * lam, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (kernel_intervalIntegrable hεl hε)
      (kernel_intervalIntegrable hε hT),
      intervalIntegral.integral_add_adjacent_intervals (kernel_intervalIntegrable hεl hT)
      (kernel_intervalIntegrable hT hTl)]
  -- the ultraviolet piece: `∫_{ελ}^{ε} f = -log λ - U`
  set U : ℝ := ∫ t in ε * lam..ε, t⁻¹ * (1 - Real.exp (-t)) with hU
  have hUV : (∫ t in ε * lam..ε, f t) = -Real.log lam - U := by
    have hI : (∫ t in ε * lam..ε, f t) =
        (∫ t in ε * lam..ε, t⁻¹) - ∫ t in ε * lam..ε, t⁻¹ * (1 - Real.exp (-t)) := by
      rw [← intervalIntegral.integral_sub (inv_intervalIntegrable hεl hε)]
      · congr 1; funext t; simp only [hf]; ring
      · refine ContinuousOn.intervalIntegrable ?_
        exact (continuousOn_inv₀.mono fun t ht => (uIcc_pos hεl hε ht).ne').mul
          (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
    rw [hI, integral_inv_of_pos hεl hε, div_mul_cancel_left₀ hε.ne', Real.log_inv]
  have hUbound : |U| ≤ ε * |lam - 1| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε * lam) (b := ε) (C := 1)
      (f := fun t => t⁻¹ * (1 - Real.exp (-t))) (fun t ht => by
        have ht0 : 0 < t := by
          rw [Set.uIoc, Set.mem_Ioc] at ht
          exact lt_of_le_of_lt (le_min hεl.le hε.le) ht.1
        rw [Real.norm_eq_abs]
        have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
        have h2 : 0 ≤ 1 - Real.exp (-t) := by
          have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le); linarith
        rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le) h2)]
        calc t⁻¹ * (1 - Real.exp (-t)) ≤ t⁻¹ * t := by gcongr
          _ = 1 := inv_mul_cancel₀ ht0.ne')
    rw [Real.norm_eq_abs, one_mul] at h
    calc |U| ≤ |ε - ε * lam| := h
      _ = ε * |lam - 1| := by
        rw [show ε - ε * lam = ε * (1 - lam) by ring, abs_mul, abs_of_pos hε, abs_sub_comm]
  -- the infrared piece
  set V : ℝ := ∫ t in T..T * lam, f t with hV
  have hVbound : |V| ≤ Real.exp (-(T * min 1 lam)) * |lam - 1| / min 1 lam := by
    have hTm : 0 < T * min 1 lam := mul_pos hT hm
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T * lam)
      (C := (T * min 1 lam)⁻¹ * Real.exp (-(T * min 1 lam))) (f := f) (fun t ht => by
        have ht1 : T * min 1 lam < t := by
          rw [Set.uIoc, Set.mem_Ioc] at ht
          have : min T (T * lam) = T * min 1 lam := by
            rw [mul_min_of_nonneg _ _ hT.le, mul_one]
          rw [← this]; exact ht.1
        have ht0 : 0 < t := lt_trans hTm ht1
        rw [Real.norm_eq_abs, hf, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0.le)
          (Real.exp_pos _).le)]
        exact mul_le_mul (inv_anti₀ hTm ht1.le) (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (inv_nonneg.mpr hTm.le))
    rw [Real.norm_eq_abs] at h
    calc |V| ≤ (T * min 1 lam)⁻¹ * Real.exp (-(T * min 1 lam)) * |T * lam - T| := h
      _ = Real.exp (-(T * min 1 lam)) * |lam - 1| / min 1 lam := by
        rw [show T * lam - T = T * (lam - 1) by ring, abs_mul, abs_of_pos hT]
        field_simp
  have hKey : -(1 / 2) * (∫ t in ε * lam..T * lam, f t) - -(1 / 2) * (∫ t in ε..T, f t) -
      1 / 2 * Real.log lam = 1 / 2 * U - 1 / 2 * V := by
    rw [hSplit, hUV]; ring
  simp only [hf] at hKey
  rw [hKey]
  calc |1 / 2 * U - 1 / 2 * V| ≤ |1 / 2 * U| + |1 / 2 * V| := abs_sub _ _
    _ = 1 / 2 * |U| + 1 / 2 * |V| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    _ ≤ _ := by gcongr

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
  rw [gaussian_diagonal_neg_log lam hPos, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact modeWeight_sub_log_bound (lam i) ε T (hPos i) hε hT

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

private lemma int_mem_box {L K p : ℝ} (hL : 0 < L) (m : ℤ) (hp : p = 2 * Real.pi * m / L)
    (hpK : p ^ 2 ≤ K) :
    m ∈ Finset.Icc (-⌈L * Real.sqrt (max K 0) / (2 * Real.pi)⌉)
      ⌈L * Real.sqrt (max K 0) / (2 * Real.pi)⌉ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hAbs : |p| ≤ Real.sqrt (max K 0) :=
    Real.abs_le_sqrt (le_trans hpK (le_max_left _ _))
  have hm : |(m : ℝ)| ≤ L * Real.sqrt (max K 0) / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi]
    have : |p| = 2 * Real.pi * |(m : ℝ)| / L := by
      rw [hp, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
    rw [this, div_le_iff₀ hL] at hAbs
    linarith
  have hc := Int.le_ceil (L * Real.sqrt (max K 0) / (2 * Real.pi))
  have hmc : |m| ≤ ⌈L * Real.sqrt (max K 0) / (2 * Real.pi)⌉ := by
    have : ((|m| : ℤ) : ℝ) ≤ (⌈L * Real.sqrt (max K 0) / (2 * Real.pi)⌉ : ℝ) := by
      rw [Int.cast_abs]; exact le_trans hm hc
    exact_mod_cast this
  rw [Finset.mem_Icc]
  exact abs_le.mp hmc

/-- The eigenvalue cut-off set is exactly the set of modes with `λ ≤ Λ²`. -/
theorem mem_cutoffModes {b e L Λ : ℝ} (hb : 0 < b) (hL : 0 < L) (x : ℕ × ℤ × ℤ) :
    x ∈ cutoffModes b e L Λ ↔ torusEigenvalue b e L x ≤ Λ ^ 2 := by
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).2
  · intro hx
    refine Finset.mem_filter.mpr ⟨?_, hx⟩
    obtain ⟨n, m₃, m₄⟩ := x
    simp only [torusEigenvalue] at hx
    set p₃ : ℝ := 2 * Real.pi * m₃ / L
    set p₄ : ℝ := 2 * Real.pi * m₄ / L
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hp₃ : 0 ≤ p₃ ^ 2 := sq_nonneg _
    have hp₄ : 0 ≤ p₄ ^ 2 := sq_nonneg _
    have hLev : 0 < (2 * (n : ℝ) + 1) * b := by positivity
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      have h1 : (n : ℝ) ≤ (Λ ^ 2 + e) / (2 * b) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      exact_mod_cast le_trans h1 (Nat.le_ceil _)
    · exact int_mem_box hL m₃ rfl (by nlinarith)
    · exact int_mem_box hL m₄ rfl (by nlinarith)

/-- Single-sector proper-time-regularised action on the torus. -/
noncomputable def sectorModeAction (b e L Λ μ : ℝ) : ℝ :=
  modeAction (fun _ : Fin 1 => b) (fun _ => e) L Λ μ

/-- The heat sum `Σ_x e^{-sλ_x}` of one sector over all torus modes. -/
noncomputable def sectorHeatSum (b e L s : ℝ) : ℝ :=
  landauLevelSum b s * (L * circleHeatTrace L s) ^ 2 * Real.exp (s * e)

private lemma modeWeight_abs_le (lam ε T : ℝ) (hLam : 0 ≤ lam) (hε : 0 < ε) (hεT : ε ≤ T) :
    |modeWeight lam ε T| ≤ 1 / 2 * Real.log (T / ε) * Real.exp (-(ε * lam)) := by
  have hT : 0 < T := lt_of_lt_of_le hε hεT
  have hIcc : ∀ s ∈ Set.Icc ε T, 0 < s := fun s hs => lt_of_lt_of_le hε hs.1
  have hInt : IntervalIntegrable (fun s : ℝ => s⁻¹ * Real.exp (-(s * lam))) volume ε T := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuousOn_inv₀.mono fun t ht => (uIcc_pos hε hT ht).ne').mul
      (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).continuousOn
  have hNonneg : 0 ≤ ∫ s in ε..T, s⁻¹ * Real.exp (-(s * lam)) :=
    intervalIntegral.integral_nonneg hεT fun s hs =>
      mul_nonneg (inv_nonneg.mpr (hIcc s hs).le) (Real.exp_pos _).le
  have hLe : (∫ s in ε..T, s⁻¹ * Real.exp (-(s * lam))) ≤
      ∫ s in ε..T, s⁻¹ * Real.exp (-(ε * lam)) := by
    refine intervalIntegral.integral_mono_on hεT hInt ?_ fun s hs => ?_
    · exact (inv_intervalIntegrable hε hT).mul_const _
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (hIcc s hs).le)
      have := hs.1
      nlinarith
  rw [intervalIntegral.integral_mul_const, integral_inv_of_pos hε hT] at hLe
  rw [modeWeight, abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg hNonneg]
  linarith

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
  classical
  have hΛ : 0 < Λ := lt_of_lt_of_le hμ hμΛ
  set ε : ℝ := 1 / Λ ^ 2 with hεdef
  set T : ℝ := 1 / μ ^ 2 with hTdef
  have hε : 0 < ε := by positivity
  have hT : 0 < T := by positivity
  have hεT : ε ≤ T := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hμ.le hμΛ 2)
  set g : ℝ := b / (2 * Real.pi * L ^ 2) with hg
  have hg0 : 0 < g := by positivity
  set S := cutoffModes b e L Λ with hS
  set w : ℕ × ℤ × ℤ → ℝ := fun x => modeWeight (torusEigenvalue b e L x) ε T with hw
  have hPosAll : ∀ x, 0 < torusEigenvalue b e L x := by
    intro x
    obtain ⟨n, m₃, m₄⟩ := x
    simp only [torusEigenvalue]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [sq_nonneg (2 * Real.pi * m₃ / L), sq_nonneg (2 * Real.pi * m₄ / L)]
  -- the action as a sum over all modes
  have hHas : HasSum (fun x => g * w x) (sectorModeAction b e L Λ μ) := by
    have h := modeAction_eq_sum_modeWeights (fun _ : Fin 1 => b) (fun _ => e) (fun _ => hb) hL hΛ hμ
    simpa [sectorModeAction, Finset.univ_unique, Finset.sum_singleton, hg, hw, hεdef, hTdef]
      using h
  have hSplit := hHas.summable.sum_add_tsum_compl (s := S)
  rw [hHas.tsum_eq] at hSplit
  -- the modes above the cut-off
  set R : ℝ := ∑' x : ↑((S : Set (ℕ × ℤ × ℤ))ᶜ), g * w x with hR
  have hHeat := hasSum_sector_modes b e L ε hb hL hε
  have hRbound : |R| ≤ g * (1 / 2 * Real.log (T / ε) * sectorHeatSum b e L ε) := by
    have hSub : Summable fun x : ↑((S : Set (ℕ × ℤ × ℤ))ᶜ) =>
        g * (1 / 2 * Real.log (T / ε) * Real.exp (-(ε * torusEigenvalue b e L x))) :=
      ((hHeat.summable.subtype _).mul_left (1 / 2 * Real.log (T / ε))).mul_left g
    have h1 := tsum_of_norm_bounded (f := fun x : ↑((S : Set (ℕ × ℤ × ℤ))ᶜ) => g * w x)
      hSub.hasSum (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg0]
      exact mul_le_mul_of_nonneg_left
        (modeWeight_abs_le _ ε T (hPosAll x).le hε hεT) hg0.le)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [tsum_mul_left, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) hg0.le
    · have hle := hHeat.summable.tsum_subtype_le _ ((S : Set (ℕ × ℤ × ℤ))ᶜ)
        (fun _ => (Real.exp_pos _).le)
      rw [hHeat.tsum_eq] at hle
      simpa [sectorHeatSum] using hle
    · have : 1 ≤ T / ε := (one_le_div hε).mpr hεT
      have := Real.log_nonneg this
      positivity
  -- the modes below the cut-off: finite truncation bound
  have hTrunc := truncated_modeWeights_gaussian_bound
    (fun x : S => torusEigenvalue b e L x) (fun x => hPosAll x) ε T hε hT
  have hSumS : ∑ x ∈ S, g * w x = g * ∑ x : S, (modeWeight (torusEigenvalue b e L x) ε T -
      modeWeight 1 ε T) + g * (S.card * modeWeight 1 ε T) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ← Finset.sum_coe_sort S]
    simp only [hw]
    ring
  have hErrS : ∑ x : S, modeCutoffError (torusEigenvalue b e L x) ε T =
      ∑ x ∈ S, modeCutoffError (torusEigenvalue b e L x) ε T :=
    Finset.sum_coe_sort S (fun x => modeCutoffError (torusEigenvalue b e L x) ε T)
  rw [← hSplit, hSumS]
  rw [hErrS] at hTrunc
  set G : ℝ := -Real.log ((∫ y : S → ℝ, Real.exp (-(y ⬝ᵥ
      (diagonal (fun x : S => torusEigenvalue b e L x) *ᵥ y)) / (2 * 1))) /
    Real.sqrt ((2 * Real.pi) ^ Fintype.card S))
  have hEq : g * ∑ x : S, (modeWeight (torusEigenvalue b e L x) ε T - modeWeight 1 ε T) +
      g * (S.card * modeWeight 1 ε T) + R - g * (G + S.card * modeWeight 1 ε T) =
      g * (∑ x : S, (modeWeight (torusEigenvalue b e L x) ε T - modeWeight 1 ε T) - G) + R := by
    ring
  rw [hEq]
  calc |g * (∑ x : S, (modeWeight (torusEigenvalue b e L x) ε T - modeWeight 1 ε T) - G) + R|
      ≤ |g * (∑ x : S, (modeWeight (torusEigenvalue b e L x) ε T - modeWeight 1 ε T) - G)| +
          |R| := abs_add_le _ _
    _ ≤ g * ∑ x ∈ S, modeCutoffError (torusEigenvalue b e L x) ε T +
          g * (1 / 2 * Real.log (T / ε) * sectorHeatSum b e L ε) := by
        rw [abs_mul, abs_of_pos hg0]
        exact add_le_add (mul_le_mul_of_nonneg_left hTrunc hg0.le) hRbound
    _ = _ := by ring

/-! ## (3) Nielsen–Olesen modes -/

/-- Every torus eigenvalue is at least the lowest one, `b - e`. -/
theorem torusEigenvalue_ge {b e L : ℝ} (hb : 0 ≤ b) (x : ℕ × ℤ × ℤ) :
    b - e ≤ torusEigenvalue b e L x := by
  obtain ⟨n, m₃, m₄⟩ := x
  simp only [torusEigenvalue]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [sq_nonneg (2 * Real.pi * m₃ / L), sq_nonneg (2 * Real.pi * m₄ / L)]

/-- The lowest mode `(0, 0, 0)` has eigenvalue `b - e`. -/
theorem torusEigenvalue_lowest (b e L : ℝ) : torusEigenvalue b e L (0, 0, 0) = b - e := by
  simp [torusEigenvalue]

/-- **No Nielsen–Olesen mode iff `e < b`.** All torus modes of a sector are positive exactly when
  the spin coupling is below the lowest Landau level. -/
theorem allModes_pos_iff {b e L : ℝ} (hb : 0 ≤ b) :
    (∀ x, 0 < torusEigenvalue b e L x) ↔ e < b := by
  constructor
  · intro h
    have := h (0, 0, 0)
    rw [torusEigenvalue_lowest] at this
    linarith
  · intro h x
    linarith [torusEigenvalue_ge (L := L) (e := e) hb x]

/-- **The Nielsen–Olesen modes form an explicit finite set**: `{x | λ_x ≤ 0}` is the
  eigenvalue cut-off set at `Λ = 0`. -/
theorem nielsenOlesen_modes_finite {b e L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    {x | torusEigenvalue b e L x ≤ 0} = ↑(cutoffModes b e L 0) := by
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_cutoffModes hb hL]
  norm_num

/-- **Gluon spin coupling.** For the gluon sector the spin term is `e = 2b`, so the lowest mode
  has `λ = -b < 0`: Nielsen–Olesen modes are present for every field `b > 0`. -/
theorem gluon_nielsenOlesen_mode {b L : ℝ} (hb : 0 < b) :
    torusEigenvalue b (2 * b) L (0, 0, 0) = -b ∧ torusEigenvalue b (2 * b) L (0, 0, 0) < 0 := by
  rw [torusEigenvalue_lowest]
  constructor
  · ring
  · linarith

/-- **A non-positive mode has no Gaussian integral.** For `λ ≤ 0` the mode integrand
  `e^{-λy²/2}` is not integrable on `ℝ`. -/
theorem gaussian_not_integrable_of_nonpos {lam : ℝ} (hLam : lam ≤ 0) :
    ¬ Integrable (fun y : ℝ => Real.exp (-(lam * y ^ 2) / 2)) := by
  intro hInt
  have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) := by
    refine hInt.mono' (aestronglyMeasurable_const) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_one]
    rw [Real.one_le_exp_iff]
    have : 0 ≤ -(lam * y ^ 2) := by nlinarith [sq_nonneg y]
    linarith
  rw [integrable_const_iff] at hOne
  simp only [one_ne_zero, false_or] at hOne
  have h := hOne.measure_univ_lt_top
  rw [Real.volume_univ] at h
  exact lt_irrefl _ h

/-- **The proper-time weight of a non-positive mode diverges in the infrared**: for `λ ≤ 0` the
  weight `-½ ∫_ε^T ds/s e^{-sλ}` tends to `-∞` as `T → ∞`. -/
theorem modeWeight_tendsto_atBot_of_nonpos {lam ε : ℝ} (hLam : lam ≤ 0) (hε : 0 < ε) :
    Tendsto (fun T => modeWeight lam ε T) atTop atBot := by
  have hLe : ∀ T, ε ≤ T → modeWeight lam ε T ≤ -(1 / 2) * Real.log (T / ε) := by
    intro T hεT
    have hT : 0 < T := lt_of_lt_of_le hε hεT
    have hInt : IntervalIntegrable (fun s : ℝ => s⁻¹ * Real.exp (-(s * lam))) volume ε T := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (continuousOn_inv₀.mono fun t ht => (uIcc_pos hε hT ht).ne').mul
        (Real.continuous_exp.comp ((continuous_id.mul continuous_const).neg)).continuousOn
    have hMono : (∫ s in ε..T, s⁻¹) ≤ ∫ s in ε..T, s⁻¹ * Real.exp (-(s * lam)) := by
      refine intervalIntegral.integral_mono_on hεT (inv_intervalIntegrable hε hT) hInt
        fun s hs => ?_
      have hs0 : 0 < s := lt_of_lt_of_le hε hs.1
      have h1 : 1 ≤ Real.exp (-(s * lam)) := Real.one_le_exp_iff.mpr (by nlinarith)
      calc s⁻¹ = s⁻¹ * 1 := (mul_one _).symm
        _ ≤ s⁻¹ * Real.exp (-(s * lam)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs0.le)
    rw [integral_inv_of_pos hε hT] at hMono
    rw [modeWeight]
    linarith
  have hLog : Tendsto (fun T => -(1 / 2) * Real.log (T / ε)) atTop atBot := by
    have h := Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hε)
    exact h.const_mul_atTop_of_neg (by norm_num)
  refine tendsto_atBot_mono' atTop ?_ hLog
  filter_upwards [eventually_ge_atTop ε] with T hT
  exact hLe T hT

/-- **Complex Gaussian of a mode.** For `Re z > 0`,
  `∫ e^{-z y²/2} dy = √(2π) e^{-½ log z}` (principal branch), so the analytically continued
  per-mode weight is `½ log z`. -/
theorem complex_gaussian_mode {z : ℂ} (hz : 0 < z.re) :
    ∫ y : ℝ, Complex.exp (-(z / 2) * (y : ℂ) ^ 2) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(1 / 2) * Complex.log z) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hre : 0 < (z / 2).re := by simpa using hz
  rw [integral_gaussian_complex hre]
  have hDiv : (Real.pi : ℂ) / (z / 2) = ((2 * Real.pi : ℝ) : ℂ) * z⁻¹ := by
    push_cast; field_simp
  have hArg : z.arg ≠ Real.pi := by
    intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  have hLog : Complex.log ((Real.pi : ℂ) / (z / 2)) = Real.log (2 * Real.pi) - Complex.log z := by
    rw [hDiv, Complex.log_ofReal_mul (by positivity) (inv_ne_zero hz0), Complex.log_inv z hArg]
    ring
  have hne : (Real.pi : ℂ) / (z / 2) ≠ 0 := by
    rw [hDiv]; exact mul_ne_zero (by exact_mod_cast (by positivity : (0:ℝ) < 2 * Real.pi).ne')
      (inv_ne_zero hz0)
  rw [Complex.cpow_def_of_ne_zero hne, hLog]
  have hSqrt : (Real.sqrt (2 * Real.pi) : ℂ) = Complex.exp (Real.log (2 * Real.pi) * (1 / 2)) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  rw [hSqrt, ← Complex.exp_add]
  congr 1
  ring

/-- **Boundary value at a Nielsen–Olesen mode.** For `λ < 0` the continued weight `½ log z`
  tends, as `z → λ` from the closed upper half-plane, to `½ log |λ| + iπ/2`: its real part is the
  Frullani weight of `|λ|`, and the imaginary part `π/2` per mode is the instability. -/
theorem nielsenOlesen_boundary_value {lam : ℝ} (hLam : lam < 0) :
    Tendsto (fun z : ℂ => 1 / 2 * Complex.log z) (𝓝[{z : ℂ | 0 ≤ z.im}] (lam : ℂ))
      (𝓝 (1 / 2 * Real.log |lam| + Real.pi / 2 * Complex.I)) := by
  have h := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := (lam : ℂ)) (by simpa using hLam) (by simp)
  have h2 := h.const_mul (1 / 2 : ℂ)
  convert h2 using 2
  rw [Complex.norm_real, Real.norm_eq_abs]
  ring

/-- **Imaginary part of a truncated sector.** For a finite set of modes with nonzero eigenvalues,
  the continued truncated action `Σ ½ log(λ_x + iη)` tends, as `η → 0⁺`, to
  `Σ ½ log |λ_x| + (π/2)·#{x : λ_x < 0} · i`. -/
theorem truncated_imaginary_part {ι : Type*} (S : Finset ι) (lam : ι → ℝ)
    (hNe : ∀ x ∈ S, lam x ≠ 0) :
    Tendsto (fun η : ℝ => ∑ x ∈ S, 1 / 2 * Complex.log ((lam x : ℂ) + η * Complex.I))
      (𝓝[>] 0)
      (𝓝 (((∑ x ∈ S, 1 / 2 * Real.log |lam x| : ℝ) : ℂ) +
        Real.pi / 2 * ((S.filter fun x => lam x < 0).card : ℂ) * Complex.I)) := by
  classical
  have hTerm : ∀ x ∈ S, Tendsto (fun η : ℝ => 1 / 2 * Complex.log ((lam x : ℂ) + η * Complex.I))
      (𝓝[>] 0) (𝓝 (1 / 2 * Real.log |lam x| +
        if lam x < 0 then Real.pi / 2 * Complex.I else 0)) := by
    intro x hx
    have hPath : Tendsto (fun η : ℝ => (lam x : ℂ) + η * Complex.I) (𝓝[>] 0) (𝓝 (lam x : ℂ)) := by
      have : Continuous fun η : ℝ => (lam x : ℂ) + η * Complex.I := by fun_prop
      have h0 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h0
    rcases lt_or_gt_of_ne (hNe x hx) with hNeg | hPos
    · have hIn : Tendsto (fun η : ℝ => (lam x : ℂ) + η * Complex.I) (𝓝[>] 0)
          (𝓝[{z : ℂ | 0 ≤ z.im}] (lam x : ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hPath, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with η hη
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_zero, zero_add, mul_one]
        simp only [Set.mem_Ioi] at hη
        linarith
      rw [if_pos hNeg]
      exact (nielsenOlesen_boundary_value hNeg).comp hIn
    · rw [if_neg (not_lt.mpr hPos.le), add_zero]
      have hC : ContinuousAt Complex.log (lam x : ℂ) :=
        continuousAt_clog (Complex.ofReal_mem_slitPlane.mpr hPos)
      have h := (hC.tendsto.comp hPath).const_mul (1 / 2 : ℂ)
      rw [abs_of_pos hPos, Complex.ofReal_log hPos.le]
      exact h
  have hSum := tendsto_finsetSum S hTerm
  convert hSum using 2
  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end Coelestis.ParticlePhysics
