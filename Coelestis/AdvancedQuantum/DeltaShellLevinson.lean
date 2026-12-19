import Mathlib
import Coelestis.AdvancedQuantum.DeltaShellBoundThreshold

/-!
# QA-07 · Levinson phase for the attractive radial delta shell

The Dirichlet half-line regular solution with an attractive derivative jump
has dimensionless momentum t = k a and strength b = g a. Matching its value
and derivative gives the exterior sine and cosine coefficients. Their upper
half-plane direction is a continuous phase on t > 0. The phase tends to zero
at high energy, and at threshold to zero, π/2 or π, according to the bound
rate and zero-energy resonance count. This is the single-shell s-wave model.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology Classical

namespace Coelestis.AdvancedQuantum

noncomputable def deltaShellPhaseX (b t : ℝ) : ℝ := 1 - b * Real.sinc (2 * t)

noncomputable def deltaShellPhaseY (b t : ℝ) : ℝ := b * t * Real.sinc t ^ 2

noncomputable def deltaShellPhaseAngle (x y : ℝ) : ℝ :=
  Real.arccos (x / Real.sqrt (x ^ 2 + y ^ 2))

noncomputable def deltaShellPhase (b t : ℝ) : ℝ :=
  deltaShellPhaseAngle (deltaShellPhaseX b t) (deltaShellPhaseY b t)

/-- Matching the exterior sine and cosine basis at the shell fixes both coefficients. -/
theorem delta_shell_positive_matching (b t x y : ℝ) (ht : 0 < t) :
    (x * Real.sin t + y * Real.cos t = Real.sin t ∧
      x * Real.cos t - y * Real.sin t = Real.cos t - (b / t) * Real.sin t) ↔
    x = deltaShellPhaseX b t ∧ y = deltaShellPhaseY b t := by
  have hx : deltaShellPhaseX b t = 1 - b / t * Real.sin t * Real.cos t := by
    rw [deltaShellPhaseX, Real.sinc_of_ne_zero (by positivity : 0 < 2 * t).ne',
      Real.sin_two_mul]
    field_simp [ht.ne'] <;> ring
  have hy : deltaShellPhaseY b t = b / t * Real.sin t ^ 2 := by
    rw [deltaShellPhaseY, Real.sinc_of_ne_zero ht.ne']
    field_simp [ht.ne'] <;> ring
  rw [hx, hy]
  have hu := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨hv, hd⟩
    constructor
    · linear_combination Real.sin t * hv + Real.cos t * hd + (1 - x) * hu
    · linear_combination Real.cos t * hv - Real.sin t * hd - y * hu
  · rintro ⟨rfl, rfl⟩
    constructor
    · ring
    · linear_combination - (b / t * Real.sin t) * hu

private theorem phase_angle_tendsto {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    {X Y : ℝ} (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y))
    (h : 0 < X ^ 2 + Y ^ 2) :
    Tendsto (fun t => deltaShellPhaseAngle (x t) (y t)) l
      (𝓝 (deltaShellPhaseAngle X Y)) :=
  (Real.continuous_arccos.tendsto _).comp
    (hx.div ((Real.continuous_sqrt.tendsto _).comp ((hx.pow 2).add (hy.pow 2)))
      (Real.sqrt_pos.2 h).ne')

private theorem phase_angle_scale (x y t : ℝ) (ht : 0 < t) :
    deltaShellPhaseAngle (x / t) (y / t) = deltaShellPhaseAngle x y := by
  unfold deltaShellPhaseAngle
  congr 1
  rw [div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity),
    Real.sqrt_sq_eq_abs, abs_of_pos ht, div_div_div_cancel_right₀ ht.ne']

private theorem phase_coefficients_norm_pos (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    0 < deltaShellPhaseX b t ^ 2 + deltaShellPhaseY b t ^ 2 := by
  by_cases hs : Real.sin t = 0
  · simp [deltaShellPhaseX, Real.sinc_of_ne_zero (by positivity : 0 < 2 * t).ne',
      Real.sin_two_mul, hs]
    positivity
  · have hy : 0 < deltaShellPhaseY b t := by
      unfold deltaShellPhaseY
      rw [Real.sinc_of_ne_zero ht.ne']
      exact mul_pos (mul_pos hb ht) (sq_pos_of_ne_zero (div_ne_zero hs ht.ne'))
    nlinarith [sq_pos_of_ne_zero hy.ne', sq_nonneg (deltaShellPhaseX b t)]

/-- At positive momentum the matched exterior solution has this phase in its sine. -/
theorem delta_shell_phase_representation (b t q : ℝ) (hb : 0 < b) (ht : 0 < t) :
    deltaShellPhaseX b t * Real.sin q + deltaShellPhaseY b t * Real.cos q =
      Real.sqrt (deltaShellPhaseX b t ^ 2 + deltaShellPhaseY b t ^ 2) *
        Real.sin (q + deltaShellPhase b t) := by
  let x := deltaShellPhaseX b t
  let y := deltaShellPhaseY b t
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hY : 0 ≤ y := by dsimp [y, deltaShellPhaseY]; positivity
  have hr : 0 < r := Real.sqrt_pos.2 (phase_coefficients_norm_pos b t hb ht)
  have hrSq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hAbs : |x| ≤ r := Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
  have hLower : -1 ≤ x / r :=
    (le_div_iff₀ hr).mpr (by simpa using (abs_le.mp hAbs).1)
  have hUpper : x / r ≤ 1 :=
    (div_le_iff₀ hr).mpr (by simpa using (abs_le.mp hAbs).2)
  have hCos : Real.cos (deltaShellPhase b t) = x / r :=
    Real.cos_arccos hLower hUpper
  have hInside : 1 - (x / r) ^ 2 = (y / r) ^ 2 := by
    rw [div_pow, div_pow]
    field_simp [hr.ne'] <;> linarith
  have hSin : Real.sin (deltaShellPhase b t) = y / r := by
    change Real.sin (Real.arccos (x / r)) = y / r
    rw [Real.sin_arccos, hInside, Real.sqrt_sq (div_nonneg hY hr.le)]
  change x * Real.sin q + y * Real.cos q = r * Real.sin (q + deltaShellPhase b t)
  rw [Real.sin_add, hCos, hSin]
  field_simp [hr.ne'] <;> ring

/-- The matched phase is continuous for every positive momentum. -/
theorem delta_shell_phase_continuous (b : ℝ) (hb : 0 < b) :
    ContinuousOn (deltaShellPhase b) (Ioi 0) := by
  intro t ht
  exact phase_angle_tendsto
    ((show Continuous (deltaShellPhaseX b) by unfold deltaShellPhaseX; fun_prop).continuousOn t ht)
    ((show Continuous (deltaShellPhaseY b) by unfold deltaShellPhaseY; fun_prop).continuousOn t ht)
    (phase_coefficients_norm_pos b t hb ht)

private theorem phase_at_high_energy (b : ℝ) :
    Tendsto (deltaShellPhase b) atTop (𝓝 0) := by
  have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hX : Tendsto (fun t => b * Real.sinc (2 * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hInv.const_mul |b|)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h₂ : 0 < 2 * t := by positivity
    rw [Real.norm_eq_abs, abs_mul, Real.sinc_of_ne_zero h₂.ne', abs_div, abs_of_pos h₂]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc
      _ ≤ 1 / (2 * t) := div_le_div_of_nonneg_right (abs_le.mpr
        ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) h₂.le
      _ ≤ t⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le ht (by linarith)
  have hY : Tendsto (deltaShellPhaseY b) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hInv.const_mul |b|)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [deltaShellPhaseY, Real.sinc_of_ne_zero ht.ne',
      show b * t * (Real.sin t / t) ^ 2 = b * (Real.sin t ^ 2 / t) by
        field_simp [ht.ne'] <;> ring]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht, abs_of_nonneg (sq_nonneg (Real.sin t)),
      ← one_div]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact div_le_div_of_nonneg_right (by nlinarith [Real.sin_sq_add_cos_sq t]) ht.le
  have hX' : Tendsto (deltaShellPhaseX b) atTop (𝓝 1) := by
    change Tendsto (fun t : ℝ => 1 - b * Real.sinc (2 * t)) atTop (𝓝 1)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hX
  change Tendsto (fun t => deltaShellPhaseAngle (deltaShellPhaseX b t)
    (deltaShellPhaseY b t)) atTop (𝓝 0)
  have h := phase_angle_tendsto hX' hY (by norm_num : 0 < (1 : ℝ) ^ 2 + 0 ^ 2)
  have hZero : deltaShellPhaseAngle 1 0 = 0 := by
    simp [deltaShellPhaseAngle]
  rwa [hZero] at h

private theorem phase_at_resonance :
    Tendsto (deltaShellPhase 1) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have hX : Tendsto (fun t => deltaShellPhaseX 1 t / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hBound : Tendsto (fun t : ℝ => (2 / 3) * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuousWithinAt_id (s := Ioi (0 : ℝ)) (x := (0 : ℝ))).const_mul (2 / 3)).tendsto
    refine squeeze_zero_norm' ?_ hBound
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h₂ : 0 < 2 * t := by positivity
    rw [deltaShellPhaseX, one_mul, Real.sinc_of_ne_zero h₂.ne', Real.norm_eq_abs,
      show (1 - Real.sin (2 * t) / (2 * t)) / t =
        (2 * t - Real.sin (2 * t)) / (2 * t ^ 2) by field_simp [ht'.ne'] <;> ring,
      abs_div, abs_of_pos (by positivity : 0 < 2 * t ^ 2)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * t ^ 2)).2
    have h := Real.abs_sub_sin_le (2 * t)
    rw [abs_of_pos h₂] at h
    linarith only [h, show (2 * t) ^ 3 / 6 = 2 / 3 * t * (2 * t ^ 2) by ring]
  have hY : Tendsto (fun t => deltaShellPhaseY 1 t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Tendsto (fun t : ℝ => Real.sinc t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hs : Continuous (fun t : ℝ => Real.sinc t ^ 2) := by fun_prop
      simpa using (hs.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    dsimp [deltaShellPhaseY]
    field_simp [ht'.ne']
  have h := phase_angle_tendsto hX hY (by norm_num : 0 < (0 : ℝ) ^ 2 + 1 ^ 2)
  have he : (fun t => deltaShellPhaseAngle (deltaShellPhaseX 1 t / t)
      (deltaShellPhaseY 1 t / t)) =ᶠ[𝓝[>] (0 : ℝ)] deltaShellPhase 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact phase_angle_scale _ _ t ht
  simpa [deltaShellPhaseAngle] using h.congr' he

/-- Levinson's count for the shell. A matched positive decay rate contributes π.
The matched bounded zero-energy profile contributes π/2. -/
theorem delta_shell_levinson (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    Tendsto (deltaShellPhase (g * a)) atTop (𝓝 0) ∧
    Tendsto (deltaShellPhase (g * a)) (𝓝[>] (0 : ℝ))
      (𝓝 ((if ∃! κ : ℝ, 0 < κ ∧ deltaShellJump a g κ = 0 then Real.pi else 0) +
        (if g * a = 1 then Real.pi / 2 else 0))) := by
  classical
  refine ⟨phase_at_high_energy _, ?_⟩
  rw [if_congr (delta_shell_positive_rate_exists_unique a g ha hg) rfl rfl]
  rcases lt_trichotomy (g * a) 1 with hlt | heq | hgt
  · have hx := (show Continuous (deltaShellPhaseX (g * a)) by
        unfold deltaShellPhaseX; fun_prop).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    have hy := (show Continuous (deltaShellPhaseY (g * a)) by
        unfold deltaShellPhaseY; fun_prop).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    have h := phase_angle_tendsto
      (show Tendsto (deltaShellPhaseX (g * a)) (𝓝[>] (0 : ℝ)) (𝓝 (1 - g * a)) by
        simpa [deltaShellPhaseX] using hx.tendsto)
      (show Tendsto (deltaShellPhaseY (g * a)) (𝓝[>] (0 : ℝ)) (𝓝 0) by
        simpa [deltaShellPhaseY] using hy.tendsto)
      (by simpa using sq_pos_of_ne_zero (sub_pos.mpr hlt).ne' :
        0 < (1 - g * a) ^ 2 + (0 : ℝ) ^ 2)
    have hZero : deltaShellPhaseAngle (1 - g * a) 0 = 0 := by
      simp [deltaShellPhaseAngle, Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hlt),
        (sub_pos.mpr hlt).ne']
    rw [hZero] at h
    rw [ite_eq_right hlt.not_gt, ite_eq_right hlt.ne, add_zero]
    change Tendsto (fun t => deltaShellPhaseAngle (deltaShellPhaseX (g * a) t)
      (deltaShellPhaseY (g * a) t)) (𝓝[>] (0 : ℝ)) (𝓝 0)
    exact h
  · simpa [heq] using phase_at_resonance
  · have hx := (show Continuous (deltaShellPhaseX (g * a)) by
        unfold deltaShellPhaseX; fun_prop).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    have hy := (show Continuous (deltaShellPhaseY (g * a)) by
        unfold deltaShellPhaseY; fun_prop).continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    have hn := sub_neg.mpr hgt
    have h := phase_angle_tendsto
      (show Tendsto (deltaShellPhaseX (g * a)) (𝓝[>] (0 : ℝ)) (𝓝 (1 - g * a)) by
        simpa [deltaShellPhaseX] using hx.tendsto)
      (show Tendsto (deltaShellPhaseY (g * a)) (𝓝[>] (0 : ℝ)) (𝓝 0) by
        simpa [deltaShellPhaseY] using hy.tendsto)
      (by nlinarith [sq_pos_of_ne_zero hn.ne] : 0 < (1 - g * a) ^ 2 + (0 : ℝ) ^ 2)
    have hRatio : (1 - g * a) / -(1 - g * a) = -1 := by field_simp [hn.ne] <;> ring
    have hPi : deltaShellPhaseAngle (1 - g * a) 0 = Real.pi := by
      unfold deltaShellPhaseAngle
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs,
        abs_of_neg hn, hRatio, Real.arccos_neg_one]
    rw [hPi] at h
    rw [ite_eq_left hgt, ite_eq_right hgt.ne', add_zero]
    change Tendsto (fun t => deltaShellPhaseAngle (deltaShellPhaseX (g * a) t)
      (deltaShellPhaseY (g * a) t)) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi)
    exact h

end Coelestis.AdvancedQuantum
