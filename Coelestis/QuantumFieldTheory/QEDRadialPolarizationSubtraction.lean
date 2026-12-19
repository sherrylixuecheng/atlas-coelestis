import Coelestis.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-!
# QF-13 · Radial subtraction of the one-loop vacuum-polarization scalar

After Euclidean rotation and Feynman parametrization, the transverse scalar
uses the radial integral of u/(u+D)² with u the squared radial momentum.
At fixed positive denominator D, subtract the same cutoff integral at the
reference scale. At zero fermion mass, the two denominators are x(1−x) and
e^{2t}x(1−x). The cutoff remainder is uniformly bounded on the parameter
interval and vanishes pointwise. Thus the subtracted radial scalar gives
the logarithm used in the existing one-loop beta proof.
The diagrammatic trace, transverse projection and overall coefficient are
inputs from the reduction to this scalar integral.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Squared-radius integral with a common UV cutoff. -/
noncomputable def qedRadialPolarization (D Λ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Λ, u / (u + D) ^ 2

set_option maxHeartbeats 2000000 in
/-- Logarithmic and power terms of the radial cutoff integral. -/
theorem qed_radial_polarization_eval {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedRadialPolarization D Λ =
      Real.log (Λ + D) - Real.log D + D / (Λ + D) - 1 := by
  let F (u : ℝ) := Real.log (u + D) + D / (u + D)
  have hDpos (u : ℝ) (hu : u ∈ Icc 0 Λ) : 0 < u + D := add_pos_of_nonneg_of_pos hu.1 hD
  have hderiv (u : ℝ) (hu : u ∈ Ioo 0 Λ) : HasDerivAt F (u / (u + D) ^ 2) u := by
    have h₁ := ((hasDerivAt_id u).add_const D)
    have hn := (hDpos u ⟨hu.1.le, hu.2.le⟩).ne'
    apply ((h₁.log hn).add (((h₁.inv hn).const_mul D))).congr_deriv
    simp only [id_eq]
    field_simp [hn]
    <;> ring
  have hcont : ContinuousOn F (Icc 0 Λ) := by
    have h₁ : ContinuousOn (fun u : ℝ => u + D) (Icc 0 Λ) := by fun_prop
    exact (h₁.log fun u hu => (hDpos u hu).ne').add
      (continuousOn_const.div h₁ fun u hu => (hDpos u hu).ne')
  have hi : IntervalIntegrable (fun u : ℝ => u / (u + D) ^ 2) volume 0 Λ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hΛ]
    have hc : Continuous (fun u : ℝ => (u + D) ^ 2) :=
      (continuous_id.add continuous_const).pow 2
    exact continuous_id.continuousOn.div hc.continuousOn
      (fun u hu => pow_ne_zero 2 (hDpos u hu).ne')
  rw [qedRadialPolarization,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hΛ hcont hderiv hi]
  simp [F, hD.ne', sub_eq_add_neg]
  <;> ring

/-- A common cutoff subtraction yields the parameter logarithm. -/
theorem qed_radial_scale_subtraction {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Tendsto (fun Λ => qedRadialPolarization w Λ -
      qedRadialPolarization (Real.exp (2 * t) * w) Λ) atTop (𝓝 (2 * t)) := by
  let D := Real.exp (2 * t) * w
  have hD : 0 < D := by dsimp [D]; positivity
  have hden (d : ℝ) : Tendsto (fun u : ℝ => u + d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hlog (d : ℝ) : Tendsto (fun u : ℝ => Real.log (1 + d / u)) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun u : ℝ => d / u) atTop (𝓝 0)).const_add 1
    have hOne : Tendsto (fun x : ℝ => 1 + d / x) atTop (𝓝 1) := by simpa only [add_zero] using h₁
    simpa only [Function.comp_def, Real.log_one] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hOne)
  have hVal : Real.log D - Real.log w = 2 * t := by
    dsimp [D]
    rw [Real.log_mul (Real.exp_ne_zero _) hw.ne', Real.log_exp]
    ring
  have hl := (((hlog w).sub (hlog D)).add
    ((tendsto_const_nhds.div_atTop (hden w) :
      Tendsto (fun u : ℝ => w / (u + w)) atTop (𝓝 0)).sub
    (tendsto_const_nhds.div_atTop (hden D) :
      Tendsto (fun u : ℝ => D / (u + D)) atTop (𝓝 0)))).add_const (2 * t)
  simp only [sub_zero, add_zero, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [qed_radial_polarization_eval hw hu.le, qed_radial_polarization_eval hD hu.le]
  have hLog (d : ℝ) (hd : 0 < d) :
      Real.log (1 + d / u) = Real.log (u + d) - Real.log u := by
    rw [show 1 + d / u = (u + d) / u by field_simp [hu.ne'],
      Real.log_div (add_pos hu hd).ne' hu.ne']
  rw [hLog w hw, hLog D hD, ← hVal]
  ring

/-- The interior massless Feynman parameter has the required two-scale
radial subtraction. Its limit is the integrand of the one-loop correction. -/
private lemma qed_massless_polarization_integrand_limit (t x : ℝ) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun Λ => x * (1 - x) *
      (qedRadialPolarization (x * (1 - x)) Λ -
       qedRadialPolarization (Real.exp (2 * t) * (x * (1 - x))) Λ))
      atTop (𝓝 (x * (1 - x) * (2 * t))) :=
  (qed_radial_scale_subtraction (mul_pos hx.1 (sub_pos.mpr hx.2)) t).const_mul _

set_option maxHeartbeats 2000000 in
/-- The subtracted radial scalar integrates to the massless polarization logarithm.
The overall transverse trace normalization is the one used by QEDVacuumPolarizationBeta. -/
theorem qed_massless_polarization_cutoff_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (1 / (2 * Real.pi ^ 2)) *
      ∫ x in Ioo (0 : ℝ) 1, x * (1 - x) *
        (qedRadialPolarization (x * (1 - x)) ((n : ℝ) + 1) -
          qedRadialPolarization (Real.exp (2 * t) * (x * (1 - x))) ((n : ℝ) + 1)))
      atTop (𝓝 (qedPolarizationLog t)) := by
  let w (x : ℝ) := x * (1 - x)
  let A := Real.exp (2 * t)
  let D (x : ℝ) := A * w x
  let L (n : ℕ) := (n : ℝ) + 1
  let g (n : ℕ) (x : ℝ) := w x * (qedRadialPolarization (w x) (L n) -
    qedRadialPolarization (D x) (L n))
  have hL (n : ℕ) : 1 ≤ L n := by
    dsimp [L]
    linarith [show (0 : ℝ) ≤ n by positivity]
  have hLp (n : ℕ) : 0 < L n := zero_lt_one.trans_le (hL n)
  have hw (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < w x :=
    mul_pos hx.1 (sub_pos.mpr hx.2)
  have hw₁ (x : ℝ) (hx : x ∈ Ioo 0 1) : w x ≤ 1 := by
    dsimp [w]
    nlinarith [sq_nonneg x, hx.2]
  have hD (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < D x :=
    mul_pos (Real.exp_pos _) (hw x hx)
  let r (n : ℕ) (d : ℝ) := Real.log (1 + d / L n) + d / (L n + d)
  have hr (n : ℕ) (d : ℝ) (hd : 0 < d) : 0 ≤ r n d ∧ r n d ≤ 2 * d := by
    dsimp [r]
    have hdiv : 0 ≤ d / L n := by positivity
    constructor
    · exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + d / L n by positivity)
      have h₁ : d / L n ≤ d := div_le_self hd.le (hL n)
      have h₂ : d / (L n + d) ≤ d := div_le_self hd.le (by linarith [hL n])
      linarith
  have hg (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
      g n x = w x * (2 * t + (r n (w x) - r n (D x))) := by
    have he (d : ℝ) (hd : 0 < d) :
        qedRadialPolarization d (L n) =
          Real.log (L n) - Real.log d + r n d - 1 := by
      rw [qed_radial_polarization_eval hd (hLp n).le]
      dsimp [r]
      rw [show 1 + d / L n = (L n + d) / L n by field_simp [(hLp n).ne'],
        Real.log_div (add_pos (hLp n) hd).ne' (hLp n).ne']
      ring
    have hlog : Real.log (D x) - Real.log (w x) = 2 * t := by
      rw [show D x = Real.exp (2 * t) * w x by rfl,
        Real.log_mul (Real.exp_ne_zero _) (hw x hx).ne', Real.log_exp]
      ring
    dsimp only [g]
    rw [he _ (hw x hx), he _ (hD x hx), ← hlog]
    ring
  have hLim : Tendsto (fun n => ∫ x in Ioo (0 : ℝ) 1, g n x) atTop
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, x * (1 - x) * (2 * t))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |2 * t| + 2 + 2 * A) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have hR : ContinuousOn (fun d : ℝ => r n d) (Ioi 0) := by
        unfold r
        have hd : ContinuousOn (fun d : ℝ => 1 + d / L n) (Ioi 0) := by fun_prop
        have hc : Continuous (fun d : ℝ => L n + d) := continuous_const.add continuous_id
        refine (hd.log (fun d hd' => ?_)).add (continuous_id.continuousOn.div
          hc.continuousOn (fun d hd' => (add_pos (hLp n) hd').ne'))
        have hdp : 0 < d := hd'
        positivity
      have hCW : ContinuousOn w (Ioo 0 1) := by dsimp [w]; fun_prop
      have hCD : ContinuousOn D (Ioo 0 1) := by dsimp [D, w]; fun_prop
      have hconst : ContinuousOn (fun _ : ℝ => 2 * t) (Ioo 0 1) := continuousOn_const
      have hc : ContinuousOn (fun x => w x * (2 * t + (r n (w x) - r n (D x)))) (Ioo 0 1) :=
        hCW.mul (hconst.add
          ((hR.comp hCW (fun x hx => hw x hx)).sub (hR.comp hCD (fun x hx => hD x hx))))
      exact (hc.congr (hg n)).aestronglyMeasurable measurableSet_Ioo
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hDx : D x ≤ A := mul_le_of_le_one_right (Real.exp_pos _).le (hw₁ x hx)
      have hAbs := (abs_add_le (2 * t) (r n (w x) - r n (D x))).trans
        (add_le_add_right (abs_sub _ _) _)
      rw [abs_of_nonneg (hr n (w x) (hw x hx)).1,
        abs_of_nonneg (hr n (D x) (hD x hx)).1] at hAbs
      rw [hg n x hx, Real.norm_eq_abs, abs_mul, abs_of_pos (hw x hx)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw₁ x hx)).trans
        (hAbs.trans (by
          have hwBound := (hr n (w x) (hw x hx)).2
          have hDBound := (hr n (D x) (hD x hx)).2
          linarith [hw₁ x hx]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (qed_massless_polarization_integrand_limit t x hx).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have he : (1 / (2 * Real.pi ^ 2)) * (∫ x in Ioo (0 : ℝ) 1, x * (1 - x) * (2 * t)) =
      qedPolarizationLog t := by
    rw [qedPolarizationLog, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  rw [← he]
  exact hLim.const_mul (1 / (2 * Real.pi ^ 2))

end Coelestis.QuantumFieldTheory
