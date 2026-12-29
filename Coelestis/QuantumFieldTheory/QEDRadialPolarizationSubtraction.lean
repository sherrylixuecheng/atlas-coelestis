import Coelestis.QuantumFieldTheory.QEDVacuumPolarizationBeta
import Coelestis.QuantumFieldTheory.QEDPolarizationSpinTrace

/-!
# QF-144 · Cutoff removal in the scalar coefficient of the one-loop QED vacuum polarization

After Euclidean rotation and Feynman parametrization, the transverse scalar
uses the radial integral of u/(u+D)² with u the squared radial momentum.
At fixed positive denominator D, subtract the same cutoff integral at the
reference scale. At zero fermion mass, the two denominators are x(1−x) and
e^{2t}x(1−x). The cutoff remainder is uniformly bounded on the parameter
interval and vanishes pointwise. Thus the subtracted radial scalar gives
the logarithm used in the existing one-loop beta proof.
The diagrammatic trace, transverse projection and overall coefficient are
inputs from the reduction to this scalar integral.

The loop particle is a Dirac fermion: the weight x(1−x)/(2π²) comes from
the spinor trace. "Scalar" means the coefficient of the transverse tensor,
not scalar QED, whose weight would be (1−2x)²/(16π²).

Massive version: for fermion mass m > 0 and Euclidean momenta Q₁, Q₂ the
denominators are m² + x(1−x)Q_i², which stay ≥ m² on [0, 1]. The cutoff
integrand differs from log(D₂/D₁) by at most 2(D₁+D₂)/Λ, uniformly in x,
so the cutoff difference converges to the Feynman-parameter logarithm.
With Q₁ = 0 this is log(1 + x(1−x)Q²/m²), the standard one-loop result.
Massive Dirac-loop weight (QF-144.7–.10): the even trace of
(ℓ̸ − xq̸ + m)γⁱ(ℓ̸ + (1−x)q̸ + m)γʲ for distinct spatial currents is
8(ℓᵢℓⱼ − x(1−x)qᵢqⱼ) at every mass, and the centered Euclidean ball turns it into
the weight x(1−x)/(2π²) times the radial integral above.
Catalogue id QF-144 (related parent QF-13).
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

/-- The radial cutoff integral is continuous in a positive
Feynman-parameter denominator. -/
theorem qed_radial_polarization_continuousOn {s : Set ℝ} {D : ℝ → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hCont : ContinuousOn D s) (hPos : ∀ x ∈ s, 0 < D x) :
    ContinuousOn (fun x => qedRadialPolarization (D x) Λ) s := by
  have hL : ContinuousOn (fun x => Λ + D x) s := continuousOn_const.add hCont
  have hPos' : ∀ x ∈ s, 0 < Λ + D x := fun x hx => by linarith [hPos x hx]
  have hc : ContinuousOn
      (fun x => Real.log (Λ + D x) - Real.log (D x) + D x / (Λ + D x) - 1) s :=
    (((hL.log fun x hx => (hPos' x hx).ne').sub (hCont.log fun x hx => (hPos x hx).ne')).add
      (hCont.div hL fun x hx => (hPos' x hx).ne')).sub continuousOn_const
  exact hc.congr fun x hx => qed_radial_polarization_eval (hPos x hx) hΛ

/-- At cutoff Λ the subtracted radial integral differs from log(d₂/d₁) by at most 2(d₁+d₂)/Λ. -/
theorem qed_radial_subtraction_log_bound {d₁ d₂ Λ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hΛ : 0 < Λ) :
    |qedRadialPolarization d₁ Λ - qedRadialPolarization d₂ Λ - Real.log (d₂ / d₁)| ≤
      2 * (d₁ + d₂) / Λ := by
  rw [qed_radial_polarization_eval hd₁ hΛ.le, qed_radial_polarization_eval hd₂ hΛ.le,
    Real.log_div hd₂.ne' hd₁.ne']
  have hSplit (d : ℝ) (hd : 0 < d) :
      Real.log (Λ + d) = Real.log Λ + Real.log (1 + d / Λ) := by
    rw [← Real.log_mul hΛ.ne' (by positivity)]
    congr 1
    field_simp
  have hRem (d : ℝ) (hd : 0 < d) : 0 ≤ Real.log (1 + d / Λ) + d / (Λ + d) ∧
      Real.log (1 + d / Λ) + d / (Λ + d) ≤ 2 * d / Λ := by
    have hDiv : 0 ≤ d / Λ := by positivity
    have hLog := Real.log_le_sub_one_of_pos (show 0 < 1 + d / Λ by positivity)
    have hFrac : d / (Λ + d) ≤ d / Λ := div_le_div_of_nonneg_left hd.le hΛ (by linarith)
    refine ⟨add_nonneg (Real.log_nonneg (by linarith)) (by positivity), ?_⟩
    have hTwo : 2 * d / Λ = d / Λ + d / Λ := by ring
    linarith
  rw [hSplit d₁ hd₁, hSplit d₂ hd₂]
  obtain ⟨h₁a, h₁b⟩ := hRem d₁ hd₁
  obtain ⟨h₂a, h₂b⟩ := hRem d₂ hd₂
  have hSum : 2 * (d₁ + d₂) / Λ = 2 * d₁ / Λ + 2 * d₂ / Λ := by ring
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
/-- Massive version: for fermion mass `m > 0` and Euclidean momenta `Q₁`, `Q₂`, the cutoff
difference of the coefficient converges to the Feynman-parameter logarithm. -/
theorem qed_massive_polarization_cutoff_limit {m : ℝ} (hMass : 0 < m) (Q₁ Q₂ : ℝ) :
    Tendsto (fun Λ : ℝ => (1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        (qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₁ ^ 2) Λ -
          qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₂ ^ 2) Λ)) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        Real.log ((m ^ 2 + x * (1 - x) * Q₂ ^ 2) / (m ^ 2 + x * (1 - x) * Q₁ ^ 2)))) := by
  have hm : 0 < m ^ 2 := by positivity
  have hW (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ x * (1 - x) :=
    mul_nonneg hx.1 (by linarith [hx.2])
  have hW₁ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : x * (1 - x) ≤ 1 := by
    nlinarith [hx.1, hx.2]
  have hD (Q x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < m ^ 2 + x * (1 - x) * Q ^ 2 := by
    have := mul_nonneg (hW x hx) (sq_nonneg Q)
    linarith
  have hDle (Q x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      m ^ 2 + x * (1 - x) * Q ^ 2 ≤ m ^ 2 + Q ^ 2 := by
    have := mul_le_of_le_one_left (sq_nonneg Q) (hW₁ x hx)
    linarith
  have hDc (Q : ℝ) : ContinuousOn (fun x : ℝ => m ^ 2 + x * (1 - x) * Q ^ 2) (Icc 0 1) := by
    fun_prop
  have hTint : IntervalIntegrable (fun x : ℝ => x * (1 - x) *
      Real.log ((m ^ 2 + x * (1 - x) * Q₂ ^ 2) / (m ^ 2 + x * (1 - x) * Q₁ ^ 2))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (by fun_prop : ContinuousOn (fun x : ℝ => x * (1 - x)) (Icc 0 1)).mul
      (((hDc Q₂).div (hDc Q₁) fun x hx => (hD Q₁ x hx).ne').log
        fun x hx => (div_pos (hD Q₂ x hx) (hD Q₁ x hx)).ne')
  have hFint (Λ : ℝ) (hΛ : 0 < Λ) : IntervalIntegrable (fun x : ℝ => x * (1 - x) *
      (qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₁ ^ 2) Λ -
        qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₂ ^ 2) Λ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (by fun_prop : ContinuousOn (fun x : ℝ => x * (1 - x)) (Icc 0 1)).mul
      ((qed_radial_polarization_continuousOn hΛ.le (hDc Q₁) (hD Q₁)).sub
        (qed_radial_polarization_continuousOn hΛ.le (hDc Q₂) (hD Q₂)))
  set k : ℝ := 1 / (2 * Real.pi ^ 2) with hk
  have hk0 : 0 ≤ k := by positivity
  set C : ℝ := 2 * ((m ^ 2 + Q₁ ^ 2) + (m ^ 2 + Q₂ ^ 2)) with hC
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hBound : Tendsto (fun Λ : ℝ => k * (C / Λ)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).const_mul k
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
  rw [← mul_sub, ← intervalIntegral.integral_sub (hFint Λ hΛ) hTint, norm_mul,
    Real.norm_of_nonneg hk0]
  refine mul_le_mul_of_nonneg_left ?_ hk0
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C / Λ) (f := fun x : ℝ => x * (1 - x) *
      (qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₁ ^ 2) Λ -
        qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₂ ^ 2) Λ) - x * (1 - x) *
      Real.log ((m ^ 2 + x * (1 - x) * Q₂ ^ 2) / (m ^ 2 + x * (1 - x) * Q₁ ^ 2))) (by
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hP := qed_radial_subtraction_log_bound (hD Q₁ x hx') (hD Q₂ x hx') hΛ
    have hQ : 2 * ((m ^ 2 + x * (1 - x) * Q₁ ^ 2) + (m ^ 2 + x * (1 - x) * Q₂ ^ 2)) / Λ ≤
        C / Λ := by
      apply div_le_div_of_nonneg_right _ hΛ.le
      linarith [hDle Q₁ x hx', hDle Q₂ x hx']
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW x hx')]
    calc x * (1 - x) * |_| ≤ 1 * |_| :=
          mul_le_mul_of_nonneg_right (hW₁ x hx') (abs_nonneg _)
      _ ≤ C / Λ := by rw [one_mul]; exact hP.trans hQ)
  simpa using hI

-- ==== appended: R-QF144 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## Massive fermion loop: weight `x(1-x)/(2π²)` from the Dirac trace

Both propagator numerators carry the fermion mass: after the Feynman shift they are
`ℓ̸ - x q̸ + m` and `ℓ̸ + (1-x) q̸ + m`. Averaging over `ℓ ↦ -ℓ` removes the terms
linear in `ℓ`; traces of three slashed vectors vanish (chirality anticommutes with
every slash), and the mass contributes `4 m² ⟪j, k⟫`, which is zero for two distinct
spatial currents. Thus the off-diagonal numerator is `8 (ℓᵢℓⱼ - x(1-x) qᵢqⱼ)` for every
mass. On the centered Euclidean ball the mixed moment vanishes by reflection and the
four-dimensional radial measure in squared radius `u` is `π² u du`, so with loop
measure `d⁴ℓ/(2π)⁴` the coefficient of `-qᵢqⱼ` is `x(1-x)/(2π²)` times the radial
integral of `u/(u+D)²`. With `D = m² + x(1-x)Q²` this is the integrand of QF-144.6.
Inputs not proved here: the Feynman shift of the loop momentum in the cutoff
integral and the Wick rotation (the Euclidean ball is the starting point), and the
transverse tensor decomposition (the off-diagonal component is divided by `-qᵢqⱼ`). -/

open Coelestis.ParticlePhysics
open scoped Lorentz.Vector

/-- Shifted massive fermion-loop numerator with two vector currents:
`tr((L - xQ + m) J (L + (1-x)Q + m) K)`. -/
noncomputable def qedMassiveShiftedPolarizationTrace (L Q J K : Matrix (Fin 4) (Fin 4) ℂ)
    (x m : ℂ) : ℂ :=
  Matrix.trace ((L - x • Q + m • 1) * J * (L + (1 - x) • Q + m • 1) * K)

/-- Real even numerator of the massive loop for two spatial basis currents. -/
noncomputable def qedMassiveOffDiagonalTrace (i j : Fin 3) (l q : Lorentz.Vector)
    (x m : ℝ) : ℝ :=
  let J := partonSlash (Lorentz.Vector.basis (Sum.inr i))
  let K := partonSlash (Lorentz.Vector.basis (Sum.inr j))
  ((qedMassiveShiftedPolarizationTrace (partonSlash l) (partonSlash q) J K x m +
    qedMassiveShiftedPolarizationTrace (-partonSlash l) (partonSlash q) J K x m) / 2).re

/-- Shifted Euclidean massive off-diagonal integral with loop measure `d⁴ℓ/(2π)⁴`,
divided by the off-diagonal component `-qᵢqⱼ` of the transverse tensor. `D` is the
Feynman denominator, physically `m² + x(1-x)Q²`. -/
noncomputable def qedMassiveEuclideanOffDiagonalScalar (i j : Fin 3) (q : Lorentz.Vector)
    (x m D Λ : ℝ) : ℝ :=
  ((∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ),
    qedMassiveOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x m /
      (‖l‖ ^ 2 + D) ^ 2) / (2 * Real.pi) ^ 4) / (-(q (Sum.inr i) * q (Sum.inr j)))

/-- Sign averaging of the massive numerator: the loop-momentum-linear terms cancel. -/
private theorem qed_massive_even_trace (L Q J K : Matrix (Fin 4) (Fin 4) ℂ) (x m : ℂ) :
    (qedMassiveShiftedPolarizationTrace L Q J K x m +
      qedMassiveShiftedPolarizationTrace (-L) Q J K x m) / 2 =
      Matrix.trace (L * J * L * K) - x * (1 - x) * Matrix.trace (Q * J * Q * K) -
        x * m * Matrix.trace (Q * J * K) + (1 - x) * m * Matrix.trace (J * Q * K) +
        m ^ 2 * Matrix.trace (J * K) := by
  simp only [qedMassiveShiftedPolarizationTrace, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  ring

/-- A matrix squaring to one that anticommutes with three matrices kills their trace. -/
private theorem qed_trace_three_of_anticomm (G A B C : Matrix (Fin 4) (Fin 4) ℂ)
    (hGG : G * G = 1) (hA : G * A = -(A * G)) (hB : G * B = -(B * G))
    (hC : G * C = -(C * G)) : Matrix.trace (A * B * C) = 0 := by
  have h1 : G * A * B * C = -(A * B * C * G) := by
    calc G * A * B * C = -(A * (G * B) * C) := by
          rw [hA, neg_mul, neg_mul, mul_assoc A G B]
      _ = A * B * (G * C) := by rw [hB]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(A * B * C * G) := by rw [hC]; simp only [mul_neg, mul_assoc]
  have hT : Matrix.trace (A * B * C) = -Matrix.trace (A * B * C) := by
    calc Matrix.trace (A * B * C) = Matrix.trace (A * B * C * G * G) := by
          rw [mul_assoc (A * B * C) G G, hGG, mul_one]
      _ = Matrix.trace (G * (A * B * C * G)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (G * A * B * C * G) := by simp only [mul_assoc]
      _ = -Matrix.trace (A * B * C) := by
          rw [h1, neg_mul, Matrix.trace_neg, mul_assoc (A * B * C) G G, hGG, mul_one]
  linear_combination hT / 2

/-- The trace of three Dirac slash matrices vanishes. -/
private theorem qed_dirac_odd_trace (a b c : Lorentz.Vector) :
    Matrix.trace (partonSlash a * partonSlash b * partonSlash c) = 0 := by
  let G := LinearMap.toMatrix Fermion.Dirac.chiralBasis Fermion.Dirac.chiralBasis
    Fermion.Dirac.gamma5
  have hGG : G * G = 1 := by
    simp only [G]
    rw [← LinearMap.toMatrix_mul, Fermion.Dirac.gamma5_mul_self, LinearMap.toMatrix_one]
  have hG (v : Lorentz.Vector) : G * partonSlash v = -(partonSlash v * G) := by
    simp only [G, partonSlash]
    rw [← LinearMap.toMatrix_mul, Fermion.Dirac.gamma5_mul_gammaMatrix, map_neg,
      LinearMap.toMatrix_mul]
  exact qed_trace_three_of_anticomm G _ _ _ hGG (hG a) (hG b) (hG c)

/-- The trace of two Dirac slash matrices is four times the Minkowski product. -/
private theorem qed_dirac_pair_trace (j k : Lorentz.Vector) :
    Matrix.trace (partonSlash j * partonSlash k) = 4 * (⟪j, k⟫ₘ : ℂ) := by
  have ht := congrArg Matrix.trace (parton_slash_anticomm j k)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (partonSlash k) (partonSlash j),
    Matrix.trace_smul, Matrix.trace_one] at ht
  norm_num [smul_eq_mul] at ht
  linear_combination ht / 2

/-- Even part of the shifted massive vacuum-polarization spin numerator in signature
(+,−,−,−): the massless numerator plus `4 m² ⟪j, k⟫`. -/
theorem qed_massive_polarization_dirac_trace (l q j k : Lorentz.Vector) (x m : ℝ) :
    (qedMassiveShiftedPolarizationTrace (partonSlash l) (partonSlash q) (partonSlash j)
      (partonSlash k) x m +
    qedMassiveShiftedPolarizationTrace (-partonSlash l) (partonSlash q) (partonSlash j)
      (partonSlash k) x m) / 2 =
      4 * ((⟪l, j⟫ₘ : ℂ) * ⟪l, k⟫ₘ - (⟪l, l⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
        (⟪l, k⟫ₘ : ℂ) * ⟪j, l⟫ₘ) -
      4 * (x : ℂ) * (1 - x) *
        ((⟪q, j⟫ₘ : ℂ) * ⟪q, k⟫ₘ - (⟪q, q⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
          (⟪q, k⟫ₘ : ℂ) * ⟪j, q⟫ₘ) +
      4 * (m : ℂ) ^ 2 * ⟪j, k⟫ₘ := by
  rw [qed_massive_even_trace, parton_dirac_current_trace, parton_dirac_current_trace,
    qed_dirac_odd_trace, qed_dirac_odd_trace, qed_dirac_pair_trace]
  ring

/-- For distinct spatial currents the mass term drops out of the even numerator. -/
theorem qed_massive_offDiagonal_trace {i j : Fin 3} (hij : i ≠ j) (l q : Lorentz.Vector)
    (x m : ℝ) :
    qedMassiveOffDiagonalTrace i j l q x m =
      8 * (l (Sum.inr i) * l (Sum.inr j) - x * (1 - x) * q (Sum.inr i) * q (Sum.inr j)) := by
  dsimp only [qedMassiveOffDiagonalTrace]
  rw [qed_massive_polarization_dirac_trace]
  norm_num [Lorentz.Vector.minkowskiProduct_basis_left,
    Lorentz.Vector.minkowskiProduct_basis_right, Lorentz.Vector.basis_apply, hij,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

set_option maxHeartbeats 800000 in
/-- Integral of a radial function over the centered four-dimensional Euclidean ball of
squared radius `Λ`, in the squared radius `u`: the measure is `π² u du`. -/
private theorem qed_ball_integral_squared_radius (f : ℝ → ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ), f (‖l‖ ^ 2)) =
      Real.pi ^ 2 * ∫ u in (0 : ℝ)..Λ, u * f u := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let R := Real.sqrt Λ
  let g (r : ℝ) := f (r ^ 2)
  let G := (Iio R).indicator g
  have hDim : Module.finrank ℝ E = 2 * 2 := by simp [E]
  have hVol : (volume : Measure E).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even hDim]
    norm_num [ENNReal.toReal_ofReal, show 0 ≤ Real.pi ^ 2 / 2 by positivity]
  have hRadial :
      (∫ l in Metric.ball (0 : E) R, g ‖l‖) =
        (2 * Real.pi ^ 2) * ∫ r in Ioo (0 : ℝ) R, r ^ 3 * g r := by
    rw [← integral_indicator measurableSet_ball]
    have hLeft :
        (Metric.ball (0 : E) R).indicator (fun l => g ‖l‖) = fun l => G ‖l‖ := by
      funext l
      simp [G, Set.indicator, Metric.mem_ball, dist_zero_right]
    rw [hLeft, integral_fun_norm_addHaar (μ := (volume : Measure E)), hDim, hVol]
    norm_num only [Nat.reduceMul, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rw [← mul_assoc, show (4 : ℝ) * (Real.pi ^ 2 / 2) = 2 * Real.pi ^ 2 by ring]
    congr 1
    have hIntegrand : (fun r : ℝ => r ^ 3 * G r) =
        (Iio R).indicator (fun r : ℝ => r ^ 3 * g r) := by
      funext r
      by_cases hr : r < R <;> simp [G, Set.indicator, hr]
    rw [hIntegrand, setIntegral_indicator measurableSet_Iio]
    rfl
  change (∫ l in Metric.ball (0 : E) R, g ‖l‖) = _
  rw [hRadial, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (Real.sqrt_nonneg Λ), ← intervalIntegral.integral_const_mul]
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := R) (f := fun r : ℝ => r ^ 2) (f' := fun r => 2 * r)
    (g := fun u => u * f u)
    ((continuous_id.pow 2).continuousOn : ContinuousOn (fun r : ℝ => r ^ 2) (uIcc 0 R))
    (fun r _ => by
      convert (hasDerivAt_id r).pow 2 using 1
      · rfl
      · norm_num [id])
    (fun r hr => by
      have hr₀ : 0 ≤ r := by
        rw [min_eq_left (Real.sqrt_nonneg Λ)] at hr
        exact hr.1.le
      positivity)
  rw [zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt hΛ] at hSub
  rw [← hSub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  unfold g Function.comp
  ring

/-- The mixed moment `ℓᵢℓⱼ` of a radial weight vanishes on the centered ball. -/
private theorem qed_ball_mixed_moment_zero {i j : Fin 3} (hij : i ≠ j) (D Λ : ℝ) :
    (∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ),
      l (Sum.inr i) * l (Sum.inr j) / (‖l‖ ^ 2 + D) ^ 2) = 0 := by
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let s := Metric.ball (0 : E) (Real.sqrt Λ)
  let f (l : E) := l (Sum.inr i) * l (Sum.inr j) / (‖l‖ ^ 2 + D) ^ 2
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = Sum.inr i then LinearIsometryEquiv.neg ℝ
      else LinearIsometryEquiv.refl ℝ ℝ)
  have hPreimage : e ⁻¹' s = s := by
    ext l
    simp [s, Metric.mem_ball, dist_zero_right]
  have hOdd (l : E) : f (e l) = -f l := by
    have hEi : e l (Sum.inr i) = -l (Sum.inr i) := by
      unfold e
      rw [LinearIsometryEquiv.piLpCongrRight_apply]
      change (if ((Sum.inr i : Fin 1 ⊕ Fin 3) = Sum.inr i) then LinearIsometryEquiv.neg ℝ
        else LinearIsometryEquiv.refl ℝ ℝ) (l (Sum.inr i)) = _
      simp
    have hEj : e l (Sum.inr j) = l (Sum.inr j) := by
      unfold e
      rw [LinearIsometryEquiv.piLpCongrRight_apply]
      change (if ((Sum.inr j : Fin 1 ⊕ Fin 3) = Sum.inr i) then LinearIsometryEquiv.neg ℝ
        else LinearIsometryEquiv.refl ℝ ℝ) (l (Sum.inr j)) = _
      simp [Ne.symm hij]
    simp [f, hEi, hEj, neg_mul, neg_div]
  have hIntegral := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.measurableEmbedding f s
  rw [hPreimage] at hIntegral
  simp only [hOdd, integral_neg] at hIntegral
  change (∫ l in s, f l) = 0
  linarith

set_option maxHeartbeats 800000 in
/-- Massive fermion loop: the off-diagonal Euclidean coefficient of the transverse tensor
has trace factor eight, angular factor `π²` and loop factor `(2π)⁻⁴`, i.e. weight
`x(1-x)/(2π²)` times the radial cutoff integral, for every fermion mass. -/
theorem qed_massive_euclidean_offDiagonal_scalar {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x m : ℝ) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedMassiveEuclideanOffDiagonalScalar i j q x m D Λ =
      (1 / (2 * Real.pi ^ 2)) * (x * (1 - x) * qedRadialPolarization D Λ) := by
  have hMixed (l : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) :
      qedMassiveOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x m =
        8 * (l (Sum.inr i) * l (Sum.inr j) -
          x * (1 - x) * (q (Sum.inr i) * q (Sum.inr j))) := by
    rw [qed_massive_offDiagonal_trace hij]
    rw [mul_assoc (x * (1 - x))]
    rfl
  let E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)
  let w := x * (1 - x)
  let Q := q (Sum.inr i) * q (Sum.inr j)
  let R := Real.sqrt Λ
  let g (l : E) := ((‖l‖ ^ 2 + D) ^ 2)⁻¹
  let mm (l : E) := l (Sum.inr i) * l (Sum.inr j)
  have hG : Continuous g :=
    (((continuous_norm.pow 2).add continuous_const).pow 2).inv₀
      (fun l => pow_ne_zero 2 (add_pos_of_nonneg_of_pos (sq_nonneg ‖l‖) hD).ne')
  have hM : Continuous mm :=
    (PiLp.continuous_apply 2 _ (Sum.inr i)).mul (PiLp.continuous_apply 2 _ (Sum.inr j))
  have hIntG : IntegrableOn g (Metric.ball (0 : E) R) :=
    (hG.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
      Metric.ball_subset_closedBall
  have hIntMG : IntegrableOn (fun l => mm l * g l) (Metric.ball (0 : E) R) :=
    ((hM.mul hG).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) R)).mono_set
      Metric.ball_subset_closedBall
  have hSplit : (∫ l in Metric.ball (0 : E) R,
      qedMassiveOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x m /
        (‖l‖ ^ 2 + D) ^ 2) =
        8 * ((∫ l in Metric.ball (0 : E) R, mm l * g l) -
          w * Q * ∫ l in Metric.ball (0 : E) R, g l) := by
    rw [← integral_const_mul (w * Q),
      ← integral_sub hIntMG (hIntG.const_mul (w * Q)), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with l
    rw [hMixed]
    simp only [g, mm, w, Q, div_eq_mul_inv]
    ring
  unfold qedMassiveEuclideanOffDiagonalScalar
  rw [hSplit, show (∫ l in Metric.ball (0 : E) R, mm l * g l) = 0 by
    simpa only [mm, g, ← div_eq_mul_inv] using qed_ball_mixed_moment_zero hij D Λ]
  rw [show (∫ l in Metric.ball (0 : E) R, g l) = Real.pi ^ 2 * qedRadialPolarization D Λ by
    simpa only [qedRadialPolarization, ← div_eq_mul_inv] using
      (qed_ball_integral_squared_radius (fun u => ((u + D) ^ 2)⁻¹) hΛ)]
  change (8 * (0 - w * Q * (Real.pi ^ 2 * qedRadialPolarization D Λ)) /
    (2 * Real.pi) ^ 4) / (-Q) = _
  field_simp [Q, hq, Real.pi_ne_zero]
  ring

/-- Massive fermion loop, from the trace: in the zero-external-energy frame with Feynman
denominators `m² + x(1-x)|qₖ|²`, the cutoff difference of the trace-derived off-diagonal
coefficient, integrated over the Feynman parameter, tends to
`(1/(2π²)) ∫ x(1-x) log((m² + x(1-x)|q₂|²)/(m² + x(1-x)|q₁|²))`. -/
theorem qed_massive_offDiagonal_cutoff_limit {i j : Fin 3} (hij : i ≠ j) {m : ℝ}
    (hMass : 0 < m) (q₁ q₂ : Lorentz.Vector)
    (hq₁ : q₁ (Sum.inr i) * q₁ (Sum.inr j) ≠ 0) (hq₂ : q₂ (Sum.inr i) * q₂ (Sum.inr j) ≠ 0) :
    Tendsto (fun Λ : ℝ => ∫ x in (0 : ℝ)..1,
      (qedMassiveEuclideanOffDiagonalScalar i j q₁ x m
          (m ^ 2 + x * (1 - x) * ‖q₁.spatialPart‖ ^ 2) Λ -
        qedMassiveEuclideanOffDiagonalScalar i j q₂ x m
          (m ^ 2 + x * (1 - x) * ‖q₂.spatialPart‖ ^ 2) Λ)) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        Real.log ((m ^ 2 + x * (1 - x) * ‖q₂.spatialPart‖ ^ 2) /
          (m ^ 2 + x * (1 - x) * ‖q₁.spatialPart‖ ^ 2)))) := by
  refine (qed_massive_polarization_cutoff_limit hMass ‖q₁.spatialPart‖
    ‖q₂.spatialPart‖).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Λ hΛ
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hw : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hm : 0 < m ^ 2 := by positivity
  have hD (Q : ℝ) : 0 < m ^ 2 + x * (1 - x) * Q ^ 2 := by
    have := mul_nonneg hw (sq_nonneg Q)
    linarith
  rw [qed_massive_euclidean_offDiagonal_scalar hij q₁ hq₁ x m (hD _) hΛ,
    qed_massive_euclidean_offDiagonal_scalar hij q₂ hq₂ x m (hD _) hΛ]
  ring

end Coelestis.QuantumFieldTheory
