import Coelestis.Plasma.MHDClassicalWeakBalance
import Coelestis.Plasma.MHDVirialExhaustion

/-!
# PL-14 · Virial exhaustion of a classical magnetostatic equilibrium

Rescale the smooth test x ↦ χ(x)x, where χ is a bump equal to one in the
unit ball and zero outside the ball of radius two. Its derivative has
compact support, and the spatial scaling cancels the amplitude scaling
in the derivative. This provides a uniform stress-contraction bound
and an exact identity derivative in the expanding inner ball. Apply
the box divergence identity and dominated convergence to a classical
divergence-free magnetic stress with integrable components.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Filter
open scoped Topology

/-- Unit-scale virial test, with the Cartesian sup norm. -/
noncomputable def mhdVirialBump : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Test field at radius `R`, obtained by scaling the unit test. -/
noncomputable def mhdVirialTest (R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  R • (mhdVirialBump (R⁻¹ • x) • (R⁻¹ • x))

theorem mhd_virial_test_eq_zero (R : ℝ) (hR : 0 < R)
    (x : Fin 3 → ℝ) (hx : 2 * R ≤ ‖x‖) : mhdVirialTest R x = 0 := by
  have hb : mhdVirialBump.rOut ≤ dist (R⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      ← div_eq_inv_mul, le_div_iff₀ hR]
    exact hx
  simp [mhdVirialTest, mhdVirialBump.zero_of_le_dist hb]

theorem mhd_virial_test_contDiff (R : ℝ) : ContDiff ℝ 2 (mhdVirialTest R) := by
  let w : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => mhdVirialBump x • x
  have hw : ContDiff ℝ 2 w := mhdVirialBump.contDiff.smul contDiff_id
  exact (hw.comp (contDiff_id.const_smul R⁻¹)).const_smul R

/-- The rescaled derivative is the identity in the inner ball and admits
a common operator-norm bound at every positive radius. -/
theorem mhd_virial_test_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : Fin 3 → ℝ,
      ‖fderiv ℝ (mhdVirialTest R) x‖ ≤ C ∧
      (‖x‖ < R → fderiv ℝ (mhdVirialTest R) x = ContinuousLinearMap.id ℝ _) := by
  let w : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x => mhdVirialBump x • x
  have hw : ContDiff ℝ 2 w := mhdVirialBump.contDiff.smul contDiff_id
  have hwc : HasCompactSupport w := mhdVirialBump.hasCompactSupport.smul_right
  have hdc : HasCompactSupport (fderiv ℝ w) := hwc.fderiv ℝ
  have hcont : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hdc.exists_bound_of_continuous hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro R hR x
  have hscale : fderiv ℝ (mhdVirialTest R) x = fderiv ℝ w (R⁻¹ • x) := by
    change fderiv ℝ (R • fun y => w (R⁻¹ • y)) x = _
    rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul]
  rw [hscale]
  constructor
  · exact (hC _).trans (le_max_left _ _)
  · intro hx
    have hball : R⁻¹ • x ∈ Metric.ball (0 : Fin 3 → ℝ) mhdVirialBump.rIn := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul, div_lt_iff₀ hR]
      change ‖x‖ < 1 * R
      simpa using hx
    have hwid : w =ᶠ[𝓝 (R⁻¹ • x)] id := by
      filter_upwards [mhdVirialBump.eventuallyEq_one_of_mem_ball hball] with y hy
      change mhdVirialBump y = 1 at hy
      simp [w, hy]
    rw [hwid.fderiv_eq, (hasFDerivAt_id _).fderiv]

/-- No isolated classical equilibrium with nonnegative pressure and finite
integrated stress. The row divergence equation is the static momentum law. -/
theorem mhd_no_confinement_of_classical_integrable_stress
    (μ : ℝ) (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hμ : 0 < μ) (hp : 0 ≤ᵐ[volume] p)
    (hT : ∀ i j, Differentiable ℝ (fun x => mhdStress μ (p x) (B x) i j))
    (hInt : ∀ i j, Integrable (fun x => mhdStress μ (p x) (B x) i j))
    (hEq : ∀ x i, ∑ j, fderiv ℝ (fun y => mhdStress μ (p y) (B y) i j)
      x (Pi.single j 1) = 0) :
    ∀ᵐ x ∂volume, p x = 0 ∧ ∀ i, B x i = 0 := by
  let T := fun i j x => mhdStress μ (p x) (B x) i j
  let R := fun n : ℕ => (n : ℝ) + 1
  let D := fun n x i j => (fderiv ℝ (mhdVirialTest (R n)) x (Pi.single j 1)) i
  let F := fun n x => ∑ i, ∑ j, T i j x * D n x i j
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  obtain ⟨C, hC, hD⟩ := mhd_virial_test_derivative_bounds
  let bound := fun x => ∑ i, ∑ j, |T i j x| * C
  have hb : Integrable bound := by
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hInt i j).abs.mul_const C
  have hdom (n : ℕ) (x : Fin 3 → ℝ) : |F n x| ≤ bound x := by
    have hentry (i j : Fin 3) : |D n x i j| ≤ C := by
      rw [← Real.norm_eq_abs]
      change ‖(fderiv ℝ (mhdVirialTest (R n)) x (Pi.single j 1)) i‖ ≤ C
      refine (norm_le_pi_norm _ _).trans ((ContinuousLinearMap.le_opNorm
        (fderiv ℝ (mhdVirialTest (R n)) x) (Pi.single j 1)).trans ?_)
      simpa [Pi.norm_single] using (hD (R n) (hR n) x).1
    calc
      |F n x| ≤ ∑ i, |∑ j, T i j x * D n x i j| := by
        simpa only [F, Real.norm_eq_abs] using
          (norm_sum_le Finset.univ (fun i : Fin 3 => ∑ j, T i j x * D n x i j))
      _ ≤ bound x := by
        apply Finset.sum_le_sum
        intro i _
        refine (show |∑ j, T i j x * D n x i j| ≤ ∑ j, |T i j x * D n x i j| by
          simpa only [Real.norm_eq_abs] using
            (norm_sum_le Finset.univ (fun j : Fin 3 => T i j x * D n x i j))).trans ?_
        exact Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)
  have hcontinuous (n : ℕ) : Continuous (F n) := by
    have hGrad := (mhd_virial_test_contDiff (R n)).continuous_fderiv (by norm_num)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hT i j).continuous.mul ((continuous_apply i).comp (hGrad.clm_apply continuous_const))
  have hFin (n : ℕ) : Integrable (F n) :=
    hb.mono' (hcontinuous n).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hdom n x)
  have hweak (n : ℕ) : ∫ x, F n x = 0 := by
    let a : Fin 3 → ℝ := fun _ => -(3 * R n)
    let b : Fin 3 → ℝ := fun _ => 3 * R n
    let v := fun i x => mhdVirialTest (R n) x i
    have hab : a ≤ b := fun i => by dsimp [a, b]; linarith [hR n]
    have hv (i : Fin 3) : Differentiable ℝ (v i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiable.comp
        ((mhd_virial_test_contDiff (R n)).differentiable (by norm_num))
    have he (x : Fin 3 → ℝ) (i j : Fin 3) :
        fderiv ℝ (v i) x (Pi.single j 1) = D n x i j := by
      have hpj := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt).comp
        x (((mhd_virial_test_contDiff (R n)).differentiable (by norm_num)) x).hasFDerivAt
      exact congrArg (fun q : (Fin 3 → ℝ) →L[ℝ] ℝ => q (Pi.single j 1)) hpj.fderiv
    have hface (i j : Fin 3) (y : Fin 2 → ℝ) :
        v i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (a j) y) = 0 ∧ v i (Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (b j) y) = 0 := by
      constructor
      · have hn := norm_le_pi_norm (Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (a j) y) j
        rw [Fin.insertNth_apply_same] at hn
        have hz : 2 * R n ≤ ‖Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (a j) y‖ := by
          exact (show 2 * R n ≤ 3 * R n from by linarith [hR n]).trans
            (by simpa [a, Real.norm_eq_abs, abs_mul, abs_of_pos (hR n)] using hn)
        simp [v, mhd_virial_test_eq_zero _ (hR n) _ hz]
      · have hn := norm_le_pi_norm (Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (b j) y) j
        rw [Fin.insertNth_apply_same] at hn
        have hz : 2 * R n ≤ ‖Fin.insertNth (α := fun _ : Fin 3 => ℝ) j (b j) y‖ := by
          exact (show 2 * R n ≤ 3 * R n from by linarith [hR n]).trans
            (by simpa [b, Real.norm_eq_abs, abs_mul, abs_of_pos (hR n)] using hn)
        simp [v, mhd_virial_test_eq_zero _ (hR n) _ hz]
    have hout (x : Fin 3 → ℝ) (hx : x ∉ Icc a b) : F n x = 0 := by
      have hx' : x ∈ (Icc a b)ᶜ := hx
      have heq : mhdVirialTest (R n) =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx'] with y hy
        apply mhd_virial_test_eq_zero _ (hR n)
        by_contra! hsmall
        apply hy
        constructor
        · intro i
          have h := norm_le_pi_norm y i
          rw [Real.norm_eq_abs] at h
          dsimp [a]
          linarith [(abs_le.mp (h.trans hsmall.le)).1, hR n]
        · intro i
          have h := norm_le_pi_norm y i
          rw [Real.norm_eq_abs] at h
          dsimp [b]
          linarith [(abs_le.mp (h.trans hsmall.le)).2, hR n]
      have hz : fderiv ℝ (mhdVirialTest (R n)) x = 0 := by
        rw [heq.fderiv_eq, fderiv_const_apply]
      simp [F, D, hz]
    have hbox : ∫ x in Icc a b, F n x = 0 := by
      have hh := mhd_classical_stress_weak_box a b hab T v hT hv hEq hface
        (by simpa only [he] using (hFin n).integrableOn (s := Icc a b))
      simpa only [he] using hh
    have hind : (Icc a b).indicator (F n) = F n := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp [hx]
      · simp [hx, hout x hx]
    rwa [← integral_indicator measurableSet_Icc, hind] at hbox
  apply mhd_no_confinement_of_cutoff_tests volume μ p B hμ hp D
    (bound := bound) (hb := hb)
  · exact Eventually.of_forall fun x => by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop ‖x‖] with n hn
      have hinside : ‖x‖ < R n := by dsimp [R]; linarith
      intro i j
      dsimp only [D]
      rw [(hD (R n) (hR n) x).2 hinside]
      simp [Pi.single_apply, eq_comm]
  · exact fun n => Eventually.of_forall (hdom n)
  · exact fun n => (hcontinuous n).aestronglyMeasurable
  · exact integrable_finsetSum _ fun i _ => hInt i i
  · exact hweak

end Coelestis.Plasma
