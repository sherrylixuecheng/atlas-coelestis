import Coelestis.QuantumFieldTheory.QEDPauliVillarsWard
import Coelestis.QuantumFieldTheory.QEDVacuumPolarizationBeta

/-!
# QF-13 draft · Massless Euclidean QED charge from the subtracted Pauli–Villars scalar

The charge-factored, angularly reduced Euclidean tensor has auxiliary squared
masses M and 2M. At each interior Feynman parameter the radial cutoff is removed
at fixed M > 0. Compare the scalar at Q² = 1 and Q² = exp(2t), where t is log
scale relative to the reference. The massless logarithms leave 2t and the heavy
logarithms have a uniform O(1/M) remainder on the parameter interval.

The one-loop matching prescription adds the change of the charge-factored
scalar (target minus reference) to the reference inverse charge squared. The
positive square-root branch gives the charge. The beta function is the
derivative of the limiting charge on this branch. The prescription is an
input from perturbative charge renormalization. A Minkowski loop derivation
and higher-loop matching are outside this model.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

/-- Scalar density, reference minus target, after radial cutoff removal. -/
noncomputable def qedPVSubtractedDensity (t M x : ℝ) : ℝ :=
  let w := x * (1 - x)
  (1 / (2 * Real.pi ^ 2)) * (w * (qedPVRadial w M -
    qedPVRadial (Real.exp (2 * t) * w) M))

/-- Reference-subtracted Pauli–Villars scalar. -/
noncomputable def qedPVSubtractedPolarization (t M : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, qedPVSubtractedDensity t M x

/-- Charge under reference matching on the positive inverse-square branch. -/
noncomputable def qedPVRunningCharge (e₀ t M : ℝ) : ℝ :=
  (Real.sqrt (e₀⁻¹ ^ 2 - qedPVSubtractedPolarization t M))⁻¹

/-- The normalized off-diagonal cutoff tensors give the subtracted density
when the radial cutoff tends to infinity at fixed regulator masses. -/
theorem qed_pv_reference_density_radial_limit {i j : Fin 1 ⊕ Fin 3} (hij : i ≠ j)
    (q₀ q : Lorentz.Vector) (t : ℝ) {x M : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hM : 0 < M) (hq₀ : qedPVQSq q₀ = 1) (hq : qedPVQSq q = Real.exp (2 * t))
    (hoff₀ : q₀ i * q₀ j ≠ 0) (hoff : q i * q j ≠ 0) :
    Tendsto (fun Λ =>
      qedPVPolarizationCutoff q₀ i j (x * (1 - x)) M Λ / -(q₀ i * q₀ j) -
      qedPVPolarizationCutoff q i j (x * (1 - x)) M Λ / -(q i * q j))
      atTop (𝓝 (qedPVSubtractedDensity t M x)) := by
  let w := x * (1 - x)
  have hw : 0 < w := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hD₀ : 0 < w * qedPVQSq q₀ := by rw [hq₀, mul_one]; exact hw
  have hD : 0 < w * qedPVQSq q := by rw [hq]; exact mul_pos hw (Real.exp_pos _)
  have h := ((qed_pv_tensor_limit q₀ i j hD₀ hM).div_const (-(q₀ i * q₀ j))).sub
    ((qed_pv_tensor_limit q i j hD hM).div_const (-(q i * q j)))
  convert h using 2
  simp only [qedPVSubtractedDensity, hij, ite_false, zero_mul, zero_sub, hq₀, hq, mul_one]
  change (1 / (2 * Real.pi ^ 2)) * (w * (qedPVRadial w M -
    qedPVRadial (Real.exp (2 * t) * w) M)) =
      (1 / (2 * Real.pi ^ 2)) * w * -(q₀ i * q₀ j) * qedPVRadial w M / -(q₀ i * q₀ j) -
      (1 / (2 * Real.pi ^ 2)) * w * -(q i * q j) *
        qedPVRadial (w * Real.exp (2 * t)) M / -(q i * q j)
  rw [mul_comm (Real.exp (2 * t)) w]
  have hCancel (a b c : ℝ) (hb : b ≠ 0) : a * b * c / b = a * c := by
    rw [mul_right_comm a b c, mul_div_cancel_right₀ _ hb]
  rw [hCancel _ _ _ (neg_ne_zero.mpr hoff₀), hCancel _ _ _ (neg_ne_zero.mpr hoff)]
  ring

/-- The heavy-mass limit recovers the massless one-loop polarization logarithm. -/
theorem qed_pv_reference_polarization_limit (t : ℝ) :
    Tendsto (qedPVSubtractedPolarization t) atTop (𝓝 (qedPolarizationLog t)) := by
  let A (B d : ℝ) := Real.log (B + d) - Real.log B
  let H (M d : ℝ) := 2 * A M d - A (2 * M) d
  let s := Real.exp (2 * t)
  have hs : 0 < s := Real.exp_pos _
  let w (x : ℝ) := x * (1 - x)
  let C : ℝ := 1 / (2 * Real.pi ^ 2)
  let L (x : ℝ) := C * (w x * (2 * t))
  let E (M x : ℝ) := C * (w x * (H M (w x) - H M (s * w x)))
  have hA {B d : ℝ} (hB : 0 < B) (hd : 0 ≤ d) : ‖A B d‖ ≤ d / B := by
    have hf : (B + d) / B = 1 + d / B := by rw [add_div, div_self hB.ne']
    have hlog : A B d = Real.log (1 + d / B) := by
      rw [← hf, Real.log_div (add_pos_of_pos_of_nonneg hB hd).ne' hB.ne']
    have hquot : 0 ≤ d / B := div_nonneg hd hB.le
    rw [hlog, Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + d / B by linarith)]
  have hH {M d : ℝ} (hM : 0 < M) (hd : 0 ≤ d) : ‖H M d‖ ≤ 3 * (d / M) := by
    have h₂ : 0 < 2 * M := by positivity
    have hh := hA h₂ hd
    rw [show d / (2 * M) = d / M / 2 by ring] at hh
    calc
      _ ≤ ‖2 * A M d‖ + ‖A (2 * M) d‖ := norm_sub_le _ _
      _ ≤ 2 * (d / M) + d / M / 2 := by
        rw [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA hM hd) (by norm_num)) hh
      _ ≤ _ := by linarith [div_nonneg hd hM.le]
  have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ w x :=
    mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hEq (M x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      qedPVSubtractedDensity t M x = L x + E M x := by
    have hw' : 0 < w x := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hlog : Real.log (s * w x) = 2 * t + Real.log (w x) := by
      rw [Real.log_mul hs.ne' hw'.ne']
      simp [s]
    change C * (w x * (qedPVRadial (w x) M - qedPVRadial (s * w x) M)) = _
    unfold qedPVRadial L E H A
    rw [hlog]
    ring
  have hL : Continuous L := by unfold L w; fun_prop
  have hLI : IntegrableOn L (Ioo (0 : ℝ) 1) :=
    hL.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hLog : qedPolarizationLog t = ∫ x in Ioo (0 : ℝ) 1, L x := by
    unfold qedPolarizationLog L w C
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_const_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K := C * (3 * (1 + s))
  have hLim : Tendsto (fun M : ℝ => K / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hLim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hAcont (B k : ℝ) (hB : 0 < B) (hk : 0 ≤ k) :
      ContinuousOn (fun x => A B (k * w x)) (Icc (0 : ℝ) 1) := by
    unfold A
    refine (Real.continuousOn_log.comp (f := fun x => B + k * w x) ?_ ?_).sub
      continuousOn_const
    · unfold w
      fun_prop
    · intro x hx
      exact Set.mem_compl_singleton_iff.mpr
        (add_pos_of_pos_of_nonneg hB (mul_nonneg hk (hw x hx))).ne'
  have hHcont (k : ℝ) (hk : 0 ≤ k) :
      ContinuousOn (fun x => H M (k * w x)) (Icc (0 : ℝ) 1) :=
    ((hAcont M k hM hk).const_mul 2).sub (hAcont (2 * M) k (by positivity) hk)
  have hwcont : Continuous w := by unfold w; fun_prop
  have hEcont : ContinuousOn (E M) (Icc (0 : ℝ) 1) := by
    unfold E
    apply (hwcont.continuousOn.mul _).const_mul
    simpa only [Pi.sub_def, one_mul] using (hHcont 1 zero_le_one).sub (hHcont s hs.le)
  have hEI : IntegrableOn (E M) (Ioo (0 : ℝ) 1) :=
    hEcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [qedPVSubtractedPolarization,
    setIntegral_congr_fun measurableSet_Ioo (hEq M), integral_add hLI hEI,
    hLog, add_sub_cancel_left]
  have hNorm (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖E M x‖ ≤ K / M := by
    have hw₀ := hw x (Ioo_subset_Icc_self hx)
    have hw₁ : w x ≤ 1 := by
      calc
        w x ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hx.2.le (by linarith [hx.2])
        _ ≤ 1 := by linarith [hx.1]
    have hBound : ‖H M (w x) - H M (s * w x)‖ ≤ 3 * (1 + s) / M := by
      calc
        _ ≤ ‖H M (w x)‖ + ‖H M (s * w x)‖ := norm_sub_le _ _
        _ ≤ 3 * (w x / M) + 3 * (s * w x / M) :=
          add_le_add (hH hM hw₀) (hH hM (mul_nonneg hs.le hw₀))
        _ ≤ 3 * (1 / M) + 3 * (s / M) := by
          gcongr
          exact mul_le_of_le_one_right hs.le hw₁
        _ = _ := by ring
    have hC : 0 ≤ C := by dsimp [C]; positivity
    unfold E
    rw [norm_mul, Real.norm_of_nonneg hC, norm_mul, Real.norm_of_nonneg hw₀]
    calc
      _ ≤ C * (1 * (3 * (1 + s) / M)) := by gcongr
      _ = _ := by unfold K; ring
  simpa only [Real.volume_real_Ioo_of_le zero_le_one, sub_zero, mul_one] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume)
      (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1)) hNorm)

/-- On the limiting positive branch the regulated charges eventually have
positive inverse square, converge, and their limiting trajectory has the
one-loop beta function. -/
theorem qed_pv_charge_limit_beta (e₀ t : ℝ)
    (hBranch : 0 < e₀⁻¹ ^ 2 - qedPolarizationLog t) :
    (∀ᶠ M in atTop, 0 < e₀⁻¹ ^ 2 - qedPVSubtractedPolarization t M) ∧
    Tendsto (qedPVRunningCharge e₀ t) atTop (𝓝 (qedOneLoopCharge e₀ t)) ∧
    HasDerivAt (qedOneLoopCharge e₀) ((qedOneLoopCharge e₀ t) ^ 3 / (12 * Real.pi ^ 2)) t := by
  have hR := (qed_pv_reference_polarization_limit t).const_sub (e₀⁻¹ ^ 2)
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hR
  exact ⟨hR.eventually (lt_mem_nhds hBranch),
    hS.inv₀ (Real.sqrt_pos.2 hBranch).ne', qed_one_loop_beta e₀ t hBranch⟩

/-- At the reference scale, matching gives the chosen positive charge at every regulator value. -/
theorem qed_pv_running_charge_reference {e₀ : ℝ} (he₀ : 0 < e₀) (M : ℝ) :
    qedPVRunningCharge e₀ 0 M = e₀ := by
  have hP : qedPVSubtractedPolarization 0 M = 0 := by
    simp [qedPVSubtractedPolarization, qedPVSubtractedDensity]
  rw [qedPVRunningCharge, hP, sub_zero, Real.sqrt_sq (inv_nonneg.mpr he₀.le), inv_inv]

end Coelestis.QuantumFieldTheory
