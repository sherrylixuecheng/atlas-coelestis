import Coelestis.CriticalPhenomena.IsingEvenRate
import Coelestis.CriticalPhenomena.KramersWannierGridDuality

/-!
# CP-05 and CP-04 · Even-sector trace estimates and the Ising critical point

The isotropic zero-field model has nearest-neighbour coupling K on the square
lattice. The pressure is the logarithm of the partition sum per site. An
estimate on the projected trace at a single square height, for arbitrarily
large even circumferences, suffices to identify its bulk limit. The estimate
can be obtained from the even sign sum of Kastening (2002), equations (37),
(46) and (48). The finite spectral identity is an explicit hypothesis.

The two seam comparisons and midpoint quadrature identify the joint torus
limit with the free-grid pressure and then with the Onsager integral.
The existing integral singularity theorem locates the failure of C².
This argument does not diagonalize the physical transfer matrix.
-/

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- The boundary seams do not change the joint pressure limit. -/
theorem ising_joint_pressure_tendsto_sqGrid (K : ℝ)
    (width height : ℕ → ℕ) (hw : Tendsto width atTop atTop) (hh : Tendsto height atTop atTop) :
    Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop (𝓝 (sqGridFreeEnergy K)) := by
  obtain ⟨P, hP⟩ := ising_joint_thermodynamic_limit K
  have hdiag := hP id id tendsto_id tendsto_id
  have hgrid := sqGrid_tendsto_freeEnergy K
  have hzero : Tendsto (fun w : ℕ => isingPeriodicPressure w w K -
      Real.log (multigraphIsingPartition (sqGridSrc w w) (sqGridTgt w w) K) /
        ((w : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun w : ℕ => 2 * |K| * (1 / ((w : ℝ) + 1))) (fun w => ?_) ?_
    · rw [Real.norm_eq_abs, isingPeriodicPressure, div_div, ← sq, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((w : ℝ) + 1) ^ 2), div_le_iff₀ (by positivity)]
      convert abs_log_torus_sub_grid w K using 1
      field_simp
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * |K|)
  have heq : P = sqGridFreeEnergy K :=
    sub_eq_zero.mp (tendsto_nhds_unique (hdiag.sub hgrid) hzero)
  rw [← heq]
  exact hP width height hw hh

/-- The even trace at square height has the same limiting pressure as the spin sum. -/
theorem ising_even_square_pressure_tendsto (K : ℝ) :
    Tendsto (fun w : ℕ => Real.log (isingEvenTrace w K (w + 1)) / ((w : ℝ) + 1) ^ 2)
      atTop (𝓝 (sqGridFreeEnergy K)) := by
  have hdiag := ising_joint_pressure_tendsto_sqGrid K id id tendsto_id tendsto_id
  have hzero : Tendsto (fun w : ℕ => Real.log (isingEvenTrace w K (w + 1)) / ((w : ℝ) + 1) ^ 2 -
      isingPeriodicPressure w w K) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun w : ℕ =>
      (Real.log 2 + 2 * |K|) * (1 / ((w : ℝ) + 1))) (fun w => ?_) ?_
    · have hw : 1 ≤ (w : ℝ) + 1 := by simp
      have hZ : 0 < isingTorusPartition w w K :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      obtain ⟨lo, hi⟩ := ising_even_trace_comparison w K w
      rw [← isingTorusPartition_eq_trace] at lo hi
      have hE : 0 < isingEvenTrace w K (w + 1) := by linarith
      let B := 2 * |K| * ((w : ℝ) + 1)
      have hB : 0 ≤ B := by unfold B; positivity
      have upper := Real.log_le_log hE (hi.trans (mul_le_mul_of_nonneg_right
        (show 1 + Real.exp B ≤ 2 * Real.exp B by
          linarith [Real.one_le_exp_iff.mpr hB]) hZ.le))
      have lower := Real.log_le_log hZ lo
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hE.ne'] at lower
      rw [Real.log_mul (by positivity) hZ.ne', Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (Real.exp_pos _).ne', Real.log_exp] at upper
      rw [Real.norm_eq_abs, isingPeriodicPressure, div_div, ← sq, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((w : ℝ) + 1) ^ 2), div_le_iff₀ (by positivity)]
      have hs : (Real.log 2 + 2 * |K|) * (1 / ((w : ℝ) + 1)) * ((w : ℝ) + 1) ^ 2 =
          (Real.log 2 + 2 * |K|) * ((w : ℝ) + 1) := by field_simp
      rw [hs, abs_le]
      have hl := mul_le_mul_of_nonneg_left hw (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      unfold B at hB upper
      constructor <;> linarith
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (Real.log 2 + 2 * |K|)
  simpa only [id_eq, sub_add_cancel, zero_add] using hzero.add hdiag

/-- A linear error in the log trace on a cofinal set of even sizes suffices. -/
theorem sqGridFreeEnergy_of_even_trace_bound (K : ℝ) (hK : 0 < K)
    (hbound : ∃ C : ℝ, ∃ᶠ w in atTop, Even (w + 1) ∧
      |Real.log (isingEvenTrace w K (w + 1)) - ((w : ℝ) + 1) * isingEvenLogRate w K| ≤
        C * ((w : ℝ) + 1)) :
    sqGridFreeEnergy K = Real.log (2 * Real.sinh (2 * K)) / 2 +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t) := by
  obtain ⟨C, hC⟩ := hbound
  have hrate := onsagerPressure_tendsto_of_transferSpectrum K hK
    (fun w => Real.exp (isingEvenLogRate w K)) (fun w => Real.log_exp _)
  simp only [Real.log_exp] at hrate
  have hdist := ((ising_even_square_pressure_tendsto K).sub hrate).abs
  have hzero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  rw [mul_zero] at hzero
  have hle := le_of_tendsto_of_tendsto_of_frequently hdist hzero (hC.mono fun w hw => by
    have hp : (0 : ℝ) < (w : ℝ) + 1 := by positivity
    rw [show isingEvenLogRate w K / ((w : ℝ) + 1) =
      ((w : ℝ) + 1) * isingEvenLogRate w K / ((w : ℝ) + 1) ^ 2 by field_simp,
      ← sub_div, abs_div, abs_of_pos (pow_pos hp 2), div_le_iff₀ (pow_pos hp 2)]
    convert hw.2 using 1
    field_simp)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- The sign sum gives a linear log error by counting sign choices. -/
theorem ising_even_square_trace_bound_of_sign_sum (K : ℝ) (hK : 0 < K)
    (hspec : ∃ᶠ w in atTop, Even (w + 1) ∧
      isingEvenTrace w K (w + 1) = isingEvenSignSum w K (w + 1)) :
    ∃ C : ℝ, ∃ᶠ w in atTop, Even (w + 1) ∧
      |Real.log (isingEvenTrace w K (w + 1)) - ((w : ℝ) + 1) * isingEvenLogRate w K| ≤
        C * ((w : ℝ) + 1) := by
  refine ⟨Real.log 2, hspec.mono fun w hw => ⟨hw.1, ?_⟩⟩
  rw [hw.2]
  obtain ⟨lo, hi⟩ := ising_even_sign_sum_bounds K hK w w
  have hp := pow_pos (Real.exp_pos (isingEvenLogRate w K)) (w + 1)
  have upper := Real.log_le_log (hp.trans_le lo) hi
  have lower := Real.log_le_log hp lo
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_pow, Real.log_exp] at upper
  rw [Real.log_pow, Real.log_exp] at lower
  push_cast at upper lower
  have hC := mul_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    (show 0 ≤ (w : ℝ) + 1 by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- The periodic pressure converges to the Onsager integral for every diverging aspect sequence. -/
theorem ising_joint_onsager_of_even_sign_sum (K : ℝ) (hK : 0 < K)
    (hspec : ∃ᶠ w in atTop, Even (w + 1) ∧
      isingEvenTrace w K (w + 1) = isingEvenSignSum w K (w + 1))
    (width height : ℕ → ℕ) (hw : Tendsto width atTop atTop) (hh : Tendsto height atTop atTop) :
    Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  rw [← sqGridFreeEnergy_of_even_trace_bound K hK
    (ising_even_square_trace_bound_of_sign_sum K hK hspec)]
  exact ising_joint_pressure_tendsto_sqGrid K width height hw hh

/-- The unique positive failure of twice continuous differentiability follows from the trace estimate. -/
theorem sqGridFreeEnergy_critical_of_even_trace_bound
    (hbound : ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∃ᶠ w in atTop, Even (w + 1) ∧
      |Real.log (isingEvenTrace w K (w + 1)) - ((w : ℝ) + 1) * isingEvenLogRate w K| ≤
        C * ((w : ℝ) + 1))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  exact sqGridFreeEnergy_onsager_critical_iff
    (fun x hx => sqGridFreeEnergy_of_even_trace_bound x hx (hbound x hx)) hK

/-- Only the even sign sum on a cofinal set of squares is required at each coupling. -/
theorem sqGridFreeEnergy_critical_of_even_sign_sum
    (hspec : ∀ K : ℝ, 0 < K → ∃ᶠ w in atTop, Even (w + 1) ∧
      isingEvenTrace w K (w + 1) = isingEvenSignSum w K (w + 1))
    {K : ℝ} (hK : 0 < K) :
    (¬ ContDiffAt ℝ 2 sqGridFreeEnergy K) ↔ K = criticalCoupling := by
  exact sqGridFreeEnergy_critical_of_even_trace_bound
    (fun x hx => ising_even_square_trace_bound_of_sign_sum x hx (hspec x hx)) hK

end Coelestis.CriticalPhenomena
