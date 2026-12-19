import Mathlib

/-!
# PL-13 · Growing-axis response for an integrable continuous-profile quotient

On the imaginary phase-speed axis the real susceptibility has the
factor v²/(v²+s²) multiplying the equilibrium derivative quotient
g(v)=f₀′(v)/v. For integrable g, dominated convergence gives a continuous
response with zero-speed value ∫g and limit zero at large s. Thus a
positive wavenumber squared below ∫g is attained at some s>0.
For even equilibria the imaginary part cancels by parity; the formal
result here concerns the real susceptibility. General complex phase
speeds, necessity, and the full Penrose criterion remain separate.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Filter MeasureTheory Set
open scoped Topology

/-- Real velocity susceptibility at an imaginary phase speed. -/
noncomputable def penroseImaginaryResponse (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ v : ℝ, g v * (v ^ 2 / (v ^ 2 + s ^ 2))

/-- Integral response is continuous, agrees with the threshold at zero, and decays. -/
theorem penrose_imaginary_response_limits (g : ℝ → ℝ) (hg : Integrable g) :
    Continuous (penroseImaginaryResponse g) ∧
      penroseImaginaryResponse g 0 = (∫ v, g v) ∧
      Tendsto (penroseImaginaryResponse g) atTop (𝓝 0) := by
  let F := fun (s v : ℝ) => g v * (v ^ 2 / (v ^ 2 + s ^ 2))
  have hMeas (s : ℝ) : AEStronglyMeasurable (F s) := by
    have hW : Measurable (fun v : ℝ => v ^ 2 / (v ^ 2 + s ^ 2)) := by fun_prop
    exact hg.aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hBound (s : ℝ) : ∀ᵐ v : ℝ ∂volume, ‖F s v‖ ≤ ‖g v‖ := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
    have hPos : 0 < v ^ 2 + s ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg s)
    simp only [F, norm_mul, Real.norm_of_nonneg (div_nonneg (sq_nonneg v) hPos.le)]
    exact (mul_le_mul_of_nonneg_left
      ((div_le_one₀ hPos).mpr (le_add_of_nonneg_right (sq_nonneg s))) (norm_nonneg _)).trans_eq (mul_one _)
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_of_dominated hMeas hBound hg.norm
    filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
    exact continuous_const.mul (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun s => (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg s)).ne'))
  · apply integral_congr_ae
    filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
    simp [penroseImaginaryResponse, pow_ne_zero 2 hv]
  · have hLim (v : ℝ) : Tendsto (fun s => F s v) atTop (𝓝 0) := by
      have hDen : Tendsto (fun s : ℝ => v ^ 2 + s ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
      simpa only [F, mul_zero] using (hDen.const_div_atTop (v ^ 2)).const_mul (g v)
    have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun v => ‖g v‖) (Eventually.of_forall hMeas) (Eventually.of_forall hBound) hg.norm
      (Eventually.of_forall hLim)
    change Tendsto (fun s => ∫ v, F s v) atTop (𝓝 0)
    simpa only [integral_zero] using h

/-- Any strictly positive wavenumber below the threshold has a growing-axis susceptibility root. -/
theorem penrose_continuous_imaginary_root (g : ℝ → ℝ) (hg : Integrable g)
    (k : ℝ) (hk : 0 < k) (hTh : k ^ 2 < ∫ v, g v) :
    ∃ s : ℝ, 0 < s ∧ penroseImaginaryResponse g s = k ^ 2 := by
  obtain ⟨hCont, hZero, hLim⟩ := penrose_imaginary_response_limits g hg
  have hSq : 0 < k ^ 2 := by positivity
  obtain ⟨B, hB, hLow⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hLim.eventually
    (Iio_mem_nhds hSq))).exists
  have hHigh : k ^ 2 < penroseImaginaryResponse g 0 := by rwa [hZero]
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hB.le hCont.continuousOn ⟨hLow.le, hHigh.le⟩
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, he⟩
  intro h
  rw [← h] at he
  exact hHigh.ne he.symm

end Coelestis.Plasma
