import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Dominated convergence in `L²` -/

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- If complex-valued functions are pointwise dominated by a fixed square-integrable ENNReal
majorant and converge pointwise to zero, then their real `L²` seminorms converge to zero. -/
theorem tendsto_eLpNorm_two_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℝ → α → ℂ) (t₀ : ℝ) (hmeas : ∀ t : ℝ, AEMeasurable (u t) μ)
    (b : α → ℝ≥0∞) (hb : ∫⁻ p, b p ^ (2 : ℝ) ∂ μ ≠ ⊤)
    (hdom : ∀ (t : ℝ) (p : α), ‖u t p‖ₑ ≤ b p)
    (hlim : ∀ p : α, Tendsto (fun t : ℝ => u t p) (nhds t₀) (nhds 0)) :
    Tendsto (fun t : ℝ => (eLpNorm (u t) 2 μ).toReal) (nhds t₀) (nhds 0) := by
  have hI : Tendsto (fun t : ℝ => ∫⁻ p, ‖u t p‖ₑ ^ (2 : ℝ) ∂ μ) (nhds t₀) (nhds 0) := by
    refine tendsto_iff_seq_tendsto.2 fun v hv => ?_
    have hmeas' : ∀ n : ℕ, AEMeasurable (fun p : α => ‖u (v n) p‖ₑ ^ (2 : ℝ)) μ := fun n =>
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hmeas (v n)).enorm
    have hbound : ∀ n : ℕ,
        (fun p : α => ‖u (v n) p‖ₑ ^ (2 : ℝ)) ≤ᵐ[μ] fun p : α => b p ^ (2 : ℝ) := fun n =>
      Filter.Eventually.of_forall fun p =>
        ENNReal.rpow_le_rpow (hdom (v n) p) (by norm_num)
    have hptw : ∀ᵐ p ∂ μ, Tendsto (fun n : ℕ => ‖u (v n) p‖ₑ ^ (2 : ℝ)) atTop
        (nhds ((fun _ : α => (0 : ℝ≥0∞)) p)) := by
      refine Filter.Eventually.of_forall fun p => ?_
      have hu : Tendsto (fun n : ℕ => u (v n) p) atTop (nhds 0) := (hlim p).comp hv
      have h0 : Tendsto (fun n : ℕ => ‖u (v n) p‖ₑ) atTop (nhds 0) := by
        have hc : Tendsto (fun z : ℂ => ‖z‖ₑ) (nhds (0 : ℂ)) (nhds ‖(0 : ℂ)‖ₑ) :=
          continuous_enorm.tendsto _
        simpa [Function.comp_def] using hc.comp hu
      have h1 := h0.ennrpow_const (2 : ℝ)
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
      exact h1
    have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence'
      (μ := μ) (bound := fun p : α => b p ^ (2 : ℝ)) hmeas' hbound hb hptw
    simpa [Function.comp_def] using hconv
  have heq : ∀ t : ℝ, eLpNorm (u t) 2 μ
      = (∫⁻ p, ‖u t p‖ₑ ^ (2 : ℝ) ∂ μ) ^ (1 / (2 : ℝ)) := by
    intro t
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      (hmeas t).aestronglyMeasurable]
    norm_num
  simp only [heq]
  have h2 := hI.ennrpow_const (1 / (2 : ℝ))
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  have h3 := (ENNReal.tendsto_toReal (by simp)).comp h2
  simpa [Function.comp_def] using h3

end MeasureTheory
