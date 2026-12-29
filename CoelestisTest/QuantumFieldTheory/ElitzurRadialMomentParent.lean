import CoelestisStatements.QuantumFieldTheory.ElitzurRadialMomentParent
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The uniform estimate applies to a normal radial reference and a fixed,
nonzero hopping parameter, at every volume and every marked site. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory YangMills YangMills.Strong Coelestis.QuantumFieldTheory
open scoped ENNReal NNReal

example {g : GaugeGroup} (ν : Measure g.image) [IsProbabilityMeasure ν] :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (v : Site l) (k : ℕ),
      (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
        ∂((radialHiggsGibbs ν (gaussianReal 0 1) 1 1 1 1).map (radialHiggsLift v))) ≤ C := by
  obtain ⟨C, hC⟩ := radial_higgs_uniform_first_moment ν (gaussianReal 0 1) 1 1 1 1 1 one_pos
  exact ⟨C, fun l v k => (hC l 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num)).2 v k⟩
