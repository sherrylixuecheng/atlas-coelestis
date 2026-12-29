import CoelestisStatements.AMOPhysics.WeisskopfWignerMemoryLimit

/-! # AM-07 · Local limit of a causal memory term · witnesses and known values. -/

set_option autoImplicit false

open Filter MeasureTheory Set Topology Coelestis.AMOPhysics

example : Tendsto (fun l : ℝ => ∫ s in Ioc (0 : ℝ) 1,
    l • (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (l * s) * (1 : ℂ))
    atTop (𝓝 ((∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator
      (fun _ => (1 : ℂ)) u) * 1)) := by
  apply weisskopfWigner_memory_limit _ (fun _ => 1) 1 1 one_pos
  · exact (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤) (C := (1 : ℂ))).integrable_indicator
      measurableSet_Ioc |>.integrableOn
  · exact continuous_const
  · simp

example : (∫ u in Ioi (0 : ℝ), (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) u) = 1 := by
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]
  simp
