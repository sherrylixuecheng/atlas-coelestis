import Coelestis.QuantumFieldTheory.MonotoneGaugeSlice

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : ∃! t : ℝ, t ∈ Set.Icc (-1) 1 ∧ t = 0 := by
  simpa using monotone_gauge_slice_unique id (-1) 1 (by norm_num)
    continuous_id.continuousOn (strictMono_id.strictMonoOn (Set.Icc (-1 : ℝ) 1)) (by norm_num) (by norm_num)

end Coelestis.QuantumFieldTheory
