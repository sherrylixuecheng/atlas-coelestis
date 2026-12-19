import Coelestis.AdvancedQuantum.CompactSupportJostMatching

/-! QA-07 nonzero real scattering data and a matched imaginary root. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example : radialEdgeJost 1 0 (1 : ℂ) ≠ 0 :=
  radial_edge_jost_ne_zero_real 1 0 1 (by norm_num) (Or.inl (by norm_num))

example : radialEdgeJost 1 (-2) (Complex.I * (2 : ℂ)) = 0 :=
  (radial_edge_jost_imaginary_iff 1 (-2) 2).2 (by norm_num)

example : radialEdgeJost 1 0 0 = 0 :=
  (radial_edge_jost_threshold_iff 1 0).2 rfl

end Coelestis.AdvancedQuantum
