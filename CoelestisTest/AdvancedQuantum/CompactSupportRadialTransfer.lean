import Coelestis.AdvancedQuantum.CompactSupportRadialTransfer

/-! Threshold generator and nontrivial initial radial data for QA-07. -/

open scoped Matrix

namespace Coelestis.AdvancedQuantum

example : radialTransferGenerator 3 0 1 0 = 3 := by
  norm_num [radialTransferGenerator]

example : radialLayerProduct 0 [(3, 2), (1, 4)] *ᵥ ![(0 : ℂ), 1] ≠ 0 := by
  apply radial_layer_product_ne_zero
  intro h
  have := congrFun h (1 : Fin 2)
  norm_num at this

end Coelestis.AdvancedQuantum
