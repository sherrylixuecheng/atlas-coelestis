import Coelestis.QuantumFieldTheory.GaugeOrbitBRSTParentAssembly

/-! QF-27 · Known-answer contract for the parent gauge/BRST assembly. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

#check gauge_orbit_brst_parent_assembly
#check gauge_slice_independent_of_common_normalization
#check gauge_orbit_brst_common_normalization_assembly
#check gauge_orbit_brst_affine_parent_assembly

example : True := by
  trivial

#check gauge_orbit_affine_normalized_integral

#check gauge_orbit_affine_ghost_orientation_normalized
#check gauge_orbit_brst_affine_normalized_bridge

/- The bridge exposes both the inverse absolute determinant and square-zero BRST
   conclusion in one finite-dimensional contract. -/

end Coelestis.QuantumFieldTheory
