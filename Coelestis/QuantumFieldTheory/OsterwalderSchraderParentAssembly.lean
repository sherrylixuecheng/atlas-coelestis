import QFT.OS.Bridge.LocalityConverse
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-! Human reference: Osterwalder and Schrader, Commun. Math. Phys. 31 (1973),
83--112 and 42 (1975), 281--305. This wrapper exposes the pinned upstream
all-order reconstruction under FullEuclid OS axioms and linear growth; removal
of those assumptions and non-vacuity remain outside scope. -/
theorem osterwalder_schrader_parent_reconstruction :=
  QFT.fullEuclid_os_wightman_full_reconstruction_of_linearGrowth
end Coelestis.QuantumFieldTheory
