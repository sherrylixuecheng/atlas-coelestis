import QFT.OS.Bridge.LocalityConverse
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-! Human reference: Osterwalder--Schrader reconstruction under the pinned
FullEuclid axioms and linear-growth condition. -/
theorem osterwalder_schrader_parent_reconstruction :=
  QFT.fullEuclid_os_wightman_full_reconstruction_of_linearGrowth
end Coelestis.QuantumFieldTheory
