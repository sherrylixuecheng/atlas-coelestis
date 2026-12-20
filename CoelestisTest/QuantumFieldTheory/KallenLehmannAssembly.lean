import Coelestis.QuantumFieldTheory.KallenLehmannAssembly

/-! Restricted assembly smoke test for QF-20. -/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.QuantumFieldTheory

#check kl_recovered_shell_pairing
#check kl_recovered_no_spacelike_weight
#check kl_no_negative_mass_closure
#check kl_recovered_shell_parent_assembly
#check kl_recovered_shell_massless_atom_closure

example : True := by
  trivial

example (ρ : Measure ℝ) (hNo : ρ (Set.Iio 0) = 0) :
    ρ (Set.Iic 0) = ρ ({0} : Set ℝ) := by
  exact kl_no_negative_mass_closure ρ hNo

example (ρ : Measure ℝ) (hNo : ρ (Set.Iio 0) = 0) :
    ρ (Set.Ioi 0) + ρ ({0} : Set ℝ) = ρ Set.univ := by
  exact kl_no_negative_mass_positive_plus_atom_split ρ hNo

#check kl_recovered_massless_positive_split

#check kl_no_negative_mass_massless_atom_iff

#check kl_no_negative_mass_strictly_positive_support_iff

#check kl_no_negative_mass_positive_plus_atom_split

end Coelestis.QuantumFieldTheory
