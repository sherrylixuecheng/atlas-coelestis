import CoelestisStatements.CriticalPhenomena.IsingFiniteTransferSpectrum

/-! CP-05 smoke test for the finite diagonal transfer-spectrum assembly. -/

set_option autoImplicit false
open Matrix
open scoped BigOperators
namespace Coelestis.CriticalPhenomena

example :
    Matrix.trace ((1 : Matrix (Fin 1) (Fin 1) ℝ) ^ 0) =
      ∑ i : Fin 1, (1 : ℝ) ^ 0 := by
  simp

#check ising_trace_power_eq_sum_diagonal_spectrum
#check ising_symmetric_transfer_trace_power_of_kaufman
#check ising_width_two_parent_spectrum
#check ising_width_two_rate_characteristic
#check ising_width_two_rate_strictly_above_aligned
#check ising_width_two_rate_strictly_above_opposed
#check ising_width_two_rate_unique_above_aligned
#check ising_finite_transfer_sector_spectral_assembly
#check ising_trace_power_eq_sector_spectrum
#check ising_torus_partition_eq_kaufman_spectrum

example :
    (isingWidthTwoRate 0 - (Real.exp (4 * (0 : ℝ)) + 1)) *
        (isingWidthTwoRate 0 - (Real.exp (-4 * (0 : ℝ)) + 1)) = 4 := by
  simpa using ising_width_two_rate_characteristic 0

#check ising_trace_power_eq_sector_spectrum

#check ising_trace_power_nonnegative_of_nonnegative_spectrum

#check ising_finite_width_pressure_exists

#check ising_finite_width_pressure_zero_coupling

#check ising_finite_width_pressure_eq_positive_rate

#check ising_finite_width_positive_rate_pressure_unique

end Coelestis.CriticalPhenomena
