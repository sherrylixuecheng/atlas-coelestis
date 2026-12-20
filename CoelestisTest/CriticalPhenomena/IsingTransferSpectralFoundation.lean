import Coelestis.CriticalPhenomena.IsingTransferSpectralFoundation

set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

example (ι : Type*) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) : A.trace = ∑ j, (hA.eigenvalues j : ℝ) := by
  exact (ising_finite_spectral_foundation A hA).2

end Coelestis.CriticalPhenomena
