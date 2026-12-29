import Coelestis.CriticalPhenomena.IsingKaufmanModes

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (u : Fin 1 → Fin 2 → ℂ) :
    isingKaufmanForward (w := 0) 0 u = -u 0 ∧
    isingKaufmanBackward (w := 0) 0 u = -u 0 := by
  simp [isingKaufmanForward, isingKaufmanBackward]

example : (isingKaufmanSpatial 0 criticalCoupling).HasEigenvalue
    (Real.exp (Real.arcosh 3) : ℂ) := by
  have h := (ising_kaufman_spatial_eigenvalues 0 criticalCoupling criticalCoupling_pos 0).1
  rw [onsagerDispersion, sinh_two_mul_criticalCoupling, show isingKaufmanMomentum (w := 0) 0 =
    1 / 2 by norm_num [isingKaufmanMomentum], show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    Real.cos_pi] at h
  norm_num at h
  rw [Complex.ofReal_exp]
  exact h

end Coelestis.CriticalPhenomena
