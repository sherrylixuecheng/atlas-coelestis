import CoelestisStatements.AdvancedQuantum.MagneticFluxRing
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.Int.Interval

/-!
# Spectrum of the magnetic ring in integer Fourier coordinates (QA-11 supplement)

On square-summable coefficients, take the maximal domain on which multiplication
by the dimensionless ring energies remains square summable. At a mode energy a
single Fourier coefficient gives a nonzero eigenvector. Away from the mode
energies the denominators have a positive uniform lower bound: they grow outside
a finite interval of indices, and the remaining nonzero distances have a positive
minimum. Coordinate division gives the bounded inverse. The position-space
Fourier-domain equivalence and planar scattering remain separate.
-/

open scoped ENNReal

namespace Coelestis.AdvancedQuantum

set_option autoImplicit false


/-- Ring Hamiltonian energy indexed by the integer Fourier mode. -/
noncomputable def abRingEnergy (flux : ℝ) (n : ℤ) : ℂ :=
  (((n : ℝ) - flux) ^ 2 : ℝ)

/-- A complex parameter off the mode energies is uniformly separated from all of them. -/
theorem abRingEnergy_uniform_gap (flux : ℝ) (z : ℂ) (hz : ∀ n, z ≠ abRingEnergy flux n) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ n, gap ≤ ‖abRingEnergy flux n - z‖ := by
  sorry

/-- On the maximal square-summable domain, a parameter is outside the
mode spectrum exactly when the inhomogeneous equation has a unique
solution for every square-summable source, with a uniform norm bound. -/
theorem abRingEnergy_resolvent_iff (flux : ℝ) (z : ℂ) :
    z ∉ Set.range (abRingEnergy flux) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : lp (fun _ : ℤ => ℂ) 2,
        ∃! u : lp (fun _ : ℤ => ℂ) 2,
          Memℓp (fun n => abRingEnergy flux n * u n) 2 ∧
          (∀ n, (abRingEnergy flux n - z) * u n = f n) ∧ ‖u‖ ≤ C * ‖f‖ := by
  sorry

end Coelestis.AdvancedQuantum
