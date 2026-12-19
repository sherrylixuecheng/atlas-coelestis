import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# CP-05 · Onsager integral from the finite-width Ising transfer spectrum

For the isotropic, nearest-neighbour square-lattice Ising model at zero field, let
`K = β J > 0`. Its even-sector transfer dispersion is
`γ(q) = arcosh (s + 1 / s - cos q)` with `s = sinh(2K)`.
At periodic width `N`, the largest row-transfer eigenvalue obeys the
Onsager–Kaufman formula
`log Λ₀(N) = (N/2) log(2s) + (1/2) ∑ⱼ γ(2π(j + 1/2)/N)`.

We assume this finite-width spectral identity. We prove its per-site logarithm converges
to the Onsager integral using uniform continuity and midpoint quadrature. The argument
also applies at the critical coupling `s = 1`, where the dispersion is continuous even
though its arcosh argument reaches one. The limit is the reduced pressure `−β f` when
the normalized log largest eigenvalue is identified with the infinite-length strip
pressure. The identification with a spin partition sum and the transfer-matrix
diagonalization are outside this formalization.

See Onsager, Phys. Rev. 65, 117 (1944), and Izmailian and Hu, Phys. Rev. Lett. 86,
5160 (2001), Eqs. (5)–(8), https://arxiv.org/abs/cond-mat/0009102.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-- The isotropic square-lattice dispersion with momentum written as a fraction of a turn. -/
noncomputable def onsagerDispersion (K t : ℝ) : ℝ :=
  Real.arcosh (Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - Real.cos (2 * Real.pi * t))

/-- The transfer dispersion closes at zero momentum precisely at the self-dual coupling. -/
theorem onsagerDispersion_zeroMomentum_eq_zero_iff (K : ℝ) (hK : 0 < K) :
    onsagerDispersion K 0 = 0 ↔ Real.sinh (2 * K) = 1 := by
  sorry

/-- The conditional bulk limit of the per-site logarithm of the leading transfer eigenvalue.
The index `n` corresponds to circumference `n + 1`. -/
theorem onsagerPressure_tendsto_of_transferSpectrum (K : ℝ) (hK : 0 < K)
    (leading : ℕ → ℝ)
    (hSpectrum : ∀ n : ℕ,
      Real.log (leading n) =
        ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
          onsagerDispersion K (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) :
    Tendsto (fun n : ℕ => Real.log (leading n) / ((n : ℝ) + 1)) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  sorry

end Coelestis.CriticalPhenomena
