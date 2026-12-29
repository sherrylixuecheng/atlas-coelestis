import CoelestisStatements.ExcitedStates.LandauZenerExact
import CoelestisStatements.QuantumFieldTheory.SchwingerDiracMode
import CoelestisStatements.QuantumFieldTheory.SchwingerPositiveEnergyWeight
import CoelestisStatements.QuantumFieldTheory.SchwingerTransverseGrid

/-!
# QF-130 · Constant-field spinor scattering occupation

In natural units, on a two-component Dirac block with real transverse mass M,
the Hamiltonian has entries `[[p(t), M], [M, −p(t)]]` with `p(t) = k + bt` and `b > 0`.
Incoming negative energy means that the positive-band weight tends to zero
as time tends to negative infinity. Centering the crossing gives the Landau–Zener system.
Its exact scattering result yields the outgoing positive-band weight
`exp(−π M²/b)` for every normalized incoming solution. Such solutions
exist for every longitudinal momentum and transverse mass. The modeled
independent-mode grid then gives the vacuum-decay series when its occupation
is taken from this scattering limit. The many-body persistence product and
spin multiplicity are those of the existing grid model. The result concerns
the squared modulus, without phase or renormalized effective-action matching.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Constant-field two-component Dirac equations with uncentered kinetic momentum. -/
def IsSchwingerDiracMode (b k M : ℝ) (u v : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt u (-Complex.I * ((↑(k + b * t) : ℂ) * u t + M * v t)) t ∧
    HasDerivAt v (-Complex.I * ((M : ℂ) * u t - ↑(k + b * t) * v t)) t

/-- A normalized incoming negative-energy Dirac mode has the Schwinger outgoing
positive-energy occupation. -/
theorem schwinger_dirac_scattering_occupation (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIncoming : Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atBot (𝓝 0)) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atTop (𝓝 (Real.exp (-Real.pi * M ^ 2 / b))) := by
  sorry

/-- For every longitudinal momentum and transverse mass there is a normalized
Dirac mode with the incoming negative-energy boundary condition. -/
theorem schwinger_dirac_exists_incoming (b k M : ℝ) (hb : 0 < b) :
    ∃ u v : ℝ → ℂ, IsSchwingerDiracMode b k M u v ∧
      Complex.normSq (u 0) + Complex.normSq (v 0) = 1 ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
        atBot (𝓝 0) := by
  sorry

/-- In the independent-mode grid, any occupation obtained as the outgoing
positive-energy weight of an incoming Dirac mode yields the vacuum-decay series. -/
theorem schwinger_scattering_grid_vacuum_decay (b m L : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hL : 0 < L) (occupation : ℝ → ℝ → ℝ)
    (hScattering : ∀ px py : ℝ, ∃ (k : ℝ) (u v : ℝ → ℂ),
      IsSchwingerDiracMode b k (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) u v ∧
      Complex.normSq (u 0) + Complex.normSq (v 0) = 1 ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t)
        (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) (u t) (v t)) atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t)
        (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) (u t) (v t)) atTop (𝓝 (occupation px py))) :
    Tendsto (fun n : ℕ => (2 / (L * (2 * Real.pi) ^ 2)) *
      (∫ p : ℝ × ℝ,
        -Real.log ((1 - occupation (schwingerGridPoint n p.1) (schwingerGridPoint n p.2)) ^
          (schwingerLongitudinalBins b L ((n : ℝ) + 1)).card) / ((n : ℝ) + 1)))
      atTop (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  sorry

end Coelestis.QuantumFieldTheory
