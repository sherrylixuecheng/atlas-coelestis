import CoelestisStatements.QuantumFieldTheory.SchwingerDiracFourScattering

/-!
# QF-235 · Incoming solutions of the four-component Schwinger Dirac equation

For real mass and momenta and a positive constant longitudinal sweep, the
chiral Fourier Dirac equation has a global solution with unit norm at time
zero, vanishing incoming positive-energy weight, and outgoing Schwinger
occupation. A fixed unitary lifts an incoming two-component mode padded with
an empty second spin channel. The four-spinor occupation theorem then gives
the outgoing limit. The result concerns trajectories and their energy weights.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A normalized incoming negative-energy four-spinor exists for every
positive sweep rate and real mass and momenta, with the Schwinger outgoing
positive-energy weight. -/
theorem schwinger_dirac_four_exists_incoming (b k m px py : ℝ) (hb : 0 < b) :
    ∃ ψ : ℝ → Fin 4 → ℂ, IsSchwingerDiracFourMode b k m px py ψ ∧
      schwingerDiracFourNormSq (ψ 0) = 1 ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
        atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
        atTop (𝓝 (Real.exp (-Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b))) := by
  sorry

end Coelestis.QuantumFieldTheory
