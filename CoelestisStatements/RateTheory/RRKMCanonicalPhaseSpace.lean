import CoelestisStatements.RateTheory.RRKMReactantDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# RT-07 · Canonical averaging of the harmonic phase-space RRKM rate

The reactant has (n+1) independent harmonic modes of positive masses and frequencies.
For every measurable energy observable, integration against reactant phase volume equals
integration against the harmonic density of states on the positive energy axis. The density uses
unit phase cells here because the cell normalization cancels from the canonical quotient.

The one-way flux rate through the planar transition-state surface has (n) transverse harmonic
modes, a positive reaction-coordinate mass, a positive threshold, and a positive phase-cell constant.
Integrating this rate against the reactant Boltzmann distribution gives the Arrhenius expression.
The proof uses the harmonic sublevel volumes to identify the pushforward measure, then applies
the microcanonical flux and thermal averaging theorems. Microcanonical equilibration, a
separable reaction coordinate and no recrossing are the physical conditions for interpreting the
flux as a reaction rate. Quantum counting, tunnelling and collisional fall-off lie outside this model.

Catalogue id: RT-07. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set

/-- Integrate a measurable energy observable over harmonic reactant phase space by weighting
the energy integral with the classical density of states in unit phase cells. -/
theorem harmonic_phaseSpace_integral_energy {n : ℕ} (μ ν : Fin (n + 1) → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ z, F (harmonicHamiltonian μ ν z)) =
      ∫ E in Ioi (0 : ℝ), classicalDensity 1 ν E * F E := by
  sorry

/-- The Boltzmann average of the classical one-way phase-space flux rate over harmonic reactant
phase space is the Arrhenius rate. -/
theorem tsPhaseSpaceRate_harmonic_canonical_average {n : ℕ} (hn : 0 < n) (m h E₀ : ℝ)
    (μ ν : Fin (n + 1) → ℝ) (μts νts : Fin n → ℝ) (hm : 0 < m) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hμts : ∀ i, 0 < μts i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    (∫ z, tsPhaseSpaceRate m h E₀ (harmonicHamiltonian μts νts)
        (deriv (phaseSpaceCount h (harmonicHamiltonian μ ν))) (harmonicHamiltonian μ ν z) *
        Real.exp (-harmonicHamiltonian μ ν z / (kB * T))) /
      (∫ z, Real.exp (-harmonicHamiltonian μ ν z / (kB * T))) =
      ((∏ i, ν i) / ∏ i, νts i) * Real.exp (-E₀ / (kB * T)) := by
  sorry

end Coelestis.RateTheory
