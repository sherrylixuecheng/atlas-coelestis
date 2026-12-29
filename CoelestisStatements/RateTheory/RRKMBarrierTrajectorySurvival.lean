import CoelestisStatements.RateTheory.RRKMFluxDerivation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# RT-07 · Initial flux and survival at a classical inverted parabolic barrier

A Hamiltonian trajectory evolves without friction or thermalization after its initial
canonical Gibbs sample. The reactant initial sample is confined to the coordinate
slab `[-L,0)`; motion follows the full real-line inverted parabola. The turning
criterion for the actual trajectory gives one-way first crossings and an exact
Gibbs-weighted crossing fraction. The right derivative of that fraction at zero
equals the normalized canonical surface flux, with its Boltzmann barrier factor.
The initial population with nonpositive momentum is a positive permanent survivor
cohort, so the survival over all positive times cannot be a single exponential.

This is an explicit one-coordinate dynamical model. Its initial slab restricts the
sampling, and no reflection at the slab's left boundary is imposed. The result
separates instantaneous flux from lifetime kinetics in this model. General RRKM
ergodicity and microcanonical redistribution are outside this setting.

Catalogue id: RT-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology

namespace Coelestis.RateTheory

/-- Inverted parabolic potential, measured from its value at the initial slab's left endpoint. -/
def rrkmBarrierPotential (m ω L q : ℝ) : ℝ := m * ω ^ 2 * (L ^ 2 - q ^ 2) / 2

/-- Hamiltonian of the inverted parabolic barrier at position and momentum. -/
def rrkmBarrierEnergy (m ω L q p : ℝ) : ℝ := rrkmBarrierPotential m ω L q + p ^ 2 / (2 * m)

/-- Full inertial trajectory on the real line, in position and momentum coordinates. -/
def rrkmBarrierTrajectory (m ω q p t : ℝ) : ℝ × ℝ :=
  (q * Real.cosh (ω * t) + p / (m * ω) * Real.sinh (ω * t),
    p * Real.cosh (ω * t) + m * ω * q * Real.sinh (ω * t))

/-- Initial reactant slab, with all real momenta. -/
def rrkmBarrierReactant (L : ℝ) : Set (ℝ × ℝ) := Ico (-L) 0 ×ˢ univ

/-- Initial conditions whose actual trajectory reaches the surface by time t. -/
def rrkmBarrierCrossed (m ω t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ s ∈ Icc 0 t, 0 ≤ (rrkmBarrierTrajectory m ω z.1 z.2 s).1}

/-- Canonical normalization over the actual initial reactant slab. -/
def rrkmBarrierPartition (m ω L β : ℝ) : ℝ :=
  ∫ z in rrkmBarrierReactant L, Real.exp (-β * rrkmBarrierEnergy m ω L z.1 z.2)

/-- Normalized initial Gibbs weight of a phase-space event. -/
def rrkmBarrierGibbsMass (m ω L β : ℝ) (A : Set (ℝ × ℝ)) : ℝ :=
  (∫ z in rrkmBarrierReactant L ∩ A, Real.exp (-β * rrkmBarrierEnergy m ω L z.1 z.2)) /
    rrkmBarrierPartition m ω L β

/-- Actual first-crossing fraction from the canonical initial population. -/
def rrkmBarrierReactedFraction (m ω L β t : ℝ) : ℝ :=
  rrkmBarrierGibbsMass m ω L β (rrkmBarrierCrossed m ω t)

/-- Gibbs-normalized one-way velocity flux through the dividing surface q=0. -/
def rrkmBarrierCanonicalFlux (m ω L β : ℝ) : ℝ :=
  (∫ p in Ioi (0 : ℝ), p / m * Real.exp (-β * rrkmBarrierEnergy m ω L 0 p)) /
    rrkmBarrierPartition m ω L β

/-- The explicit trajectory solves Hamilton's equations and keeps its initial energy. -/
theorem rrkm_barrier_trajectory (m ω L q p : ℝ) (hm : 0 < m) (hω : 0 < ω) :
    rrkmBarrierTrajectory m ω q p 0 = (q, p) ∧
    ∀ t : ℝ, let z := rrkmBarrierTrajectory m ω q p t
      HasDerivAt (fun s => (rrkmBarrierTrajectory m ω q p s).1) (z.2 / m) t ∧
      HasDerivAt (fun s => (rrkmBarrierTrajectory m ω q p s).2) (m * ω ^ 2 * z.1) t ∧
      rrkmBarrierEnergy m ω L z.1 z.2 = rrkmBarrierEnergy m ω L q p := by
  sorry

/-- For an initial negative position, the explicit criterion characterizes first crossing.
A zero of the position has positive momentum and is followed by strictly positive positions. -/
theorem rrkm_barrier_crossing (m ω q p : ℝ) (hm : 0 < m) (hω : 0 < ω) (hq : q < 0) :
    (∀ t : ℝ, 0 ≤ t → ((q, p) ∈ rrkmBarrierCrossed m ω t ↔
      0 < p ∧ -q ≤ p / (m * ω) * Real.tanh (ω * t))) ∧
    ∀ s : ℝ, 0 ≤ s → (rrkmBarrierTrajectory m ω q p s).1 = 0 →
      0 < (rrkmBarrierTrajectory m ω q p s).2 ∧
      ∀ t : ℝ, s < t → 0 < (rrkmBarrierTrajectory m ω q p t).1 := by
  sorry

/-- Positive canonical normalization and the exact first-crossing integral over positive momenta. -/
theorem rrkm_barrier_gibbs_reacted_fraction (m ω L β : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hL : 0 < L) (hβ : 0 < β) :
    0 < rrkmBarrierPartition m ω L β ∧ rrkmBarrierGibbsMass m ω L β univ = 1 ∧
    rrkmBarrierReactedFraction m ω L β 0 = 0 ∧
    ∀ t : ℝ, 0 ≤ t →
      rrkmBarrierReactedFraction m ω L β t =
        (∫ p in Ioi (0 : ℝ), Real.exp (-β * (p ^ 2 / (2 * m))) *
          ∫ q in -min L (p / (m * ω) * Real.tanh (ω * t))..0,
            Real.exp (-β * rrkmBarrierPotential m ω L q)) / rrkmBarrierPartition m ω L β := by
  sorry

/-- The right initial derivative is positive and equals the actual normalized surface flux. -/
theorem rrkm_barrier_right_initial_flux (m ω L β : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hL : 0 < L) (hβ : 0 < β) :
    Tendsto (fun t => rrkmBarrierReactedFraction m ω L β t / t) (𝓝[>] 0)
      (𝓝 (rrkmBarrierCanonicalFlux m ω L β)) ∧
    rrkmBarrierCanonicalFlux m ω L β =
      Real.exp (-β * (m * ω ^ 2 * L ^ 2 / 2)) / (β * rrkmBarrierPartition m ω L β) ∧
    0 < rrkmBarrierCanonicalFlux m ω L β := by
  sorry

/-- The nonpositive-momentum half of the initial law never crosses. The actual survivor
fraction stays above one half and cannot be described by a single exponential at all times. -/
theorem rrkm_barrier_survival_not_exponential (m ω L β : ℝ)
    (hm : 0 < m) (hω : 0 < ω) (hL : 0 < L) (hβ : 0 < β) :
    rrkmBarrierGibbsMass m ω L β {z | z.2 ≤ 0} = 1 / 2 ∧
    (∀ z ∈ rrkmBarrierReactant L, z.2 ≤ 0 →
      ∀ t : ℝ, 0 ≤ t → (rrkmBarrierTrajectory m ω z.1 z.2 t).1 < 0) ∧
    (∀ t : ℝ, 0 ≤ t → 1 / 2 ≤ 1 - rrkmBarrierReactedFraction m ω L β t) ∧
    ¬ ∃ k : ℝ, ∀ t : ℝ, 0 ≤ t →
      1 - rrkmBarrierReactedFraction m ω L β t = Real.exp (-k * t) := by
  sorry

end Coelestis.RateTheory
