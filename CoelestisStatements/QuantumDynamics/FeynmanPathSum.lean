import FQChem.Dynamics.DigitalAlgorithms.LieTrotter
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Finite-configuration time-sliced path sum (QD-09)

Fix a finite configuration basis. The matrix element of repeated short-time
propagation is a sum over all intermediate configurations of the product of
the individual transition amplitudes. Splitting a time-independent Hermitian
Hamiltonian into a kinetic matrix and a real diagonal potential gives a
phase-weighted path sum. As the time step shrinks at fixed total time, this
sum tends to the corresponding matrix element of the exact propagator.

The proof expands matrix multiplication and applies the Lie–Trotter formula
(QD-08.1). Units use ℏ = 1. The configuration basis is kept fixed at every
refinement; the continuous-space oscillatory integral is outside this setting.
-/

namespace Coelestis.QuantumDynamics

open Filter
open scoped BigOperators Matrix.Norms.Operator Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum over all paths with `n` intermediate configurations, from `initial` to
`final`. The row of a one-step kernel is its destination. -/
noncomputable def timeSlicedPathSum (step : Matrix ι ι ℂ) (n : ℕ)
    (final initial : ι) : ℂ :=
  ∑ intermediate : Fin n → ι,
    let path : Fin (n + 2) → ι := Fin.cons initial (Fin.snoc intermediate final)
    ∏ j : Fin (n + 1), step (path j.succ) (path j.castSucc)

/-- The sum over intermediate configurations is an entry of the repeated kernel. -/
theorem timeSlicedPathSum_eq_pow (step : Matrix ι ι ℂ) (n : ℕ)
    (final initial : ι) :
    timeSlicedPathSum step n final initial = (step ^ (n + 1)) final initial := by
  sorry

/-- For a kinetic matrix and a real diagonal potential, a split slice weights
propagation from each source configuration by its potential phase. -/
noncomputable def kineticPotentialSlice (kinetic : Matrix ι ι ℂ) (potential : ι → ℝ)
    (δ : ℝ) : Matrix ι ι ℂ :=
  fun dest src =>
    NormedSpace.exp ((-(δ : ℂ) * Complex.I) • kinetic) dest src *
      Complex.exp (-(δ : ℂ) * Complex.I * (potential src : ℂ))

/-- At fixed total time, increasing the number of time slices recovers the
propagator matrix element for the finite-dimensional Hamiltonian. -/
theorem tendsto_timeSlicedPathSum [Nonempty ι]
    (kinetic : Matrix ι ι ℂ) (potential : ι → ℝ) (time : ℝ)
    (_hKinetic : kinetic.IsHermitian) (final initial : ι) :
    Tendsto (fun n : ℕ =>
      timeSlicedPathSum (kineticPotentialSlice kinetic potential (time / (n + 1 : ℕ))) n
        final initial) atTop
      (𝓝 (NormedSpace.exp ((-(time : ℂ) * Complex.I) •
        (kinetic + Matrix.diagonal fun i => (potential i : ℂ))) final initial)) := by
  sorry

end Coelestis.QuantumDynamics
