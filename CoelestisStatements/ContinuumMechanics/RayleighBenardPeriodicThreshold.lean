import CoelestisStatements.ContinuumMechanics.RayleighBenardOnset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# FL-20 · Periodic horizontal mode selection at free-free onset

With one periodic horizontal coordinate, the allowed positive wavenumbers
are integer multiples of a given spacing. The fundamental vertical neutral
curve decreases to its continuous minimum at pi/sqrt(2) and increases
afterward. The discrete threshold is therefore the smaller neutral value at
the two neighbouring allowed wavenumbers, with the lower index clipped at
one. Higher vertical sine modes cannot lower the threshold. The resulting
threshold decides existence of a nondecaying mode of the given dispersion
relation, and the critical horizontal mode realizes actual free-free
vertical sine profiles.

The horizontal wavenumber quantization is a supplied input. The statement
does not derive a nonlinear instability or treat several horizontal
periods. For the free-free neutral curve see Rayleigh (1916),
DOI 10.1080/14786441608635602.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ContinuumMechanics

/-- The fundamental free-free neutral value at a positive horizontal wavenumber. -/
noncomputable def rayleighPeriodicFundamental (k : ℝ) : ℝ :=
  (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2

/-- Candidate neutral threshold on the positive wavenumber lattice. -/
noncomputable def rayleighPeriodicThreshold (step : ℝ) : ℝ :=
  let n := ⌊(Real.pi / Real.sqrt 2) / step⌋₊
  min (rayleighPeriodicFundamental ((max 1 n : ℕ) * step))
    (rayleighPeriodicFundamental ((n + 1 : ℕ) * step))

/-- The two adjacent candidates minimize the fundamental neutral curve
over every positive allowed horizontal wavenumber. -/
theorem rayleigh_periodic_threshold_lower (step : ℝ) (hStep : 0 < step)
    (j : ℕ) (hj : 0 < j) :
    rayleighPeriodicThreshold step ≤ rayleighPeriodicFundamental ((j : ℝ) * step) := by
  sorry

/-- The discrete threshold is attained at a positive integer index. -/
theorem rayleigh_periodic_threshold_attained (step : ℝ) :
    ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) =
      rayleighPeriodicThreshold step := by
  sorry

/-- Exact threshold for nondecaying roots of the periodic free-free
dispersion relation with positive vertical and horizontal indices. -/
theorem rayleigh_periodic_dispersion_onset (step Pr Ra : ℝ) (hStep : 0 < step) (hPr : 0 < Pr) :
    (∃ j n : ℕ, 0 < j ∧ 0 < n ∧ ∃ σ : ℂ, 0 ≤ σ.re ∧
      let a := ((j : ℝ) * step) ^ 2
      let q := a + ((n : ℝ) * Real.pi) ^ 2
      (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
        ((Pr * Ra * a : ℝ) : ℂ)) ↔ rayleighPeriodicThreshold step ≤ Ra := by
  sorry

/-- A minimizing wavenumber also supports a free-free nondecaying vertical
sine mode for each Rayleigh number above or equal to the periodic threshold. -/
theorem rayleigh_periodic_nondamped_sine_profile (step Pr Ra : ℝ)
    (hStep : 0 < step) (hPr : 0 < Pr) (hRa : rayleighPeriodicThreshold step ≤ Ra) :
    ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) = rayleighPeriodicThreshold step ∧
      ∃ σ : ℝ, 0 ≤ σ ∧ ∃ w θ : ℝ → ℂ,
        RayleighBenardNondecayingMode ((j : ℝ) * step) Pr Ra (σ : ℂ) w θ := by
  sorry

end Coelestis.ContinuumMechanics
