import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic

/-!
# QI-06 · Power-law Ising couplings violate uniform exponential tails and linear cones

Two sites at distance `r` with Hamiltonian `r^(-α) Z ⊗ Z`. The commutator of the evolved `X ⊗ 1`
with `1 ⊗ X` has the matrix entry `2 i sin (2 r^(-α) t)` between `|00⟩` and `|11⟩`. An entry is a
lower bound for the operator norm, so a lower bound on it refutes upper bounds on the commutator.
In the commuting `N`-site Ising model the remaining couplings only multiply this commutator by a
unitary, so the same entry size appears there; that reduction is in the accompanying note.

Results: no constants `C, v` and rate `μ > 0` independent of `r` give `C exp (v t - μ r)`; and for
`α = 1/2` no linear light cone exists. The finite-range theorem of QI-06 is not contradicted: its
constants depend on the interaction diameter.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix Filter

open scoped Kronecker Topology

/-- Eigenvalue `1` or `-1` of `Z`. -/
def isingSign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

/-- The coupling matrix `Z ⊗ Z`. -/
noncomputable def isingZZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  diagonal fun s => ((isingSign s.1 * isingSign s.2 : ℝ) : ℂ)

/-- The evolution `exp (i θ Z ⊗ Z)`, where `θ` is coupling times time. -/
noncomputable def isingPropagator (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  NormedSpace.exp ((Complex.I * (θ : ℂ)) • isingZZ)

/-- The bit flip `X`. -/
noncomputable def isingFlip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The commutator of the evolved `X ⊗ 1` with `1 ⊗ X`. -/
noncomputable def isingCommutator (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  let A := isingPropagator θ * (isingFlip ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * isingPropagator (-θ)
  let B := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ isingFlip
  A * B - B * A

/-- The power-law coupling `r^(-α)`. -/
noncomputable def powerCoupling (α : ℝ) (r : ℕ) : ℝ := (r : ℝ) ^ (-α)

/-- The exact corner entry of the commutator. -/
theorem isingCommutator_corner (θ : ℝ) :
    isingCommutator θ (0, 0) (1, 1) = 2 * Complex.I * (Real.sin (2 * θ) : ℂ) := by
  sorry

/-- The size of the corner entry. -/
theorem norm_isingCommutator_corner (θ : ℝ) :
    ‖isingCommutator θ (0, 0) (1, 1)‖ = 2 * |Real.sin (2 * θ)| := by
  sorry

/-- No distance-independent exponential tail bound holds for a power law of positive integer
exponent. -/
theorem no_uniform_exponential_tail (α : ℕ) (hα : 1 ≤ α) :
    ¬ ∃ C v μ : ℝ, 0 < μ ∧ ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ, 0 ≤ t →
      ‖isingCommutator (powerCoupling α r * t) (0, 0) (1, 1)‖ ≤
        C * Real.exp (v * t - μ * r) := by
  sorry

/-- For `α = 1/2` the corner entry reaches size one outside every linear cone `r ≤ v t`. -/
theorem no_linear_cone_half (v : ℝ) :
    ∃ (r : ℕ) (t : ℝ), 1 ≤ r ∧ 0 ≤ t ∧ v * t < r ∧
      ‖isingCommutator (powerCoupling (1 / 2) r * t) (0, 0) (1, 1)‖ = 1 := by
  sorry

end Coelestis.QuantumInformation
