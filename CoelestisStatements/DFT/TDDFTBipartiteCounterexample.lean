import DFT.Lattice.TDDFT.Dynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.FinCases

import Mathlib.Tactic.LinearCombination

/-!
# DF-15 · Two potentials, one time-dependent density

One particle on two sites with hopping entry `4`, started on the first site. The static
potentials `(3,-3)` and `(-3,3)` differ by a nonconstant function and produce the same site
densities at all times: `n₀(t) = cos²(5t) + (9/25) sin²(5t)`, `n₁(t) = (16/25) sin²(5t)`.
Thus the uniqueness statement of DF-15.2 fails when the condition that `K(ψ) + 11ᵀ` is
invertible at the initial state is dropped, with symmetric `H0`, a common initial state and
time-independent (hence analytic) potentials kept.

Mechanism: complex conjugation combined with a sign change on one sublattice maps the evolution
in `v` to the evolution in `-v` for nearest-neighbour hopping on a bipartite graph. Only the
two-site instance is formalized. The continuum Runge–Gross theorem is not affected.
Catalogue id: DF-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open DFT.Lattice.TDDFT DFT.Lattice.HK Matrix

/-- Hopping matrix of the dimer. -/
def dimerHopping : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4; 4, 0]

/-- Site occupations of the two one-particle configurations. -/
def dimerOcc (j c : Fin 2) : ℝ := if j = c then 1 else 0

/-- Real and imaginary parts of the evolved state in the potential `(3s,-3s)`, `s² = 1`. -/
noncomputable def dimerPath (s t : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![Real.cos (5 * t), 0],
    ![-(3 * s / 5) * Real.sin (5 * t), -(4 / 5) * Real.sin (5 * t)])

/-- The explicit path solves the lattice Schrödinger equation. -/
theorem dimerPath_hasDerivAt (s t : ℝ) (hs : s ^ 2 = 1) :
    HasDerivAt (dimerPath s)
      (schr dimerHopping dimerOcc ![3 * s, -(3 * s)] (dimerPath s t)) t := by
  sorry

/-- Same initial state and same density at all times for two potentials that do not differ by
a constant. -/
theorem td_density_does_not_determine_potential :
    ∃ (v v' : Fin 2 → ℝ) (ψ ψ' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      ψ 0 = ψ' 0 ∧
      (∀ t, HasDerivAt ψ (schr dimerHopping dimerOcc v (ψ t)) t) ∧
      (∀ t, HasDerivAt ψ' (schr dimerHopping dimerOcc v' (ψ' t)) t) ∧
      (∀ t i, tdens dimerOcc (ψ t) i = tdens dimerOcc (ψ' t) i) ∧
      ¬ ∃ c : ℝ, ∀ i, v i - v' i = c := by
  sorry

end Coelestis.DFT
