import Coelestis.QuantumFoundations.BornOppenheimer
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for QM-09 · Single-surface Born–Oppenheimer approximation on a finite grid

A two-site stencil with diagonal `1` and off-diagonal `-1` acts on the constant nuclear
amplitude. The clamped ground energy is `2` at both sites, with different electronic eigenvectors
`(1, 0)` and `(0, 1)`. At site `0` the approximation gives `(2, 0)`, while the molecular action
with kinetic prefactor `1/2` gives `(5/2, -1/2)`. The residual `(1/2, -1/2)` has norm
`1/2` in the default maximum norm on `ℂ × ℂ` used here. Its Euclidean norm is `1/√2`.
-/

namespace Coelestis.QuantumFoundations.Test

open scoped BigOperators Matrix

private abbrev ElectronicPair := ℂ × ℂ

private def stencil : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; -1, 1]

private def electronicState : Fin 2 → ElectronicPair := ![(1, 0), (0, 1)]

private def clamped (x : Fin 2) : ElectronicPair →ₗ[ℂ] ElectronicPair :=
  2 • LinearMap.id +
    if x = 0 then (0 : ElectronicPair →ₗ[ℂ] ℂ).prod (LinearMap.snd ℂ ℂ ℂ)
    else (LinearMap.fst ℂ ℂ ℂ).prod (0 : ElectronicPair →ₗ[ℂ] ℂ)

private theorem electronicEigenpair (x : Fin 2) :
    clamped x (electronicState x) = ((2 : ℝ) : ℂ) • electronicState x := by
  fin_cases x <;> ext <;> norm_num [clamped, electronicState, two_nsmul, smul_eq_mul]

private theorem nuclearEigenpair (x : Fin 2) :
    bornOppenheimerGridAction stencil (1 / 2) (fun _ => 2) (fun _ => 1) x =
      ((2 : ℝ) : ℂ) * 1 := by
  fin_cases x <;> norm_num [bornOppenheimerGridAction, Matrix.mulVec, dotProduct,
    stencil, Fin.sum_univ_two]

/-- The hypotheses hold with different electronic states at the two coupled nuclear sites. -/
example : ‖molecularGridAction stencil (1 / 2) clamped electronicState 0 -
    (2 : ℂ) • electronicState 0‖ ≤ 1 / 2 := by
  simpa [stencil, electronicState, Fin.sum_univ_two, Prod.norm_def, abs_of_nonneg,
    show (0 : ℝ) ≤ 1 / 2 by norm_num] using
    (bornOppenheimerGrid_residual_bound stencil (1 / 2) clamped electronicState (fun _ => 2)
      electronicEigenpair (fun _ => 1) 2 nuclearEigenpair 0)

/-- Direct evaluation shows the omitted term changes the molecular action at the first site. -/
example : molecularGridAction stencil (1 / 2) clamped electronicState 0 =
    ((5 / 2 : ℂ), (-1 / 2 : ℂ)) := by
  ext <;> norm_num [molecularGridAction, stencil, electronicState, clamped, Fin.sum_univ_two,
    two_nsmul, smul_eq_mul]

end Coelestis.QuantumFoundations.Test
