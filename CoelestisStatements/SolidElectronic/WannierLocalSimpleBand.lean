import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# BS-10 · Local analytic continuation of a simple finite-matrix eigenvalue

At one complex momentum the matrix is diagonalizable and the selected
eigenvalue occurs once. The matrix entries are analytic at that momentum.
Factoring the characteristic determinant at the base point yields a
nonzero energy derivative. The complex implicit function theorem then
gives an analytic eigenvalue branch near the base momentum.

This is the local finite-fiber step. Global periodic gluing, a uniform
strip and a continuum Bloch operator require separate arguments.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Topology ContDiff Matrix

namespace Coelestis.SolidElectronic

theorem wannier_local_simple_band {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℂ → Matrix ι ι ℂ) (z₀ : ℂ) (E : ι → ℂ) (k : ι)
    (U V : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1)
    (hDiagonal : H z₀ = U * diagonal E * V)
    (hSimple : ∀ j ≠ k, E j ≠ E k)
    (hAnalytic : ∀ i j, ContDiffAt ℂ ω (fun z => H z i j) z₀) :
    ∃ e : ℂ → ℂ, e z₀ = E k ∧ ContDiffAt ℂ ω e z₀ ∧
      (∀ᶠ z in 𝓝 z₀, (H z - e z • (1 : Matrix ι ι ℂ)).det = 0) := sorry

end Coelestis.SolidElectronic
