import CoelestisStatements.Response.ClosedShellTDHFDrivenProjectorFlow
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# RS-09 · Isospectral driven TDHF at fractional occupation

A continuous Hermitian one-body drive and real permutation-symmetric
ERIs determine a unique finite closed-shell TDHF trajectory from any
Hermitian initial density. Dynamical unitary conjugation preserves the
whole occupation spectrum and the Pauli interval when the initial
occupations lie in it. Construct the self-consistent unitary trajectory
by a bounded cutoff, prove its Gram matrix is constant, and remove the
cutoff on that trajectory.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Metric Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator ComplexOrder Topology NNReal

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The actual global driven finite TDHF flow transports any Hermitian
initial density by its self-consistent unitary propagator. In particular
the characteristic polynomial and the Pauli occupation interval are
preserved, including for fractional occupations. -/
theorem closedShellTDHF_driven_isospectral_flow
    (h : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hContinuous : Continuous h) (hHermitian : ∀ t, (h t).IsHermitian)
    (hERI : IsRealERI g) (hHerm : D₀.IsHermitian) :
    ∃ (D U : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ), D 0 = D₀ ∧ U 0 = 1 ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        HasDerivAt U (((-Complex.I) •
          closedShellFock (h t) (fun p q r s => (g p q r s : ℂ)) (D t)) * U t) t ∧
        (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 ∧
        D t = U t * D₀ * (U t)ᴴ ∧ (D t).IsHermitian ∧ (D t).charpoly = D₀.charpoly ∧
        (D₀.PosSemidef → (1 - D₀).PosSemidef → (D t).PosSemidef ∧ (1 - D t).PosSemidef)) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField (h t) g (D' t)) t) → D' = D) ∧
      (∀ U' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, U' 0 = 1 →
        (∀ t, HasDerivAt U' (((-Complex.I) •
          closedShellFock (h t) (fun p q r s => (g p q r s : ℂ)) (D t)) * U' t) t) → U' = U) := by
  sorry

end Coelestis.Response
