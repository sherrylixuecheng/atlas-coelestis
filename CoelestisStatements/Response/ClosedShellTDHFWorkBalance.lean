import CoelestisStatements.Response.ClosedShellTDHFLinearization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# RS-09 · Work done by a one-body drive in closed-shell TDHF

In a fixed finite orthonormal basis, let the one-body Hamiltonian vary in
time and keep the real, pair-symmetric two-electron integrals fixed.
Along an actual solution of the closed-shell Fock commutator equation, the
electronic energy rate is twice the real trace of the one-body rate times
the density. The density contribution cancels by trace cyclicity. For a
continuous one-body rate, integrating the work gives the exact energy
difference between the two times. The algebraic balance holds also for
complex matrices without an additional Hermiticity premise.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The external one-body rate is the only contribution to the time
derivative of the electronic energy along the actual driven TDHF equation. -/
theorem closedShellTDHF_energy_work_rate
    (h dh D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (hPair : ∀ p q r s, g p q r s = g r s p q) (t : ℝ)
    (hDrive : HasDerivAt h (dh t) t)
    (hFlow : HasDerivAt D (closedShellTDHFField (h t) g (D t)) t) :
    HasDerivAt
      (fun s => closedShellEnergy (h s) (fun p q r r' => (g p q r r' : ℂ)) (D s))
      (2 * (trace (dh t * D t)).re) t := by
  sorry

/-- The change of electronic energy on a finite interval equals the
signed integral of the work of the prescribed one-body drive. -/
theorem closedShellTDHF_energy_work_balance
    (h dh D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (hPair : ∀ p q r s, g p q r s = g r s p q) (a b : ℝ)
    (hDrive : ∀ t ∈ uIcc a b, HasDerivAt h (dh t) t)
    (hRate : ContinuousOn dh (uIcc a b))
    (hFlow : ∀ t ∈ uIcc a b, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t) :
    closedShellEnergy (h b) (fun p q r s => (g p q r s : ℂ)) (D b) -
        closedShellEnergy (h a) (fun p q r s => (g p q r s : ℂ)) (D a) =
      ∫ t in a..b, 2 * (trace (dh t * D t)).re := by
  sorry

end Coelestis.Response
