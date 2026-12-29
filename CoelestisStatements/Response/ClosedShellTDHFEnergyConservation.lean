import CoelestisStatements.Response.ClosedShellTDHFProjectorFlow

/-!
# RS-09 · Electronic energy along finite autonomous closed-shell TDHF

In the finite closed-shell Fock convention, time-independent one- and
two-electron data produce an autonomous commutator for the complex
one-particle density. Pair interchange symmetry of the real two-electron
integrals suffices for conservation of the actual electronic energy
on a connected open time interval. The MF-03 energy derivative reduces
to twice the real trace of the Fock matrix times the density derivative.
Cyclicity makes that trace vanish for the TDHF commutator.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Time-independent data and pair interchange symmetry conserve the
MF-03 electronic energy on the solution's common connected open time
interval. The density need not be stationary. -/
theorem closedShellTDHF_energy_conserved
    (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (hPair : ∀ p q r s, g p q r s = g r s p q)
    (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (J : Set ℝ) (hOpen : IsOpen J) (hConnected : IsPreconnected J)
    (hFlow : ∀ t ∈ J, HasDerivAt D (closedShellTDHFField h g (D t)) t)
    {t₀ : ℝ} (hStart : t₀ ∈ J) :
    ∀ t ∈ J, closedShellEnergy h (fun p q r s => (g p q r s : ℂ)) (D t) =
      closedShellEnergy h (fun p q r s => (g p q r s : ℂ)) (D t₀) := by
  sorry

end Coelestis.Response
