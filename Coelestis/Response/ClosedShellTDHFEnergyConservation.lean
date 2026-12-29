import Coelestis.Response.ClosedShellTDHFProjectorFlow
import Mathlib.Analysis.Calculus.MeanValue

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
  let eri (p q r s : o ⊕ v) : ℂ := g p q r s
  let E (t : ℝ) := closedShellEnergy h eri (D t)
  have hE (t : ℝ) (ht : t ∈ J) : HasDerivAt E 0 t := by
    let Y := closedShellTDHFField h g (D t)
    let F := closedShellFock h eri (D t)
    have hEntry (p q : o ⊕ v) : HasDerivAt (fun x => D x p q) (Y p q) t := by
      let ev : Matrix (o ⊕ v) (o ⊕ v) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun A => A p q
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact ev.hasFDerivAt.comp_hasDerivAt t (hFlow t ht)
    have hComplexPair (p q r s : o ⊕ v) : eri p q r s = eri r s p q :=
      congrArg Complex.ofReal (hPair p q r s)
    have hSym : trace (closedShellTwoElectron eri Y * D t) =
        trace (closedShellTwoElectron eri (D t) * Y) :=
      closedShellTwoElectron_trace_comm eri hComplexPair Y (D t)
    have hChain :
        trace (closedShellTwoElectron eri Y * D t + (h + F) * Y) =
          2 * trace (F * Y) := by
      rw [trace_add, hSym]
      simp only [F, closedShellFock, Matrix.add_mul, trace_add]
      ring
    have hTrace : trace (F * Y) = 0 := by
      change trace (F * ((-Complex.I) • (F * D t - D t * F))) = 0
      rw [mul_smul_comm, trace_smul, Matrix.mul_sub, trace_sub,
        trace_mul_cycle' F (D t) F, sub_self, smul_zero]
    refine (closedShellEnergy_hasDerivAt_of_entries h eri hEntry).congr_deriv ?_
    change (trace (closedShellTwoElectron eri Y * D t + (h + F) * Y)).re = 0
    rw [hChain, hTrace, mul_zero, Complex.zero_re]
  intro t ht
  exact hOpen.is_const_of_deriv_eq_zero hConnected
    (fun x hx => (hE x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hE x hx).deriv) ht hStart

end Coelestis.Response
