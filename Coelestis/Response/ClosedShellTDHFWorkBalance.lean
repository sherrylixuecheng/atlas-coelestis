import Coelestis.Response.ClosedShellTDHFLinearization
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
  let eri (p q r s : o ⊕ v) : ℂ := g p q r s
  let F := closedShellFock (h t) eri (D t)
  let Y := closedShellTDHFField (h t) g (D t)
  have hEntry (p q : o ⊕ v) : HasDerivAt (fun s => D s p q) (Y p q) t := by
    let ev : Matrix (o ⊕ v) (o ⊕ v) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun A => A p q
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ev.hasFDerivAt.comp_hasDerivAt t hFlow
  have hSym : trace (closedShellTwoElectron eri Y * D t) =
      trace (closedShellTwoElectron eri (D t) * Y) :=
    closedShellTwoElectron_trace_comm eri
      (fun p q r s => congrArg Complex.ofReal (hPair p q r s)) Y (D t)
  have hChain : trace (closedShellTwoElectron eri Y * D t + (h t + F) * Y) =
      2 * trace (F * Y) := by
    rw [trace_add, hSym]
    simp only [F, closedShellFock, Matrix.add_mul, trace_add]
    ring
  have hTrace : trace (F * Y) = 0 := by
    change trace (F * ((-Complex.I) • (F * D t - D t * F))) = 0
    rw [mul_smul_comm, trace_smul, Matrix.mul_sub, trace_sub,
      trace_mul_cycle' F (D t) F, sub_self, smul_zero]
  have hFrozen : HasDerivAt (fun s => closedShellEnergy (h t) eri (D s)) 0 t := by
    refine (closedShellEnergy_hasDerivAt_of_entries (h t) eri hEntry).congr_deriv ?_
    change (trace (closedShellTwoElectron eri Y * D t + (h t + F) * Y)).re = 0
    rw [hChain, hTrace, mul_zero, Complex.zero_re]
  let tr : Matrix (o ⊕ v) (o ⊕ v) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)
  have hProduct : HasDerivAt (fun s => (h s - h t) * D s) (dh t * D t) t := by
    have hProd := (hDrive.sub_const (h t)).fun_mul hFlow
    rw [sub_self, zero_mul, add_zero] at hProd
    exact hProd
  have hLinear := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (tr.hasFDerivAt.comp_hasDerivAt t hProduct)
  change HasDerivAt (fun s => (trace ((h s - h t) * D s)).re)
    (trace (dh t * D t)).re t at hLinear
  have hSum := hFrozen.fun_add (hLinear.const_mul 2)
  rw [zero_add] at hSum
  refine hSum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  change closedShellEnergy (h s) eri (D s) =
    closedShellEnergy (h t) eri (D s) + 2 * (trace ((h s - h t) * D s)).re
  simp only [closedShellEnergy, closedShellFock, Matrix.add_mul, Matrix.sub_mul, trace_add,
    trace_sub, Complex.add_re, Complex.sub_re]
  ring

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
  let tr : Matrix (o ⊕ v) (o ⊕ v) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)
  have hD : ContinuousOn D (uIcc a b) := HasDerivAt.continuousOn hFlow
  have hWork : ContinuousOn (fun t => 2 * (trace (dh t * D t)).re) (uIcc a b) := by
    have hTr := tr.continuous.comp_continuousOn (hRate.mul hD)
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hTr)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => closedShellTDHF_energy_work_rate h dh D g hPair t
      (hDrive t ht) (hFlow t ht)) hWork.intervalIntegrable).symm

end Coelestis.Response
