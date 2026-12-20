import Coelestis.QuantumFieldTheory.KGKernelSummableLimit
import Coelestis.QuantumFieldTheory.FiniteModeKGOperator

/-!
# QF-01 · summable advanced-minus-retarded mode family

The causal propagator is the difference of advanced and retarded mode kernels.
This finite-dimensional spectral version keeps the Klein--Gordon equation and
support law explicit before taking a summable spectral limit.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

structure SummableKGOperatorFamily where
  index : Type*
  weight : index → ℝ
  omega : index → ℝ
  mode : index → ℤ → ℝ
  mode_equation : ∀ i t, discreteKG (omega i) (mode i) t = 0
  summable : ∀ t, Summable (fun i => weight i * mode i t)
  odd : ∀ i t, mode i (-t) = -(mode i t)

noncomputable def SummableKGOperatorFamily.kernel
    (F : SummableKGOperatorFamily) (t s : ℤ) : ℝ :=
  ∑' i, F.weight i * F.mode i (t - s)

theorem SummableKGOperatorFamily.kernel_antisymm
    (F : SummableKGOperatorFamily) (t s : ℤ) :
    F.kernel s t = - F.kernel t s := by
  unfold SummableKGOperatorFamily.kernel
  rw [← tsum_neg]
  apply tsum_congr
  intro i
  rw [show s - t = -(t - s) by omega, F.odd]
  ring

theorem SummableKGOperatorFamily.kernel_solves_modewise
    (F : SummableKGOperatorFamily) (i : F.index) (t s : ℤ) :
    discreteKG (F.omega i) (fun r => F.mode i (r - s)) t = 0 := by
  simpa [discreteKG, sub_add_eq_add_sub, add_comm, add_left_comm, add_assoc,
    sub_eq_add_neg] using F.mode_equation i (t - s)

/-- The spectral CCR kernel is a causal propagator once the modewise support
law is supplied.  The support condition is kept separate from the KG equation.
-/
noncomputable def SummableKGOperatorFamily.toCausalPropagator
    (F : SummableKGOperatorFamily) (hSupport : ∀ {t s : ℤ}, t ≠ s →
      ∀ i, F.mode i (t - s) = 0) : CausalPropagator ℤ where
  kernel := F.kernel
  antisymm := F.kernel_antisymm
  spacelike_zero := by
    intro t s hts
    unfold SummableKGOperatorFamily.kernel
    apply tsum_eq_zero
    intro i
    rw [hSupport hts i, mul_zero]

 theorem SummableKGOperatorFamily.ccr_zero_of_distinct
    (F : SummableKGOperatorFamily) (hSupport : ∀ {t s : ℤ}, t ≠ s →
      ∀ i, F.mode i (t - s) = 0) {t s : ℤ} (hts : t ≠ s) :
    (F.toCausalPropagator hSupport).kernel t s = 0 := by
  exact (F.toCausalPropagator hSupport).spacelike_zero t s hts

end Coelestis.QuantumFieldTheory
