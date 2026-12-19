import Mathlib

/-!
# QF-31 · Removing the adiabatic phase by a rank-one projection

When the instantaneous ground-state image approaches a rank-one
projector, intermediate normalization against a reference cancels a
nonzero scalar phase and converges to the normalized projection of
the reference. This works with pointwise operator convergence on the
reference. Establishing adiabatic tracking for noncommuting
Hamiltonians remains open.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Phase-blind intermediate normalization on any filter of switching parameters. -/
theorem gellMannLow_projected_normalization {X E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (l : Filter X) (ref : E →L[ℂ] ℂ)
    (ψ : X → E) (phase : X → ℂ) (v : E)
    (hψ : Tendsto ψ l (𝓝 v)) (hv : ref v ≠ 0)
    (hPhase : ∀ᶠ x in l, phase x ≠ 0) :
    Tendsto (fun x => (ref (phase x • ψ x))⁻¹ • (phase x • ψ x))
      l (𝓝 ((ref v)⁻¹ • v)) := by
  have hr : Tendsto (fun x => ref (ψ x)) l (𝓝 (ref v)) :=
    ref.continuous.continuousAt.tendsto.comp hψ
  refine ((hr.inv₀ hv).smul hψ).congr' ?_
  filter_upwards [hPhase] with x hx
  rw [map_smul, smul_eq_mul, smul_smul, mul_inv_rev]
  rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]

end Coelestis.QuantumFieldTheory
