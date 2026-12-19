import CoelestisStatements.QuantumFieldTheory.LSZJointMeasureAtom
import Hilbert6.Spectral.OperatorIntegral

/-!
# QF-07 · Strong spectral amputation with a bounded vertex

The bounded mass-shell multiplier converges strongly to the actual
singleton projection of a projection-valued measure, even without a
spectral gap. Apply this on both sides of a bounded transition operator
to identify the two-leg amputated matrix element as its compression to
the selected sectors. An interacting time-ordered correlator would need
an independent derivation of this external spectral representation.
-/

set_option autoImplicit false
open Filter MeasureTheory Set Hilbert6.Spectral
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The amputated PVM multiplier converges in norm on each vector. -/
theorem lsz_strong_spectral_shell (P : ProjectionValuedMeasure ℝ H) (m : ℝ) (v : H) :
    Tendsto (fun ε => P.integral (lszShellKernel m ε) v)
      (𝓝[>] (0 : ℝ)) (𝓝 (P {m} v)) := by
  sorry

/-- Simultaneous two-sided amputation yields the bounded vertex between the mass projections. -/
theorem lsz_pvm_vertex_reduction {X : Type*} (F : Filter X)
    (P Q : ProjectionValuedMeasure ℝ H) (m n : ℝ) (ε η : X → ℝ)
    (hε : Tendsto ε F (𝓝[>] (0 : ℝ))) (hη : Tendsto η F (𝓝[>] (0 : ℝ)))
    (V : H →L[ℂ] H) (u v : H) :
    Tendsto (fun x =>
      ⟪P.integral (lszShellKernel m (ε x)) u, V (Q.integral (lszShellKernel n (η x)) v)⟫_ℂ)
      F (𝓝 ⟪P {m} u, V (Q {n} v)⟫_ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory
