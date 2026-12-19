import Coelestis.QuantumFieldTheory.LSZStrongSpectralReduction

/-! QF-07 exact shell multiplier and zero-vertex checks. -/

set_option autoImplicit false
open Filter Hilbert6.Spectral
open scoped InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

example : lszShellKernel 2 1 2 = 1 := by
  simp [lszShellKernel, add_sub_cancel_left, Complex.I_ne_zero]

example (P : ProjectionValuedMeasure ℝ ℂ) (v : ℂ) :
    Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 ⟪P {(1 : ℝ)} v, (0 : ℂ)⟫_ℂ) := by
  simpa using lsz_pvm_vertex_reduction (𝓝[>] (0 : ℝ)) P P 1 1 id id
    tendsto_id tendsto_id (0 : ℂ →L[ℂ] ℂ) v v

end Coelestis.QuantumFieldTheory
