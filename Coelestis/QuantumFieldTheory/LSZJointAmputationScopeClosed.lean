import Coelestis.QuantumFieldTheory.ImaginaryShellResidue

/-! # QF-205 · Scope-closed joint scalar spectral amputation -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Filter Set Hilbert6.Spectral
open scoped Topology BigOperators

theorem lsz_joint_scalar_amputation_scope_closed {ι X : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (m : ι → ℝ)
    (F : Filter X) (ε : ι → X → ℝ) (V : X → ℂ) (v : ℂ)
    (hε : ∀ i, Tendsto (ε i) F (𝓝[>] (0 : ℝ))) (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun x => V x * ∏ i,
      ((ε i x : ℂ) * Complex.I) *
        scalarSpectralResolvent (μ i) ((m i : ℂ) + (ε i x : ℂ) * Complex.I))
      F (𝓝 (v * ∏ i, ((μ i).real {m i} : ℂ))) := by
  exact joint_scalar_spectral_amputation μ m F ε V v hε hV

end Coelestis.QuantumFieldTheory
