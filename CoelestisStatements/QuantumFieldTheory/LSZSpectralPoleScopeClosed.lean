import CoelestisStatements.QuantumFieldTheory.LSZTimeSpectralReduction
import CoelestisStatements.QuantumFieldTheory.LSZJointMeasureAtom

/-!
# QF-154 · Scope-closed spectral-pole and measure reduction (part of QF-07)

This child assembles only supplied spectral data.  An integrable complex
weight gives the positive-time damped transform, and an integrable joint
weight gives simultaneous shell-atom extraction with independently vanishing
positive widths.  The statement does not construct a time-ordered correlator,
derive a spectral representation, or identify a residue with an in/out
scattering amplitude.  Those are the full LSZ reduction and interacting-QFT
steps left outside this scope.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

theorem lsz_spectral_pole_measure_scope_closed
    (μ : Measure ℝ) [SigmaFinite μ] (V : ℝ → ℂ) (hV : Measurable V)
    (hInt : Integrable V μ) (m ε : ℝ) (he : 0 < ε)
    {ι X : Type*} [Fintype ι] (ν : Measure (ι → ℝ))
    (shell : ι → ℝ) (F : Filter X) [F.IsCountablyGenerated]
    (width : ι → X → ℝ) (W : (ι → ℝ) → ℂ) (hW : Measurable W)
    (hWInt : Integrable W ν)
    (hwidth : ∀ i, Tendsto (width i) F (𝓝[>] (0 : ℝ))) :
    ((ε : ℂ) * (∫ t : ℝ in Ioi 0, ∫ s, V s *
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t) ∂μ) =
      ∫ s, V s * lszShellKernel m ε s ∂μ) ∧
    (Tendsto (fun x => ∫ s, W s * ∏ i,
      lszShellKernel (shell i) (width i x) (s i) ∂ν) F
      (𝓝 (ν.real {shell} • W shell))) := by
  sorry

end Coelestis.QuantumFieldTheory
