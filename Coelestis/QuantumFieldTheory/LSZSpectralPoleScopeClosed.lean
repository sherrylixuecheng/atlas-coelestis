import Coelestis.QuantumFieldTheory.LSZTimeSpectralReduction
import Coelestis.QuantumFieldTheory.LSZJointMeasureAtom

set_option autoImplicit false
open Filter MeasureTheory Set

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
  exact ⟨lsz_time_amputation μ V hV hInt m ε he,
    lsz_joint_measure_shell_atom ν shell F width W hW hWInt hwidth⟩

end Coelestis.QuantumFieldTheory
