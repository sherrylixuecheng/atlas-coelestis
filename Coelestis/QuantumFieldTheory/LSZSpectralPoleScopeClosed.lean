import Coelestis.QuantumFieldTheory.LSZTimeSpectralReduction
import Coelestis.QuantumFieldTheory.LSZJointMeasureAtom

/-!
# QF-154 · Scope-closed spectral-pole and joint-measure reduction

This module assembles two results about supplied spectral data. First, for a
σ-finite measure `μ` on the real line, a measurable integrable complex weight
`V`, a mass `m` and a damping width `ε > 0`, the positive-time damped transform
multiplied by `ε` equals the integral of `V` against `lszShellKernel m ε`.
Second, for a finite index type `ι`, a measure `ν` on `ι → ℝ`, a measurable
`ν`-integrable weight `W`, shell positions `shell` and positive widths
`width i` tending to `0⁺` along a countably generated filter, the integral of
`W` against the product of shell kernels tends to `ν.real {shell} • W shell`.

Proof sketch: the conjunction of `lsz_time_amputation` and
`lsz_joint_measure_shell_atom`.

The statement does not construct a time-ordered correlator, derive a spectral
representation, build asymptotic fields, or identify a residue with an
interacting-QFT scattering amplitude. Catalogue: QF-154 (proposition
QF-154.1), scope-closed child of QF-07.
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
  exact ⟨lsz_time_amputation μ V hV hInt m ε he,
    lsz_joint_measure_shell_atom ν shell F width W hW hWInt hwidth⟩

end Coelestis.QuantumFieldTheory
