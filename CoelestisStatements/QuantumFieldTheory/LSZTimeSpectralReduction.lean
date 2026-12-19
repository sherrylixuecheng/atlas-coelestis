import CoelestisStatements.QuantumFieldTheory.LSZStrongSpectralReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QF-07 · Time-domain source of the external spectral pole

A positive-time oscillatory spectral correlator damped at rate ε has an
amputated Laplace transform equal to the one-leg spectral shell integral.
The exponential damping makes the joint integrand integrable against an
integrable spectral weight. Combining
the transform with the shell limit identifies the positive-time residue of
a supplied spectral correlator, including continuous background. Deriving
such a spectral measure for interacting time-ordered correlators and
identifying the residue with scattering states remain separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set Hilbert6.Spectral
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- A damped plane wave integrated over positive time gives the shell multiplier. -/
theorem lsz_damped_plane_wave (m ε s : ℝ) (he : 0 < ε) :
    (ε : ℂ) * (∫ t : ℝ in Ioi 0,
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t)) = lszShellKernel m ε s := by
  sorry

/-- Fubini and the damped plane-wave integral derive the pole representation
of a positive-time spectral correlator with an integrable switching kernel. -/
theorem lsz_time_amputation (μ : Measure ℝ) [SigmaFinite μ]
    (V : ℝ → ℂ) (hV : Measurable V) (hInt : Integrable V μ) (m ε : ℝ) (he : 0 < ε) :
    (ε : ℂ) * (∫ t : ℝ in Ioi 0, ∫ s, V s *
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t) ∂μ) =
    ∫ s, V s * lszShellKernel m ε s ∂μ := by
  sorry

/-- The positive-time correlator of a PVM vector has a residue equal to the
matrix element of the singleton mass projection. -/
theorem lsz_time_spectral_residue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjectionValuedMeasure ℝ H) (m : ℝ) (v : H) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * (∫ t : ℝ in Ioi 0, ∫ s,
      Complex.exp ((Complex.I * ((m : ℂ) - s) - ε) * t) ∂(P.assoc v)))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪v, P {m} v⟫_ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory
