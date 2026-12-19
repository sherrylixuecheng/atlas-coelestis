import Coelestis.QuantumFieldTheory.ImaginaryShellResidue

/-!
Known-answer checks for `ImaginaryShellResidue`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Filter Set
open scoped Topology

example (m : ℝ) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) * Complex.I) *
      scalarSpectralResolvent (Measure.dirac m) ((m : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa [measureReal_def] using scalar_spectral_imaginary_atom (Measure.dirac m) m

end Coelestis.QuantumFieldTheory

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Filter Set
open scoped Topology BigOperators

example (μ : Fin 1 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    Tendsto (fun ε : ℝ => ∏ i : Fin 1, (ε : ℂ) * Complex.I *
      scalarSpectralResolvent (μ i) ((ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 ((μ 0).real {0} : ℂ)) := by
  simpa using joint_scalar_spectral_amputation μ (fun _ => 0) (𝓝[>] 0)
    (fun _ => id) (fun _ => 1) 1 (fun _ => tendsto_id) tendsto_const_nhds

end Coelestis.QuantumFieldTheory
