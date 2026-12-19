import Mathlib

/-!
# QF-07 · Joint shell extraction for correlated spectral measures

Independent imaginary offsets may tend to zero at different rates.
Multiplying each spectral denominator by its shell offset gives a
bounded ratio converging pointwise to the corresponding shell indicator.
For a general joint measure, dominated convergence extracts the
simultaneous spectral atom weighted by the vertex at the joint shell.
No product decomposition of the measure is needed. The joint spectral
representation of interacting time-ordered functions and identification
of their residues with in/out scattering amplitudes remain separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Imaginary external-shell offset divided by the shifted spectral denominator. -/
noncomputable def lszShellKernel (m ε s : ℝ) : ℂ :=
  ((ε : ℂ) * Complex.I) / ((m : ℂ) + (ε : ℂ) * Complex.I - s)

/-- Simultaneous external-leg residues of a joint spectral integral retain
only the common atom, even for correlated measures. -/
theorem lsz_joint_measure_shell_atom {ι X : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m : ι → ℝ)
    (F : Filter X) [F.IsCountablyGenerated]
    (ε : ι → X → ℝ) (V : (ι → ℝ) → ℂ) (hV : Measurable V) (hInt : Integrable V μ)
    (hε : ∀ i, Tendsto (ε i) F (𝓝[>] (0 : ℝ))) :
    Tendsto (fun x => ∫ s, V s * ∏ i, lszShellKernel (m i) (ε i x) (s i) ∂μ) F
      (𝓝 (μ.real {m} • V m)) := by
  sorry

end Coelestis.QuantumFieldTheory
