import CoelestisStatements.QuantumFieldTheory.IsolatedSpectralPole
import Hilbert6.Spectral.ProjectionValuedMeasure
import Mathlib.Tactic

/-!
# QF-07 · Spectral amputation along imaginary off-shell approach

For any finite positive mass-square measure, multiplication by the imaginary
shell offset and approach from above extract the exact spectral atom,
including when the continuum accumulates at that mass. The amputated
integrand is bounded by one. For an actual projection-valued spectral
measure the result is the one-particle projection weight. This is a
two-point spectral amputation result; multipoint in/out reduction
requires scattering-state construction.

## QF-07 · Joint amputation for factorized external spectral legs

A product of independent scalar spectral resolvents, times a regular
vertex, has a joint imaginary-shell residue equal to the vertex limit
times all spectral atom weights. The regular vertex and factorization
are inputs. This does not identify an interacting correlator with the
factorized model or construct scattering matrix elements.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory Set Hilbert6.Spectral
open scoped Topology InnerProductSpace

/-- Imaginary off-shell amputation extracts the atom with no spectral gap assumption. -/
theorem scalar_spectral_imaginary_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℝ) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) * Complex.I) *
      scalarSpectralResolvent μ ((m : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 ((μ.real {m} : ℝ) : ℂ)) := by
  sorry
/-- The amputated spectral matrix element equals the mass-shell projection weight. -/
theorem scalar_pvm_imaginary_atom
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ProjectionValuedMeasure ℝ H) (ψ : H) (m : ℝ) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) * Complex.I) *
      scalarSpectralResolvent (P.assoc ψ) ((m : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (↑(⟪ψ, P {m} ψ⟫_ℂ).re : ℂ)) := by
  sorry

end Coelestis.QuantumFieldTheory

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Filter Set
open scoped Topology BigOperators

/-- The joint shell filter need not approach the separate shells at equal rates. -/
theorem joint_scalar_spectral_amputation {ι X : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (m : ι → ℝ)
    (F : Filter X) (ε : ι → X → ℝ) (V : X → ℂ) (v : ℂ)
    (hε : ∀ i, Tendsto (ε i) F (𝓝[>] (0 : ℝ))) (hV : Tendsto V F (𝓝 v)) :
    Tendsto (fun x => V x * ∏ i,
      ((ε i x : ℂ) * Complex.I) *
        scalarSpectralResolvent (μ i) ((m i : ℂ) + (ε i x : ℂ) * Complex.I))
      F (𝓝 (v * ∏ i, ((μ i).real {m i} : ℂ))) := by
  sorry

end Coelestis.QuantumFieldTheory
