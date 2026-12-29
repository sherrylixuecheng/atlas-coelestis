import CoelestisStatements.Spectroscopy.TRKLocalPotential
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# SP-06 · Spectral Thomas–Reiche–Kuhn sum for a complete eigenbasis

A symmetric partially defined Hamiltonian has a Hilbert basis of eigenvectors with real
eigenvalues. For a vector in its domain, the energy-difference weighted spectral strengths
sum to the corresponding shifted quadratic form. The series converges by the Hilbert-basis
inner-product expansion, without a boundedness assumption on the eigenvalues.

For a symmetric position operator, the common-domain conditions at one eigenvector allow
the double commutator to be reduced to twice this quadratic form. Its canonical value at
that eigenvector then gives the normalized oscillator-strength sum. For the local
Schrödinger realization in L², the pointwise differential commutator supplies this value
through almost-everywhere identifications. The common domains, operator realization
and complete eigenbasis remain explicit hypotheses.
Systems with a continuous spectral component require an additional spectral-integral result.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open MeasureTheory

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The energy-weighted spectral sum of a vector in the Hamiltonian domain equals its
shifted Hamiltonian quadratic form. -/
theorem hasSum_spectral_energy_difference (b : HilbertBasis ι ℂ E)
    (H : E →ₗ.[ℂ] E) (hH : H.IsFormalAdjoint H) (e : ι → ℝ)
    (hb : ∀ i, b i ∈ H.domain) (he : ∀ i, H ⟨b i, hb i⟩ = (e i : ℂ) • b i)
    (v : H.domain) (e₀ : ℝ) :
    HasSum (fun i => (e i - e₀) * ‖inner ℂ (b i) (v : E)‖ ^ 2)
      ((inner ℂ (v : E) (H v)).re - e₀ * ‖(v : E)‖ ^ 2) := by
  sorry

/-- With the common-domain hypotheses at the reference eigenvector, the canonical
double commutator value implies the discrete spectral TRK sum. -/
theorem hasSum_trk_of_discrete_spectrum (b : HilbertBasis ι ℂ E)
    (H X : E →ₗ.[ℂ] E) (hH : H.IsFormalAdjoint H) (hX : X.IsFormalAdjoint X)
    (e : ι → ℝ) (hb : ∀ i, b i ∈ H.domain)
    (he : ∀ i, H ⟨b i, hb i⟩ = (e i : ℂ) • b i)
    (g : ι) (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (hgX : b g ∈ X.domain) (hXgH : X ⟨b g, hgX⟩ ∈ H.domain)
    (hXgX : X ⟨b g, hgX⟩ ∈ X.domain)
    (hHXgX : H ⟨X ⟨b g, hgX⟩, hXgH⟩ ∈ X.domain)
    (hXXgH : X ⟨X ⟨b g, hgX⟩, hXgX⟩ ∈ H.domain)
    (hcomm :
      (2 : ℂ) • X ⟨H ⟨X ⟨b g, hgX⟩, hXgH⟩, hHXgX⟩ -
        H ⟨X ⟨X ⟨b g, hgX⟩, hXgX⟩, hXXgH⟩ -
        (e g : ℂ) • X ⟨X ⟨b g, hgX⟩, hXgX⟩ = ((ħ ^ 2 / m : ℝ) : ℂ) • b g) :
    HasSum (fun i => (2 * m / ħ ^ 2) * ((e i - e g) *
      ‖inner ℂ (b i) (X ⟨b g, hgX⟩)‖ ^ 2)) 1 := by
  sorry

/-- A one-dimensional local Schrödinger realization on the reference state's common
domain supplies the canonical commutator value. The equalities almost everywhere specify
the action of the partial operators on the products that enter that commutator. -/
theorem hasSum_trk_of_local_discrete_spectrum
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (H X : (Lp ℂ 2 (volume : Measure ℝ)) →ₗ.[ℂ] (Lp ℂ 2 (volume : Measure ℝ)))
    (hH : H.IsFormalAdjoint H) (hX : X.IsFormalAdjoint X)
    (e : ι → ℝ) (hb : ∀ i, b i ∈ H.domain)
    (he : ∀ i, H ⟨b i, hb i⟩ = (e i : ℂ) • b i)
    (g : ι) (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (hgX : b g ∈ X.domain) (hXgH : X ⟨b g, hgX⟩ ∈ H.domain)
    (hXgX : X ⟨b g, hgX⟩ ∈ X.domain)
    (hHXgX : H ⟨X ⟨b g, hgX⟩, hXgH⟩ ∈ X.domain)
    (hXXgH : X ⟨X ⟨b g, hgX⟩, hXgX⟩ ∈ H.domain)
    (V ψ : ℝ → ℂ) (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ))
    (hRep : ⇑(b g) =ᵐ[volume] ψ)
    (hLocalH : ⇑(H ⟨b g, hb g⟩) =ᵐ[volume] schrodingerOp m ħ V ψ)
    (hLocalXX : ⇑(X ⟨X ⟨b g, hgX⟩, hXgX⟩) =ᵐ[volume] positionOp (positionOp ψ))
    (hLocalXHX : ⇑(X ⟨H ⟨X ⟨b g, hgX⟩, hXgH⟩, hHXgX⟩) =ᵐ[volume]
      positionOp (schrodingerOp m ħ V (positionOp ψ)))
    (hLocalHXX : ⇑(H ⟨X ⟨X ⟨b g, hgX⟩, hXgX⟩, hXXgH⟩) =ᵐ[volume]
      schrodingerOp m ħ V (positionOp (positionOp ψ))) :
    HasSum (fun i => (2 * m / ħ ^ 2) * ((e i - e g) *
      ‖inner ℂ (b i) (X ⟨b g, hgX⟩)‖ ^ 2)) 1 := by
  sorry

end Coelestis.Spectroscopy
