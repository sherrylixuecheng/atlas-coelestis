import CoelestisStatements.QuantumFoundations.VirialSpace
import Mathlib.Analysis.Complex.RealDeriv

/-!
# QM-05 · Quantum virial theorem for a complex eigenfunction in finite dimension

Let the configuration space be a finite-dimensional real inner-product space.
A twice Fréchet-differentiable complex eigenfunction of the classical
Schrödinger operator with real potential satisfies the virial identity if
the kinetic and virial integrands, the combined virial flux, and its
coordinate derivatives are integrable.

The combined flux is the sum of the real and imaginary component fluxes.
The first-order flux pairs complex derivatives through their real Hermitian
pairing. Integrability is required of the combined quantities. Singular
potentials, weak eigenfunctions, and self-adjoint operator domains are
outside this version.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open MeasureTheory

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The virial flux of a complex eigenfunction is the sum of the fluxes of
its real and imaginary components. -/
noncomputable def virialFluxComplex (b : OrthonormalBasis ι ℝ E) (c En : ℝ)
    (ψ : E → ℂ) (V : E → ℝ) (Dψ : E → E →L[ℝ] ℂ) (i : ι) (x : E) : ℝ :=
  virialFlux b c En (fun y => (ψ y).re) V (fun y => Complex.reCLM.comp (Dψ y)) i x +
    virialFlux b c En (fun y => (ψ y).im) V (fun y => Complex.imCLM.comp (Dψ y)) i x

/-- The combined coordinate derivative of the virial flux of a complex
eigenfunction. -/
noncomputable def virialFluxPartialComplex (b : OrthonormalBasis ι ℝ E) (c En : ℝ)
    (ψ : E → ℂ) (V : E → ℝ) (Dψ : E → E →L[ℝ] ℂ) (DV : E → E →L[ℝ] ℝ)
    (D2ψ : E → E →L[ℝ] E →L[ℝ] ℂ) (i : ι) (x : E) : ℝ :=
  virialFluxPartial b c En (fun y => (ψ y).re) V (fun y => Complex.reCLM.comp (Dψ y)) DV
      (fun y => (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp (D2ψ y)) i x +
    virialFluxPartial b c En (fun y => (ψ y).im) V (fun y => Complex.imCLM.comp (Dψ y)) DV
      (fun y => (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.imCLM).comp (D2ψ y)) i x

/-- The quantum virial identity for a classical complex Schrödinger eigenfunction,
with integrability of the combined flux and its coordinate derivatives. -/
theorem virial_space_complex [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (c En : ℝ)
    (ψ : E → ℂ) (V : E → ℝ) (Dψ : E → E →L[ℝ] ℂ) (DV : E → E →L[ℝ] ℝ)
    (D2ψ : E → E →L[ℝ] E →L[ℝ] ℂ)
    (hψ : ∀ x, HasFDerivAt ψ (Dψ x) x) (hDψ : ∀ x, HasFDerivAt Dψ (D2ψ x) x)
    (hV : ∀ x, HasFDerivAt V (DV x) x)
    (hEig : ∀ x, -(c : ℂ) * ∑ i, D2ψ x (b i) (b i) + (V x : ℂ) * ψ x = (En : ℂ) * ψ x)
    (hKin : Integrable (fun x => ∑ i, ‖Dψ x (b i)‖ ^ 2) μ)
    (hVir : Integrable (fun x => DV x x * ‖ψ x‖ ^ 2) μ)
    (hFlux : ∀ i, Integrable (virialFluxComplex b c En ψ V Dψ i) μ)
    (hFluxPartial : ∀ i, Integrable (virialFluxPartialComplex b c En ψ V Dψ DV D2ψ i) μ) :
    2 * (c * ∫ x, ∑ i, ‖Dψ x (b i)‖ ^ 2 ∂μ) = ∫ x, DV x x * ‖ψ x‖ ^ 2 ∂μ := by
  sorry

end Coelestis.QuantumFoundations
