import Coelestis.QuantumFoundations.VirialSpace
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
  let u (x : E) := (ψ x).re
  let v (x : E) := (ψ x).im
  let R := ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM
  let I := ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.imCLM
  let Du (x : E) := R (Dψ x)
  let Dv (x : E) := I (Dψ x)
  let D2u (x : E) := R.comp (D2ψ x)
  let D2v (x : E) := I.comp (D2ψ x)
  have hu (x : E) : HasFDerivAt u (Du x) x := Complex.reCLM.comp_hasFDerivAt (hψ x)
  have hv (x : E) : HasFDerivAt v (Dv x) x := Complex.imCLM.comp_hasFDerivAt (hψ x)
  have hDu (x : E) : HasFDerivAt Du (D2u x) x := R.comp_hasFDerivAt (hDψ x)
  have hDv (x : E) : HasFDerivAt Dv (D2v x) x := I.comp_hasFDerivAt (hDψ x)
  have hEigU (x : E) : -c * ∑ i, D2u x (b i) (b i) + V x * u x = En * u x := by
    have he := congrArg Complex.re (hEig x)
    simpa [D2u, R, u, Complex.mul_re, Complex.re_sum] using he
  have hEigV (x : E) : -c * ∑ i, D2v x (b i) (b i) + V x * v x = En * v x := by
    have he := congrArg Complex.im (hEig x)
    simpa [D2v, I, v, Complex.mul_im, Complex.im_sum, add_comm] using he
  have hSquare (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hK (x : E) : (∑ i, (Du x (b i) ^ 2 + Dv x (b i) ^ 2)) = ∑ i, ‖Dψ x (b i)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => (hSquare (Dψ x (b i))).symm
  have hDensity (x : E) : u x ^ 2 + v x ^ 2 = ‖ψ x‖ ^ 2 := (hSquare (ψ x)).symm
  have hKin' : Integrable (fun x => ∑ i, (Du x (b i) ^ 2 + Dv x (b i) ^ 2)) μ := by
    simpa only [hK] using hKin
  have hVir' : Integrable (fun x => DV x x * (u x ^ 2 + v x ^ 2)) μ := by
    simpa only [hDensity] using hVir
  have h := virial_space_paired_flux μ b c En u v V Du Dv DV D2u D2v
    hu hDu hv hDv hV hEigU hEigV hKin' hVir' hFlux hFluxPartial
  simpa only [hK, hDensity] using h

end Coelestis.QuantumFoundations
