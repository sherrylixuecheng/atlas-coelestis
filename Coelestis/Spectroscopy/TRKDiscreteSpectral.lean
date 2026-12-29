import Coelestis.Spectroscopy.TRKLocalPotential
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
  have hCoeff (i : ι) : inner ℂ (b i) (H v) = (e i : ℂ) * inner ℂ (b i) (v : E) := by
    rw [← hH ⟨b i, hb i⟩ v, he i, inner_smul_left]
    simp
  have hSum := Complex.reCLM.hasSum
    (b.hasSum_inner_mul_inner (v : E) (H v - (e₀ : ℂ) • (v : E)))
  convert hSum using 1
  · funext i
    simp only [Complex.reCLM_apply, inner_sub_right, inner_smul_right, hCoeff]
    have hTerm : inner ℂ (v : E) (b i) * inner ℂ (b i) (v : E) =
        (‖inner ℂ (b i) (v : E)‖ ^ 2 : ℝ) := by
      rw [← inner_conj_symm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [← sub_mul, mul_left_comm, hTerm, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  · simp only [Complex.reCLM_apply, inner_sub_right, inner_smul_right, Complex.sub_re,
      Complex.re_ofReal_mul,
      show (inner ℂ (v : E) (v : E)).re = ‖(v : E)‖ ^ 2 from
        inner_self_eq_norm_sq (𝕜 := ℂ) _]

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
  let w : X.domain := ⟨b g, hgX⟩
  let u : E := X w
  let Xu : E := X ⟨u, hXgX⟩
  let Hu : E := H ⟨u, hXgH⟩
  have hFirst : inner ℂ (b g) (X ⟨Hu, hHXgX⟩) = inner ℂ u Hu :=
    (hX w ⟨Hu, hHXgX⟩).symm
  have hNorm : inner ℂ (b g) Xu = inner ℂ u u :=
    (hX w ⟨u, hXgX⟩).symm
  have hSecond : inner ℂ (b g) (H ⟨Xu, hXXgH⟩) = (e g : ℂ) * inner ℂ u u := by
    rw [← hH ⟨b g, hb g⟩ ⟨Xu, hXXgH⟩, he g, inner_smul_left]
    simpa only [Complex.conj_ofReal] using congrArg ((e g : ℂ) * ·) hNorm
  have hGround : ‖b g‖ = 1 := b.orthonormal.norm_eq_one g
  have hQuadratic : 2 * ((inner ℂ u Hu).re - e g * ‖u‖ ^ 2) = ħ ^ 2 / m := by
    have h := congrArg (fun z => (inner ℂ (b g) z).re) hcomm
    change (inner ℂ (b g) ((2 : ℂ) • X ⟨Hu, hHXgX⟩ -
      H ⟨Xu, hXXgH⟩ - (e g : ℂ) • Xu)).re =
      (inner ℂ (b g) (((ħ ^ 2 / m : ℝ) : ℂ) • b g)).re at h
    have hSelf (z : E) : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    simp only [inner_sub_right, inner_smul_right, hFirst, hSecond, hNorm, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, hSelf, hGround, one_pow, mul_one] at h
    linarith
  have hNormalized : (2 * m / ħ ^ 2) * ((inner ℂ u Hu).re - e g * ‖u‖ ^ 2) = 1 := by
    rw [show (inner ℂ u Hu).re - e g * ‖u‖ ^ 2 = (ħ ^ 2 / m) / 2 by linarith]
    field_simp
  rw [← hNormalized]
  exact (hasSum_spectral_energy_difference b H hH e hb he ⟨u, hXgH⟩ (e g)).mul_left _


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
  refine hasSum_trk_of_discrete_spectrum b H X hH hX e hb he g m ħ hm hħ
    hgX hXgH hXgX hHXgX hXXgH ?_
  let xx := X ⟨X ⟨b g, hgX⟩, hXgX⟩
  let xhx := X ⟨H ⟨X ⟨b g, hgX⟩, hXgH⟩, hHXgX⟩
  let hxx := H ⟨xx, hXXgH⟩
  change (2 : ℂ) • xhx - hxx - (e g : ℂ) • xx = ((ħ ^ 2 / m : ℝ) : ℂ) • b g
  have hEig := Lp.coeFn_smul (e g : ℂ) (b g)
  rw [he g] at hLocalH
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((2 : ℂ) • xhx - hxx) ((e g : ℂ) • xx),
    Lp.coeFn_sub ((2 : ℂ) • xhx) hxx, Lp.coeFn_smul (2 : ℂ) xhx,
    Lp.coeFn_smul (e g : ℂ) xx, Lp.coeFn_smul ((ħ ^ 2 / m : ℝ) : ℂ) (b g),
    hEig, hRep, hLocalH, hLocalXX, hLocalXHX, hLocalHXX] with r
    hSub₁ hSub₂ hTwo hEnergy hRight hEigR hRepR hLocalHR hLocalXXR hLocalXHXR hLocalHXXR
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at *
  rw [hSub₁, hSub₂, hTwo, hEnergy, hRight, hLocalXXR, hLocalXHXR, hLocalHXXR, hRepR]
  have hLocalHR' : schrodingerOp m ħ V ψ r = (e g : ℂ) * ψ r := by
    rw [← hLocalHR, hEigR, hRepR]
  have hPointwise := congrFun (doubleCommutator_schrodinger m ħ V ψ hψ hψ') r
  simp only [Pi.sub_apply, positionOp] at hPointwise ⊢
  rw [hLocalHR'] at hPointwise
  linear_combination hPointwise

end Coelestis.Spectroscopy
