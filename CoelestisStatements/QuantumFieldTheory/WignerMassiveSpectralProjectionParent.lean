import CoelestisStatements.QuantumFieldTheory.WignerMassivePoincareParent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# QF-02 · Translation spectral projections on the massive shell

Spatial translations in the inhomogeneous Wigner formula supply all Euclidean
characters of the three-momentum chart. Uniqueness of the characteristic
function of finite measures gives Fourier uniqueness for integrable complex
densities. Consequently, a closed translation-invariant L² subspace is
stable under every measurable indicator projection.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)




/-- The Euclidean Fourier characters separate integrable complex densities
with respect to any sigma-finite measure on the spatial chart. -/
theorem wigner_fourier_density_unique {μ : Measure V3} [SigmaFinite μ]
    {F : V3 → ℂ} (hF : Integrable F μ)
    (hZero : ∀ t : V3, (∫ p, F p * Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I) ∂μ) = 0) :
    F =ᵐ[μ] 0 := by
  sorry

/-- A closed translation-invariant subspace of the actual massive induced
representation is invariant under all measurable spatial momentum projections.
Its vectors are pointwise orthogonal almost everywhere to every vector of its
Hilbert orthogonal complement. -/
theorem wigner_massive_translation_spectral_projections {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [DistribMulAction Spin A] [MulAction Spin V3] (m : ℝ)
    (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V))
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost ρ k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp V 2 (wignerMassiveMeasure m)))
    (hClosed : IsClosed (P : Set (Lp V 2 (wignerMassiveMeasure m))))
    (hInvariant : ∀ (a : A) (f : Lp V 2 (wignerMassiveMeasure m)), f ∈ P →
      W (SemidirectProduct.inl (Multiplicative.ofAdd a)) f ∈ P) :
    (∀ f ∈ P, ∀ g ∈ Pᗮ, ∀ᵐ p ∂wignerMassiveMeasure m, ⟪g p, f p⟫_ℂ = 0) ∧
    ∀ (f : Lp V 2 (wignerMassiveMeasure m)), f ∈ P → ∀ s : Set V3, MeasurableSet s →
      ∃ F ∈ P, ⇑F =ᵐ[wignerMassiveMeasure m] s.indicator (⇑f) := by
  sorry

end Coelestis.QuantumFieldTheory
