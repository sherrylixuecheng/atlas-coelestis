import CoelestisStatements.QuantumFieldTheory.WignerMassiveSpectralProjectionParent
import Mathlib.MeasureTheory.Group.Prod

/-!
# QF-02 · Irreducibility of the scalar future massive representation

A set which contains Haar-almost every point of one orbit map has full
measure for any invariant sigma-finite orbit measure. This follows from
transitivity, quasi-invariance of Haar measure under right translation
and Fubini. Applied to the zero set of a scalar L² vector, the pointwise
orthogonality from the translation spectral argument excludes nonzero
vectors on both sides of a closed invariant subspace.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Matrix MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

/-- Full measure along one group orbit map implies full measure for the
invariant orbit measure of a transitive measurable action. -/
theorem wigner_transitive_orbit_full_measure {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    (ν : Measure G) [SigmaFinite ν] [ν.IsMulLeftInvariant] [NeZero ν]
    (μ : Measure X) [SigmaFinite μ]
    (hAction : Measurable (fun z : G × X => z.1 • z.2))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (x₀ : X) (hReach : ∀ x : X, ∃ g : G, g • x₀ = x)
    (s : Set X) (hs : MeasurableSet s) (hOrbit : ∀ᵐ g ∂ν, g • x₀ ∈ s) :
    ∀ᵐ x ∂μ, x ∈ s := by
  sorry

/-- The actual massive Wigner formula with trivial scalar little-group action
has only trivial closed invariant complex subspaces. -/
theorem wigner_massive_scalar_closed_submodule_irreducible
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin V3]
    {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp ℂ 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost 1 k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp ℂ 2 (wignerMassiveMeasure m)))
    (hClosed : IsClosed (P : Set (Lp ℂ 2 (wignerMassiveMeasure m))))
    (hInvariant : ∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)), f ∈ P → W k f ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
  sorry

end Coelestis.QuantumFieldTheory
