import CoelestisStatements.QuantumFieldTheory.WignerMassiveScalarParent

/-!
# QF-02 · Matrix coefficients and Haar transport for irreducible fibers

An irreducible isometric fiber action separates vectors by matrix coefficients
against any one nonzero vector. Left multiplication of a Haar-distributed
group parameter and Fubini allow a fixed observation vector to use this
criterion almost everywhere. The fiber group need not have a countable set
of elements; continuity and positive measure on open sets are used instead.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Coelestis.QuantumFieldTheory

/-- A unitary fiber is irreducible when it has only trivial closed invariant
complex linear subspaces. -/
def wignerFiberIrreducible {H V : Type*} [Monoid H] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ρ : H →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∀ P : Submodule ℂ V, IsClosed (P : Set V) →
    (∀ (k : H) (v : V), v ∈ P → ρ k v ∈ P) → P = ⊥ ∨ P = ⊤

/-- Against a fixed nonzero observation vector, the coefficients of the
fiber orbit of a vector cannot all vanish unless that vector is zero. -/
theorem wigner_irreducible_fiber_coefficient_separates {H V : Type*}
    [Monoid H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (hIrred : wignerFiberIrreducible ρ)
    {u v : V} (hu : u ≠ 0) (hCoe : ∀ k : H, ⟪u, ρ k v⟫_ℂ = 0) : v = 0 := by
  sorry

/-- Strong continuity of a family of linear isometric equivalences gives
continuity of evaluation on the product with the fiber. -/
theorem wigner_fiber_evaluation_continuous {H V : Type*}
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : H → V ≃ₗᵢ[ℂ] V) (hContinuous : ∀ v : V, Continuous fun k => ρ k v) :
    Continuous (fun z : H × V => ρ z.1 z.2) := by
  sorry

/-- For a measurable vector on a group parameter, an almost-everywhere zero
coefficient against a fixed nonzero observer forces the vector to vanish
almost everywhere if left translates act through a strongly continuous
irreducible fiber. -/
theorem wigner_ae_vector_zero_of_haar_stabilizer_coefficients {G H V : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Monoid H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    (ν : Measure G) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (η : Measure H) [SigmaFinite η] [η.IsOpenPosMeasure]
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (hContinuous : ∀ v : V, Continuous fun k => ρ k v)
    (hIrred : wignerFiberIrreducible ρ)
    (j : H → G) (hj : Measurable j) (F : G → V) (hF : Measurable F)
    (hTranslate : ∀ (k : H) (g : G), F (j k * g) = ρ k (F g))
    (u : V) (hu : u ≠ 0) (hZero : ∀ᵐ g ∂ν, ⟪u, F g⟫_ℂ = 0) :
    F =ᵐ[ν] 0 := by
  sorry

end Coelestis.QuantumFieldTheory
