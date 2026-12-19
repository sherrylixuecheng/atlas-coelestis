import CoelestisStatements.QuantumFieldTheory.RootedTreeGauge

/-!
# QF-27 · Exact finite graph Haar gauge slice

Fix a finite ordered rooted tree and add arbitrary off-tree links with
specified endpoints. The rooted gauge determined by the tree links
transports each extra link by a left and a right multiplication.
These translations preserve the product of normalized two-sided Haar
measures for every tree configuration. Joint measurability of group
multiplication and measurability of inversion make the transport
measurable in both tree and off-tree links. Consequently the
transported extra links retain their original distribution, and the
Bochner integral of a measurable invariant observable agrees with its
integral on the identity-tree slice. This gives the finite graph
measure step of gauge fixing. General transverse slices and ghost
integration are outside its scope.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

variable {G : Type*} [Group G] {k : ℕ} {ι : Type*}

/-- Extend tree links past the finite vertex set by the identity. -/
def finiteTreeLinks (U : Fin k → G) (j : ℕ) : G :=
  if hj : j < k then U ⟨j, hj⟩ else 1

/-- The usual ordered-tree recursion applied to the finite links. -/
def finiteTreeGauge (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j) (U : Fin k → G) :
    ℕ → G :=
  basedTreeGauge parent hParent (finiteTreeLinks U)

/-- Gauge-transform the off-tree link variables using the gauge prescribed
by the tree coordinates. -/
def finiteTreeTransport (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j)
    (head tail : ι → Fin (k + 1)) (U : Fin k → G) (X : ι → G) : ι → G :=
  fun e => finiteTreeGauge parent hParent U (head e) * X e *
    (finiteTreeGauge parent hParent U (tail e))⁻¹

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- The transported links and the original tree links have product Haar
law, so the transported links are independent of the tree variables. -/
theorem finite_tree_transport_measure_preserving [Fintype ι] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j) (head tail : ι → Fin (k + 1)) :
    let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
    let μX : Measure (ι → G) := Measure.pi fun _ => ν
    MeasurePreserving (fun p : (Fin k → G) × (ι → G) =>
      (p.1, finiteTreeTransport parent hParent head tail p.1 p.2))
      (μT.prod μX) (μT.prod μX) := by
  sorry

/-- A gauge-invariant expectation can be integrated on the identity-tree
slice with the original normalized product Haar measure on off-tree links. -/
theorem finite_tree_haar_slice [Fintype ι] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j) (head tail : ι → Fin (k + 1))
    (F : (Fin k → G) × (ι → G) → ℝ) (hF : Measurable F)
    (hInvariant : ∀ (U : Fin k → G) (X : ι → G) (g : ℕ → G), g 0 = 1 →
      F ((fun j : Fin k => g (j.val + 1) * U j * (g (parent j))⁻¹),
        fun e => g (head e) * X e * (g (tail e))⁻¹) = F (U, X)) :
    let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
    let μX : Measure (ι → G) := Measure.pi fun _ => ν
    (∫ p, F p ∂(μT.prod μX)) = ∫ X, F (1, X) ∂μX := by
  sorry

end Coelestis.QuantumFieldTheory
