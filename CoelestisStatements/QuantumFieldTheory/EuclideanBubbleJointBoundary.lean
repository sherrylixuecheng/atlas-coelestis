import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleOneSidedValues
import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleRegulatorRemoval

/-!
# Fixed-invariant joint regulator removal and bubble boundary limits (QF-32)

At a fixed real invariant, take the Pauli–Villars mass to positive infinity
and the vertical boundary width to zero from above in the product filter.
The zero-momentum-subtracted bubble has both complex boundary values in
this joint limit. Their common real part is the normalized physical log
modulus integral, and their difference is the physical cut coefficient
with the normalization of the four-dimensional Euclidean bubble.

The proof separates the finite-regulator boundary values using a reference
regulator below whose threshold the invariant lies. The uniform regulator
error on bounded invariant sets then gives the product-filter limit. The
mass-sum threshold is included. Varying the real invariant during the
limit and Lorentzian contour rotation are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Common real part after zero-momentum subtraction and regulator removal. -/
noncomputable def euclideanBubblePhysicalBoundaryReal (a b s : ℝ) : ℝ :=
  Real.pi ^ 2 * (bubbleInvariantBoundaryReal a b 0 - bubbleInvariantBoundaryReal a b s)

/-- Upper-minus-lower physical jump with the normalization of the Euclidean bubble. -/
noncomputable def euclideanBubblePhysicalJump (a b s : ℝ) : ℂ :=
  -((Real.pi : ℂ) ^ 2 * unequalBubbleDiscLimit a b s)

/-- The actual zero-subtracted regulated bubble has both physical boundary values
as joint limits at fixed real invariant, with no relation between the two rates. -/
theorem euclidean_bubble_pv_joint_edges (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let R := euclideanBubblePhysicalBoundaryReal a b s
    let J := euclideanBubblePhysicalJump a b s
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (⟨s, p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic a b p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 ((R : ℂ) + J / 2)) ∧
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (⟨s, -p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic a b p.1 0) (atTop ×ˢ 𝓝[>] 0) (𝓝 ((R : ℂ) - J / 2)) := by
  sorry

/-- In the same joint limit, the upper-minus-lower discontinuity is the physical
cut alone. The cut coefficient includes zero at the mass-sum threshold. -/
theorem euclidean_bubble_pv_joint_physical_jump (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun p : ℝ × ℝ ↦ euclideanBubblePVAnalytic a b p.1 (⟨s, p.2⟩ : ℂ) -
      euclideanBubblePVAnalytic a b p.1 (⟨s, -p.2⟩ : ℂ)) (atTop ×ˢ 𝓝[>] 0)
      (𝓝 (euclideanBubblePhysicalJump a b s)) := by
  sorry

end Coelestis.QuantumFieldTheory
