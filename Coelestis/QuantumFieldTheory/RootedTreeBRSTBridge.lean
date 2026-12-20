import Coelestis.QuantumFieldTheory.RootedTreeHaarSlice
import Coelestis.QuantumFieldTheory.BRSTGaugePolynomial

/-!
# QF-27 · Finite rooted-tree Haar slice and BRST bridge

This finite graph bridge combines the rooted-tree Haar gauge-slice identity
with the square-zero BRST polynomial sector.  It follows the finite
Faddeev--Popov/BRST route of Faddeev--Popov (1967) and Becchi--Rouet--Stora
(1975); see https://doi.org/10.1016/0029-5582(67)90001-9 and
https://doi.org/10.1016/0370-1573(76)90048-9.  It does not assert continuum
Yang--Mills path-integral gauge independence.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

open MeasureTheory
open scoped BigOperators

theorem rooted_tree_brst_slice_bridge
    {G R ι : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] [Ring R] [Fintype ι]
    {k : ℕ} (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (parent : ℕ → ℕ) (hParent : ∀ j, parent j ≤ j)
    (head tail : ι → Fin (k + 1)) (F : (Fin k → G) × (ι → G) → ℝ)
    (hF : Measurable F)
    (hInvariant : ∀ (U : Fin k → G) (X : ι → G) (g : ℕ → G), g 0 = 1 →
      F ((fun j : Fin k => g (j.val + 1) * U j * (g (parent j))⁻¹),
        fun e => g (head e) * X e * (g (tail e))⁻¹) = F (U, X))
    (s : R →+ R) (graded : Bool → Set R)
    (hDegree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (hLeibniz : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (terms : Finset ι) (words : ι → List R) (coeff : ι → ℤ)
    (a b c : R) (ha : a ∈ graded false) (hb : b ∈ graded true)
    (hc : c ∈ graded true) (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b)) (hC : s c = -(c * c)) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i, x = a ∨ x = b ∨ x = c) :
    (let μT : Measure (Fin k → G) := Measure.pi fun _ => ν
     let μX : Measure (ι → G) := Measure.pi fun _ => ν
     (∫ p, F p ∂(μT.prod μX)) = ∫ X, F (1, X) ∂μX) ∧
      s (s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  dsimp only
  exact ⟨finite_tree_haar_slice ν parent hParent head tail F hF hInvariant,
    brst_gauge_polynomial_square s graded hDegree hLeibniz terms words coeff a b c
      ha hb hc hA hB hC hUnit hWords⟩


/-- Conditional bridge from finite slice/Jacobian identities to a limiting value.

If each finite rooted-tree or affine slice integral agrees with its inverse
Jacobian and both sequences converge, the limiting slice value agrees with the
limiting Jacobian value.  The BRST polynomial sector is carried along under the
same hypotheses.  No existence or regularity of a continuum path integral is
asserted beyond the two stated convergence assumptions. -/
theorem finite_to_conditional_continuum_brst_bridge
    {R : Type*} [Ring R]
    (sliceIntegral inverseJacobian : ℕ → ℝ) (sliceLimit jacobianLimit : ℝ)
    (hFinite : ∀ n, sliceIntegral n = inverseJacobian n)
    (hSliceLimit : Tendsto sliceIntegral atTop (𝓝 sliceLimit))
    (hJacobianLimit : Tendsto inverseJacobian atTop (𝓝 jacobianLimit))
    (s : R →+ R) (graded : Bool → Set R)
    (hDegree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (hLeibniz : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (terms : Finset ℕ) (words : ℕ → List R) (coeff : ℕ → ℤ)
    (a b c : R) (ha : a ∈ graded false) (hb : b ∈ graded true)
    (hc : c ∈ graded true) (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b)) (hC : s c = -(c * c)) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i, x = a ∨ x = b ∨ x = c) :
    sliceLimit = jacobianLimit ∧
      s (s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  have hEventually : sliceIntegral =ᶠ[atTop] inverseJacobian :=
    Filter.Eventually.of_forall hFinite
  have hSliceToJac : Tendsto sliceIntegral atTop (𝓝 jacobianLimit) :=
    hJacobianLimit.congr' hEventually.symm
  exact ⟨tendsto_nhds_unique hSliceLimit hSliceToJac,
    brst_gauge_polynomial_square s graded hDegree hLeibniz terms words coeff a b c
      ha hb hc hA hB hC hUnit hWords⟩

end Coelestis.QuantumFieldTheory
