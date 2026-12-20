import CoelestisStatements.QuantumFieldTheory.GaugeOrbitInsertion
import CoelestisStatements.QuantumFieldTheory.BRSTGaugePolynomial
import CoelestisStatements.QuantumFieldTheory.GhostResponseDeterminant

/-!
# QF-27 · Gauge-slice independence assembled with BRST polynomial nilpotency

This parent theorem records the explicit finite-dimensional interface between
normalized Faddeev--Popov slice independence and the square-zero BRST action on
the supplied polynomial sector.  The analytic slice equality and algebraic
nilpotency are hypotheses delivered by the two component results.

Human route: Faddeev--Popov (1967), Becchi--Rouet--Stora (1975), and Tyutin's
BRST formulation; see https://doi.org/10.1016/0029-5582(67)90001-9 and
https://doi.org/10.1016/0370-1573(76)90048-9. Continuum Yang--Mills integration
is outside this contract.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory
open scoped BigOperators

theorem gauge_orbit_brst_parent_assembly {G X R : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [Ring R] (ν : Measure G) [IsProbabilityMeasure ν]
    (μ : Measure X) [SFinite μ] (act : G → X ≃ᵐ X) (f : X → ℝ)
    (w₁ w₂ : X → ℝ)
    (hp : ∀ g, MeasurePreserving (act g) μ μ)
    (hi : ∀ g x, f (act g x) = f x)
    (h₁ : ∀ᵐ x ∂μ, (∫ g, w₁ (act g x) ∂ν) = 1)
    (h₂ : ∀ᵐ x ∂μ, (∫ g, w₂ (act g x) ∂ν) = 1)
    (i₁ : Integrable (fun p : X × G => f p.1 * w₁ (act p.2 p.1)) (μ.prod ν))
    (i₂ : Integrable (fun p : X × G => f p.1 * w₂ (act p.2 p.1)) (μ.prod ν))
    (s : R →+ R) (graded : Bool → Set R)
    (hDegree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (hLeibniz : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (terms : Finset ℕ) (words : ℕ → List R) (coeff : ℕ → ℤ)
    (a b c : R) (ha : a ∈ graded false) (hb : b ∈ graded true)
    (hc : c ∈ graded true) (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b)) (hC : s c = -(c * c)) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i, x = a ∨ x = b ∨ x = c) :
    (∫ x, f x * w₁ x ∂μ) = ∫ x, f x * w₂ x ∂μ ∧
      s (s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  exact ⟨gauge_slice_independent ν μ act f w₁ w₂ hp hi h₁ h₂ i₁ i₂,
    brst_gauge_polynomial_square s graded hDegree hLeibniz terms words coeff a b c
      ha hb hc hA hB hC hUnit hWords⟩

theorem gauge_slice_independent_of_common_normalization
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure X) [SFinite μ]
    (act : G → X ≃ᵐ X) (f : X → ℝ) (w₁ w₂ : X → ℝ) (c : ℝ)
    (hp : ∀ g, MeasurePreserving (act g) μ μ) (hi : ∀ g x, f (act g x) = f x)
    (h₁ : ∀ᵐ x ∂μ, (∫ g, w₁ (act g x) ∂ν) = c)
    (h₂ : ∀ᵐ x ∂μ, (∫ g, w₂ (act g x) ∂ν) = c)
    (i₁ : Integrable (fun p : X × G => f p.1 * w₁ (act p.2 p.1)) (μ.prod ν))
    (i₂ : Integrable (fun p : X × G => f p.1 * w₂ (act p.2 p.1)) (μ.prod ν)) :
    (∫ x, f x * w₁ x ∂μ) = ∫ x, f x * w₂ x ∂μ := by
  exact (gauge_orbit_insertion ν μ act f w₁ c hp hi h₁ i₁).trans
    (gauge_orbit_insertion ν μ act f w₂ c hp hi h₂ i₂).symm

theorem gauge_orbit_brst_common_normalization_assembly {G X R : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [Ring R] (ν : Measure G) [IsProbabilityMeasure ν]
    (μ : Measure X) [SFinite μ] (act : G → X ≃ᵐ X) (f : X → ℝ)
    (w₁ w₂ : X → ℝ) (cNorm : ℝ)
    (hp : ∀ g, MeasurePreserving (act g) μ μ)
    (hi : ∀ g x, f (act g x) = f x)
    (h₁ : ∀ᵐ x ∂μ, (∫ g, w₁ (act g x) ∂ν) = cNorm)
    (h₂ : ∀ᵐ x ∂μ, (∫ g, w₂ (act g x) ∂ν) = cNorm)
    (i₁ : Integrable (fun p : X × G => f p.1 * w₁ (act p.2 p.1)) (μ.prod ν))
    (i₂ : Integrable (fun p : X × G => f p.1 * w₂ (act p.2 p.1)) (μ.prod ν))
    (s : R →+ R) (graded : Bool → Set R)
    (hDegree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (hLeibniz : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (terms : Finset ℕ) (words : ℕ → List R) (coeff : ℕ → ℤ)
    (a b c : R) (ha : a ∈ graded false) (hb : b ∈ graded true)
    (hc : c ∈ graded true) (hA : s a = -b - (c * a - a * c))
    (hB : s b = -(b * c + c * b)) (hC : s c = -(c * c)) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i, x = a ∨ x = b ∨ x = c) :
    (∫ x, f x * w₁ x ∂μ) = ∫ x, f x * w₂ x ∂μ ∧
      s (s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  exact ⟨gauge_slice_independent_of_common_normalization ν μ act f w₁ w₂ cNorm hp hi h₁ h₂ i₁ i₂,
    brst_gauge_polynomial_square s graded hDegree hLeibniz terms words coeff a b c
      ha hb hc hA hB hC hUnit hWords⟩

/-! A concrete finite-dimensional affine slice carries the determinant and
orientation factors together with an exact BRST gauge-fixing term. -/
theorem gauge_orbit_brst_affine_parent_assembly
    {n : ℕ} {R ι : Type*} [Ring R] [Fintype ι]
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (c : Fin n → ℝ) (w : (Fin n → ℝ) → ℝ)
    (hw : (∫ y, w y) = 1)
    (s : R →+ R) (graded : Bool → Set R)
    (degree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (rule : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (bar B F : ι → R) (hbar : ∀ i, bar i ∈ graded true)
    (hB : ∀ i, s (bar i) = B i) (haux : ∀ i, s (B i) = 0)
    (hF : ∀ i, s (s (F i)) = 0) :
    (∃! g, L g + c = 0) ∧
      |LinearMap.det L.toLinearMap| * (∫ g, w (L g + c)) = 1 ∧
      (ghostTop n (exteriorPower.ιMulti ℝ n
        (fun i j => LinearMap.toMatrix' L.toLinearMap i j)) *
        (∫ g, w (L g + c)) =
        if 0 < LinearMap.det L.toLinearMap then 1 else -1) ∧
      (s (∑ i, bar i * F i) = (∑ i, (B i * F i - bar i * s (F i))) ∧
        s (∑ i, (B i * F i - bar i * s (F i))) = 0) := by
  exact ⟨affine_faddeevPopov_unique_slice L c,
    affine_faddeevPopov_insertion MeasureTheory.volume L c w hw,
    ghost_affine_insertion L c w hw,
    brst_gauge_fixing_exact s graded degree rule bar B F hbar hB haux hF⟩

/-! The affine Faddeev--Popov insertion also identifies the normalized
slice integral itself with the inverse absolute Jacobian. -/
theorem gauge_orbit_affine_normalized_integral
    {n : ℕ} (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (c : Fin n → ℝ) (w : (Fin n → ℝ) → ℝ)
    (hw : (∫ y, w y) = 1) :
    (∫ g, w (L g + c)) = |LinearMap.det L.toLinearMap|⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa [mul_comm] using affine_faddeevPopov_insertion MeasureTheory.volume L c w hw

/-! Combining the normalized affine integral with the ghost insertion leaves
only the orientation sign of the gauge slice. -/
theorem gauge_orbit_affine_ghost_orientation_normalized
    {n : ℕ} (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (c : Fin n → ℝ) (w : (Fin n → ℝ) → ℝ)
    (hw : (∫ y, w y) = 1) :
    ghostTop n (exteriorPower.ιMulti ℝ n
      (fun i j => LinearMap.toMatrix' L.toLinearMap i j)) *
      |LinearMap.det L.toLinearMap|⁻¹ =
        if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
  rw [← gauge_orbit_affine_normalized_integral L c w hw]
  exact ghost_affine_insertion L c w hw

/-- Finite-dimensional parent bridge: the normalized affine orbit integral and
    square-zero BRST polynomial sector hold together in one explicit contract. -/
theorem gauge_orbit_brst_affine_normalized_bridge
    {n : ℕ} {R : Type*} [Ring R]
    (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (c : Fin n → ℝ) (w : (Fin n → ℝ) → ℝ)
    (hw : (∫ y, w y) = 1)
    (s : R →+ R) (graded : Bool → Set R)
    (hDegree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (hLeibniz : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (terms : Finset ℕ) (words : ℕ → List R) (coeff : ℕ → ℤ)
    (a b cGhost : R) (ha : a ∈ graded false) (hb : b ∈ graded true)
    (hc : cGhost ∈ graded true)
    (hA : s a = -b - (cGhost * a - a * cGhost))
    (hB : s b = -(b * cGhost + cGhost * b))
    (hC : s cGhost = -(cGhost * cGhost)) (hUnit : s 1 = 0)
    (hWords : ∀ i ∈ terms, ∀ x ∈ words i, x = a ∨ x = b ∨ x = cGhost) :
    (∫ g, w (L g + c)) = |LinearMap.det L.toLinearMap|⁻¹ ∧
      s (s (∑ i ∈ terms, coeff i • (words i).prod)) = 0 := by
  exact ⟨gauge_orbit_affine_normalized_integral L c w hw,
    brst_gauge_polynomial_square s graded hDegree hLeibniz terms words coeff a b cGhost
      ha hb hc hA hB hC hUnit hWords⟩

end Coelestis.QuantumFieldTheory

