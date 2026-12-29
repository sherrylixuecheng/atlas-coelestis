import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# QF-11 · All Hessian zero modes of the classical radial quartic

For a real inner-product field space, take the potential
V(x) = λ (‖x‖² − r²)² and a vacuum v with ‖v‖² = r². The Hessian is
the rank-one form 8λ ⟨v,u⟩ ⟨v,w⟩. With λ > 0 and v ≠ 0 its kernel
is exactly the hyperplane orthogonal to v. When the field space is finite
dimensional there is one radial direction and dim(E)−1 flat directions.

These are classical finite-field-space Hessian modes. The quantum
spectrum and infrared limit of a field theory are separate results.
Catalogue id: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped RealInnerProductSpace InnerProductSpace

/-- The radial quartic potential in a real inner-product space. -/
noncomputable def goldstoneRadialQuartic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (coupling r : ℝ) (x : E) : ℝ :=
  coupling * (‖x‖ ^ 2 - r ^ 2) ^ 2

/-- The Hessian at a vacuum is the rank-one radial bilinear form. -/
theorem goldstone_radial_quartic_hessian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (coupling r : ℝ) (v u w : E)
    (hv : ‖v‖ ^ 2 = r ^ 2) :
    fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic coupling r)) v u w =
      8 * coupling * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ := by
  have hGrad : fderiv ℝ (goldstoneRadialQuartic coupling r) =
      fun x : E => (4 * coupling * (‖x‖ ^ 2 - r ^ 2)) • innerSL ℝ x := by
    funext x
    have hx := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (r ^ 2)).pow 2).const_mul coupling)
    have hPot : fderiv ℝ (goldstoneRadialQuartic coupling r) x =
        coupling • ((2 • (‖x‖ ^ 2 - r ^ 2) ^ (2 - 1 : ℕ)) • (2 • innerSL ℝ x)) :=
      hx.fderiv
    rw [hPot]
    ext z
    simp [smul_eq_mul, two_smul]
    <;> ring
  have hc := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.sub_const (r ^ 2)).const_mul (4 * coupling)
  have hInner : HasFDerivAt (fun x : E => innerSL ℝ x)
      (innerSL ℝ (E := E)) v := (innerSL ℝ).hasFDerivAt
  have h := hc.smul hInner
  change HasFDerivAt (fun x : E => (4 * coupling * (‖x‖ ^ 2 - r ^ 2)) • innerSL ℝ x) _ v at h
  rw [hGrad, h.fderiv]
  simp [hv, smul_eq_mul, ContinuousLinearMap.smulRight_apply] <;> ring <;> simp

/-- A direction is annihilated by the Hessian exactly when orthogonal to the vacuum. -/
theorem goldstone_radial_quartic_kernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {coupling r : ℝ} (hCoupling : 0 < coupling)
    (v u : E) (hv : ‖v‖ ^ 2 = r ^ 2) (hNonzero : v ≠ 0) :
    fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic coupling r)) v u = 0 ↔
      u ∈ LinearMap.ker (innerSL ℝ v).toLinearMap := by
  rw [LinearMap.mem_ker]
  change _ ↔ ⟪v, u⟫_ℝ = 0
  constructor
  · intro hZero
    have h := DFunLike.congr_fun hZero v
    rw [goldstone_radial_quartic_hessian coupling r v u v hv, ContinuousLinearMap.zero_apply,
      real_inner_self_eq_norm_sq] at h
    have hNorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hNonzero)
    have hFirst := (mul_eq_zero.mp h).resolve_right hNorm.ne'
    exact (mul_eq_zero.mp hFirst).resolve_left (by positivity)
  · intro hOrth
    ext w
    rw [goldstone_radial_quartic_hessian coupling r v u w hv, hOrth]
    simp

/-- The zero-mode subspace has codimension one in finite field space. -/
theorem goldstone_radial_quartic_nullity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {coupling r : ℝ} (hCoupling : 0 < coupling) (v : E) (hv : ‖v‖ ^ 2 = r ^ 2) (hNonzero : v ≠ 0) :
    Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic coupling r)) v).toLinearMap) + 1 =
      Module.finrank ℝ E := by
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hKer :
      LinearMap.ker (fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic coupling r)) v).toLinearMap =
        LinearMap.ker f := by
    ext u
    change fderiv ℝ (fderiv ℝ (goldstoneRadialQuartic coupling r)) v u = 0 ↔
      u ∈ LinearMap.ker f
    exact goldstone_radial_quartic_kernel hCoupling v u hv hNonzero
  rw [hKer]
  have hSelf : 0 < ⟪v, v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hNonzero)
  have hRange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (fun s => by
    refine ⟨(s / ⟪v, v⟫_ℝ) • v, ?_⟩
    change ⟪v, (s / ⟪v, v⟫_ℝ) • v⟫_ℝ = s
    rw [real_inner_smul_right, div_mul_cancel₀ _ hSelf.ne'])
  have hDim := f.finrank_range_add_finrank_ker
  rw [hRange, finrank_top, Module.finrank_self, add_comm] at hDim
  exact hDim

end Coelestis.QuantumFieldTheory
