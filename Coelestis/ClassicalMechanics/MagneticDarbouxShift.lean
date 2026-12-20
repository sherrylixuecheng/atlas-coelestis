import Mathlib

/-!
# CM-25 · Darboux chart for coupled exact magnetic twists

A position-dependent translation of momentum removes the antisymmetric
derivative of a vector potential. The potential may couple all coordinates.
Both chart directions are smooth. This covers exact base-space twists, not
arbitrary symplectic forms mixing position and momentum on a manifold.
-/

set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Coelestis.ClassicalMechanics

/-- The global coordinate change has an explicit smooth inverse. -/
theorem magnetic_darboux_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (ha : ContDiff ℝ ∞ A) :
    ∃ e : (E × E) ≃ (E × E), (∀ z, e z = (z.1, z.2 + A z.1)) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let translate : (E × E) ≃ (E × E) := Equiv.prodCongrRight fun q => Equiv.addRight (A q)
  let liftPotential (z : E × E) := ((0 : E), A z.1)
  have hLift : ContDiff ℝ ∞ liftPotential :=
    contDiff_const.prodMk (ha.comp contDiff_fst)
  have hForward : (translate : E × E → E × E) = fun z => z + liftPotential z := by
    funext z
    rcases z with ⟨q, p⟩
    simp [translate, liftPotential]
  have hBackward : (translate.symm : E × E → E × E) = fun z => z - liftPotential z := by
    funext z
    rcases z with ⟨q, p⟩
    simp [translate, liftPotential, sub_eq_add_neg]
  refine ⟨translate, fun z => rfl, ?_, ?_⟩
  · rw [hForward]
    exact contDiff_id.add hLift
  · rw [hBackward]
    exact contDiff_id.sub hLift

/-- Pull back the canonical pairing along the actual differential. -/
theorem magnetic_darboux_pullback {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E → E) (z u v : E × E) (ha : DifferentiableAt ℝ A z.1) :
    let D := fderiv ℝ (fun x : E × E => (x.1, x.2 + A x.1)) z
    ⟪(D u).1, (D v).2⟫ - ⟪(D v).1, (D u).2⟫ =
      (⟪u.1, v.2⟫ - ⟪v.1, u.2⟫) +
        (⟪u.1, fderiv ℝ A z.1 v.1⟫ - ⟪v.1, fderiv ℝ A z.1 u.1⟫) := by
  let L : (E × E) →L[ℝ] (E × E) :=
    (0 : (E × E) →L[ℝ] E).prod ((fderiv ℝ A z.1).comp (ContinuousLinearMap.fst ℝ E E))
  -- The shift is the identity plus a map taking values only in the momentum coordinate.
  have hLift : HasFDerivAt (fun x : E × E => ((0 : E), A x.1)) L z :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : E) z).prodMk
      (ha.hasFDerivAt.comp z hasFDerivAt_fst)
  have hSplit : (fun x : E × E => (x.1, x.2 + A x.1)) =
      id + (fun x : E × E => ((0 : E), A x.1)) := by
    funext x
    rcases x with ⟨q, p⟩
    simp
  have hDeriv : fderiv ℝ (fun x : E × E => (x.1, x.2 + A x.1)) z =
      ContinuousLinearMap.id ℝ (E × E) + L := by
    rw [hSplit]
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).add hLift).fderiv
  have hApply (w : E × E) :
      (ContinuousLinearMap.id ℝ (E × E) + L) w = (w.1, w.2 + fderiv ℝ A z.1 w.1) := by
    rcases w with ⟨q, p⟩
    simp [L]
  dsimp only
  rw [hDeriv, hApply u, hApply v]
  simp only [inner_add_right]
  abel

/-- The magnetic chart leaves the configuration coordinate unchanged. -/
theorem magnetic_darboux_chart_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) (ha : ContDiff ℝ ∞ A) :
    ∃ e : (E × E) ≃ (E × E), ∀ z, (e z).1 = z.1 := by
  obtain ⟨e, he, _, _⟩ := magnetic_darboux_chart A ha
  exact ⟨e, fun z => by simpa [he z]⟩

end Coelestis.ClassicalMechanics
