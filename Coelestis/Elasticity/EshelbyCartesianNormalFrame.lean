import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# EA-14 · A volume-preserving Cartesian normal frame

Extend the normalized conormal to a Euclidean orthonormal basis, then
move its coordinate to the last factor of a `2+1` product. The
resulting continuous linear map preserves Lebesgue volume, and its
last coordinate is a positive multiple of the conormal functional.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set WithLp
open scoped RealInnerProductSpace

namespace Coelestis.Elasticity

private abbrev X := Fin 3 → ℝ
private abbrev Y := Fin 2 → ℝ
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Every nonzero Cartesian conormal admits a volume-preserving normal frame. -/
theorem eshelby_cartesian_normal_frame (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    ∃ P : (Fin 3 → ℝ) ≃L[ℝ] ((Fin 2 → ℝ) × ℝ),
      MeasurePreserving P (volume : Measure (Fin 3 → ℝ)) ((volume : Measure (Fin 2 → ℝ)).prod volume) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ z, (P z).2 = c * ∑ j, n j * z j := by
  classical
  let nE : V := toLp 2 n
  have hNe : nE ≠ 0 := by
    intro h
    exact hn (by simpa only [ofLp_toLp, ofLp_zero] using congrArg (ofLp (p := 2)) h)
  let c := ‖nE‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hNe)
  let v : V := c • nE
  have hv : ‖v‖ = 1 := by
    unfold v c
    rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hNe)]
  let A : Set (Fin 3) := {0}
  have : Subsingleton A := (Set.subsingleton_coe A).2 subsingleton_singleton
  have hA : Orthonormal ℝ (A.domRestrict (fun _ : Fin 3 => v)) :=
    orthonormal_subsingleton_iff.mpr fun _ => hv
  have hDim : Module.finrank ℝ V = Fintype.card (Fin 3) := finrank_euclideanSpace
  obtain ⟨b, hBasis⟩ := hA.exists_orthonormalBasis_extension_of_card_eq hDim
  have hb : b 0 = v := hBasis 0 (mem_singleton _)
  let E₁ : X ≃L[ℝ] V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  let E₂ : V ≃L[ℝ] V := b.repr.toContinuousLinearEquiv
  let E₃ : V ≃L[ℝ] X := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let M := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let T : X ≃ₗ[ℝ] ℝ × Y :=
    { M.toEquiv with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E₄ := T.toContinuousLinearEquiv.trans (LinearIsometryEquiv.prodComm ℝ ℝ Y).toContinuousLinearEquiv
  let P := E₁.trans (E₂.trans (E₃.trans E₄))
  have h₁ : MeasurePreserving E₁ (volume : Measure X) volume := PiLp.volume_preserving_toLp (Fin 3)
  have h₂ : MeasurePreserving E₂ (volume : Measure V) volume := b.measurePreserving_repr
  have h₃ : MeasurePreserving E₃ (volume : Measure V) volume := PiLp.volume_preserving_ofLp (Fin 3)
  have h₄ : MeasurePreserving T.toContinuousLinearEquiv (volume : Measure X) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  refine ⟨P, (Measure.measurePreserving_swap.comp h₄).comp (h₃.comp (h₂.comp h₁)), c, hc, fun z => ?_⟩
  change b.repr (toLp 2 z) 0 = c * ∑ j, n j * z j
  rw [b.repr_apply_apply, hb]
  change ⟪c • nE, (toLp 2 z : V)⟫ = _
  rw [real_inner_smul_left, PiLp.inner_apply]
  simp [nE, mul_comm]

end Coelestis.Elasticity
