import Coelestis.Astrophysics.KillingOrbitSection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

/-! AC-36.1 tests: flat coordinate checks for the rank and regularity of the translation
section, and a witness for `flrw_of_killing_algebra_translation_chart` on the flat model
`ℝ × ℝ³` with the `k = 0` space-form Killing fields lifted to the spatial factor.

The metric in the witness is the zero bilinear form. It satisfies the symmetry, Killing and
differentiability hypotheses, so the metric identities of the conclusion reduce to `0 = 0`;
the chart part of the conclusion (curve velocity independent of the translations) is the
non-degenerate content exercised here. -/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Astrophysics

open Lightlike Lightlike.SpaceForm

private abbrev Spacetime := ℝ × (Fin 3 → ℝ)

/-- Time and the three coordinate translations have the required rank in the flat model. -/
example : Module.finrank ℝ Spacetime = 4 ∧ LinearIndependent ℝ
    (Sum.elim (fun _ : Unit => ((1, 0) : Spacetime))
      (fun i : Fin 3 => ((0, Pi.single i 1) : Spacetime))) := by
  constructor
  · rw [Module.finrank_prod, Module.finrank_pi]
    simp
  · convert ((Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Fin 3))).linearIndependent using 1
    funext i
    cases i <;> simp [Module.Basis.prod_apply, Pi.basisFun_apply]

/-- The exact flat orbit projection restricts to the identity chart. -/
example :
    let Φ : ℝ × (Idx → ℝ) → Spacetime := fun p => (p.1, p.2 ∘ Sum.inl)
    let F : Spacetime → Spacetime := fun p => Φ (p.1, Sum.elim p.2 (fun _ => 0))
    ContDiffAt ℝ 1 F 0 ∧ fderiv ℝ F 0 = ContinuousLinearMap.id ℝ Spacetime := by
  dsimp only
  have hIdentity :
      (fun p : Spacetime => (p.1, Sum.elim p.2 (fun _ : Fin 3 × Fin 3 => (0 : ℝ)) ∘ Sum.inl)) =
        id := by
    funext p
    rfl
  rw [hIdentity]
  exact ⟨contDiffAt_id, (hasFDerivAt_id (0 : Spacetime)).fderiv⟩

/-! ## A flat-model witness for the translation-section chart -/

private lemma spacetime_finrank : Module.finrank ℝ Spacetime = 4 := by
  rw [Module.finrank_prod, Module.finrank_pi]
  simp

private lemma flat_independent : LinearIndependent ℝ
    (Sum.elim (fun _ : Unit => ((1, 0) : Spacetime))
      (fun i : Fin 3 => ((0, Pi.single i 1) : Spacetime))) := by
  convert ((Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Fin 3))).linearIndependent using 1
  funext i
  cases i <;> simp [Module.Basis.prod_apply, Pi.basisFun_apply]

/-- A spatial vector field lifted to spacetime with zero time component. -/
private def liftField (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Spacetime → Spacetime :=
  fun p => (0, f p.2)

/-- The flat (`k = 0`) space-form Killing fields, lifted to `ℝ × ℝ³`. -/
private def flatY (i : Idx) : Spacetime → Spacetime := liftField (SpaceForm.X 0 i)

/-- The static observer `t ↦ (t, 0)` and its velocity. -/
private def curve (t : ℝ) : Spacetime := (t, 0)

private def curveVel (_ : ℝ) : Spacetime := (1, 0)

/-- The zero bilinear form (see the module note). -/
private def zeroMetric : Spacetime → Spacetime →L[ℝ] Spacetime →L[ℝ] ℝ := fun _ => 0

private lemma contDiff_X (i : Idx) : ContDiff ℝ 1 (SpaceForm.X 0 i) := by
  rcases i with m | ⟨a, b⟩
  · have hP : SpaceForm.P 0 m = fun _ => (Pi.single m 1 : Fin 3 → ℝ) := by
      funext x
      simp [SpaceForm.P]
    show ContDiff ℝ 1 (SpaceForm.P 0 m)
    rw [hP]
    exact contDiff_const
  · have hR : SpaceForm.R a b = SpaceForm.dR a b := by
      funext y
      simp [SpaceForm.R, SpaceForm.dR]
    show ContDiff ℝ 1 (SpaceForm.R a b)
    rw [hR]
    exact (SpaceForm.dR a b).contDiff

private lemma contDiff_flatY (i : Idx) : ContDiff ℝ 1 (flatY i) := by
  have hLift : ContDiff ℝ 1 (fun p : Spacetime => ((0 : ℝ), SpaceForm.X 0 i p.2)) :=
    contDiff_const.prodMk ((contDiff_X i).comp contDiff_snd)
  exact hLift

private lemma lieBracket_liftField {f g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (p : Spacetime)
    (hf : DifferentiableAt ℝ f p.2) (hg : DifferentiableAt ℝ g p.2) :
    VectorField.lieBracket ℝ (liftField f) (liftField g) p =
      (0, VectorField.lieBracket ℝ f g p.2) := by
  have hF : HasFDerivAt (liftField f)
      ((0 : Spacetime →L[ℝ] ℝ).prod
        ((fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hf.hasFDerivAt.comp p hasFDerivAt_snd)
  have hG : HasFDerivAt (liftField g)
      ((0 : Spacetime →L[ℝ] ℝ).prod
        ((fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk (hg.hasFDerivAt.comp p hasFDerivAt_snd)
  rw [VectorField.lieBracket_eq, VectorField.lieBracket_eq]
  dsimp only
  rw [hF.fderiv, hG.fderiv]
  ext <;> simp [liftField]

private lemma flatY_bracket (i j : Idx) (y : Spacetime) :
    VectorField.lieBracket ℝ (flatY i) (flatY j) y = ∑ e, SpaceForm.S 0 i j e • flatY e y := by
  show VectorField.lieBracket ℝ (liftField (SpaceForm.X 0 i)) (liftField (SpaceForm.X 0 j)) y =
    ∑ e, SpaceForm.S 0 i j e • liftField (SpaceForm.X 0 e) y
  rw [lieBracket_liftField y ((contDiff_X i).differentiable one_ne_zero y.2)
    ((contDiff_X j).differentiable one_ne_zero y.2), SpaceForm.lieBracket_X]
  ext
  · simp [Prod.fst_sum, liftField]
  · simp [Prod.snd_sum, liftField]

private lemma flatY_translation (i : Fin 3) (t : ℝ) :
    flatY (.inl i) (curve t) = (0, Pi.single i 1) := by
  simp [flatY, liftField, curve, SpaceForm.P]

private lemma flatY_rotation (t : ℝ) (a b : Fin 3) : flatY (.inr (a, b)) (curve t) = 0 := by
  simp [flatY, liftField, curve, SpaceForm.R]

private lemma flatY_independent : LinearIndependent ℝ
    (Sum.elim (fun _ : Unit => curveVel 0) (fun i : Fin 3 => flatY (.inl i) (curve 0))) := by
  have hEq : (Sum.elim (fun _ : Unit => curveVel 0) (fun i : Fin 3 => flatY (.inl i) (curve 0))) =
      Sum.elim (fun _ : Unit => ((1, 0) : Spacetime))
        (fun i : Fin 3 => ((0, Pi.single i 1) : Spacetime)) := by
    funext i
    cases i <;> simp [curveVel, flatY_translation]
  rw [hEq]
  exact flat_independent

/-- Known answer: the flat translation fields are the coordinate unit vectors at the origin of
space, and the rotation fields vanish there. -/
example : flatY (.inl 1) (curve 2) = (0, ![0, 1, 0]) ∧ flatY (.inr (0, 2)) (curve 2) = 0 := by
  refine ⟨?_, flatY_rotation 2 0 2⟩
  rw [flatY_translation]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Non-vacuity witness: every hypothesis of `flrw_of_killing_algebra_translation_chart` is
discharged on the flat model with the lifted `k = 0` Killing fields, the static observer
through the origin and the zero bilinear form. -/
example : ∃ ε : ℝ, 0 < ε := by
  obtain ⟨ε, _, _, hε, -⟩ := flrw_of_killing_algebra_translation_chart 0 spacetime_finrank
    zeroMetric flatY curve curveVel 0 one_pos
    (fun i => (contDiff_flatY i).contDiffAt)
    (fun i y _ => (contDiff_flatY i).differentiable one_ne_zero y)
    (fun y _ => by unfold zeroMetric; exact differentiableAt_const _)
    (fun i y _ u w => by unfold zeroMetric; simp)
    (fun i j y _ => flatY_bracket i j y)
    (fun y _ u w => by simp [zeroMetric])
    (fun t => (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : Fin 3 → ℝ)))
    (fun t a b => flatY_rotation t a b)
    flatY_independent
  exact ⟨ε, hε⟩

end Coelestis.Astrophysics
