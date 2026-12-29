import Coelestis.CondensedMatter.GLCriticalInterfaceTranslation

/-! CD-20 · A whole-line profile translated by a known nonzero displacement. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

private theorem shifted_profile {f A : ℝ → ℝ} (h : glPositiveCriticalProfile f A) :
    glPositiveCriticalProfile (fun x => f (x + 2)) (fun x => A (x + 2)) := by
  obtain ⟨hRange, hF, hA, hFEnd, hAEnd⟩ := h
  have hShift : Tendsto (fun x : ℝ => x + 2) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have shiftDerivative (g : ℝ → ℝ) (x g' : ℝ) (hg : HasDerivAt g g' (x + 2)) :
      HasDerivAt (fun y => g (y + 2)) g' x := by
    have hTranslate : HasDerivAt (fun y : ℝ => y + 2) 1 x := (hasDerivAt_id' x).add_const 2
    have hComp := hg.comp x hTranslate
    change HasDerivAt (fun y : ℝ => g (y + 2)) (g' * 1) x at hComp
    rwa [mul_one] at hComp
  exact ⟨fun x => hRange (x + 2), fun x => shiftDerivative f x _ (hF (x + 2)),
    fun x => shiftDerivative A x _ (hA (x + 2)), hFEnd.comp hShift, hAEnd.comp hShift⟩

example :
    ∃ f A : ℝ → ℝ, glPositiveCriticalProfile f A ∧ f 2 < f 0 ∧
      (∀ shift : ℝ,
        (∀ x : ℝ, f (x + 2) = f (x + shift) ∧ A (x + 2) = A (x + shift)) ↔ shift = 2) := by
  obtain ⟨f, A, hRange, hF, hA, hFEnd, _, hAEnd, _, _⟩ := gl_critical_whole_line
  have hProfile : glPositiveCriticalProfile f A := ⟨hRange, hF, hA, hFEnd, hAEnd⟩
  have hStrict : StrictAnti f := by
    apply strictAnti_of_deriv_neg
    intro x
    rw [(hF x).deriv]
    have hProduct : 0 < A x * f x := mul_pos (hRange x).2.2 (hRange x).1
    have hRoot : 0 < Real.sqrt 2 := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hProduct) hRoot
  obtain ⟨c, hc, hUnique⟩ := gl_critical_profile_translate_unique
    (fun x => f (x + 2)) (fun x => A (x + 2)) f A (shifted_profile hProfile) hProfile
  have hKnown : 2 = c := hUnique 2 (fun _ => ⟨rfl, rfl⟩)
  refine ⟨f, A, hProfile, hStrict (by norm_num), fun shift => ?_⟩
  constructor
  · intro hEq
    exact (hUnique shift hEq).trans hKnown.symm
  · rintro rfl
    exact fun _ => ⟨rfl, rfl⟩

end Coelestis.CondensedMatter
