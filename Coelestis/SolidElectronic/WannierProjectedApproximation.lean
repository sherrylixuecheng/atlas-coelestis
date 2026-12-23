import Mathlib

/-!
# BS-15 · Projecting a uniform approximation to a Bloch section

An approximation within one of a unit section stays nonzero after
applying the band projector, provided that projector is contractive
and fixes the section. Normalization gives a continuous global
unit section in the range. This supplies the nonvanishing step in
analytic approximation of a trivial line bundle. Constructing an
analytic approximant, extending analytically, and the Chern
classification remain separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

theorem wannier_projected_approximation {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : X → E →L[ℝ] E) (u a : X → E)
    (hu : ∀ x, ‖u x‖ = 1) (hfix : ∀ x, P x (u x) = u x)
    (hcontract : ∀ x v, ‖P x v‖ ≤ ‖v‖)
    (hproj : ∀ x, P x (P x (a x)) = P x (a x))
    (hclose : ∀ x, ‖a x - u x‖ < 1)
    (hcont : Continuous (fun x => P x (a x))) :
    ∃ v : X → E, Continuous v ∧ (∀ x, ‖v x‖ = 1) ∧ ∀ x, P x (v x) = v x := by
  have hne (x : X) : P x (a x) ≠ 0 := by
    intro hz
    have h := hcontract x (a x - u x)
    rw [map_sub, hfix, hz, zero_sub, norm_neg, hu] at h
    exact (not_le_of_gt (hclose x)) h
  let v (x : X) := ‖P x (a x)‖⁻¹ • P x (a x)
  refine ⟨v, (hcont.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hcont, ?_, ?_⟩
  · intro x
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne x))]
  · intro x
    dsimp only [v]
    rw [map_smul, hproj]

end Coelestis.SolidElectronic
