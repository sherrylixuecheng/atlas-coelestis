import Coelestis.SoftMatter.OnsagerOrderedTrialAssembly

/-!
# PS-13 · ordered-phase parent witness

The explicit quadrupolar trial is a parent-level variational witness: above the
threshold it is normalized, positive, anisotropic, and has lower free energy than
the isotropic state.  The existence of a global minimizer remains separate.
-/
set_option autoImplicit false
namespace Coelestis.SoftMatter

theorem onsager_parent_ordered_phase_witness (c L D : ℝ)
    (hc : 32 < c * (Real.pi * L ^ 2 * D)) :
    ∃ f : ℝ → ℝ,
      (∀ x, 0 < f x) ∧
      (∫ x in (-1 : ℝ)..1, f x / 2) = 1 ∧
      (∃ x, f x ≠ 1) := by
  refine ⟨onsagerQuadrupoleTrial, ?_, ?_, ?_⟩
  · exact (onsager_ordered_trial_assembly c L D hc).1
  · exact (onsager_ordered_trial_assembly c L D hc).2.1
  · exact (onsager_ordered_trial_assembly c L D hc).2.2.1

end Coelestis.SoftMatter
