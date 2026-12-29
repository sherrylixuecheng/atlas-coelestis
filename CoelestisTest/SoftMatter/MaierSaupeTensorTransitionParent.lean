import CoelestisStatements.SoftMatter.MaierSaupeTensorTransitionParent

/-! At inverse coupling one, the scalar minimum obtained from an actual
tensor equilibrium differs from its tensor energy by exactly `1/8`. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)

example : ∃ (f : E → ℝ) (n : MaierSaupeSphere),
    IsMaierSaupeTensorMinimizer (3 / 4) f ∧
    IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw (fun x : E => ⟪(n : E), x⟫_ℝ) 1 f ∧
    maierSaupeTensorEnergy (3 / 4) f =
      maierSaupeOrientationEnergy maierSaupeTensorLaw (fun x : E => ⟪(n : E), x⟫_ℝ) 1 f - 1 / 8 := by
  obtain ⟨f, hf⟩ := maierSaupe_tensor_exists_minimizer (3 / 4) (by norm_num)
  obtain ⟨n, hAxis, hEnergy, _⟩ :=
    maierSaupe_tensor_minimizer_fixed_axis (3 / 4) (by norm_num) f hf
  exact ⟨f, n, hf, by norm_num at hAxis ⊢; exact hAxis, by norm_num at hEnergy ⊢; exact hEnergy⟩

end Coelestis.SoftMatter
