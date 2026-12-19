import Coelestis.Plasma.GradShafranovFluxChart

/-! # Horizontal flux levels at positive cylindrical radius. -/
set_option autoImplicit false
namespace Coelestis.Plasma

open Filter
open scoped Topology

example : ∃ g : ℝ → ℝ, g 2 = 3 ∧ ContDiffAt ℝ 1 g 2 ∧
    (∀ᶠ x in 𝓝 2, 0 < x ∧ g x = 3) ∧
    (∀ᶠ v : ℝ × ℝ in 𝓝 (2, 3), v.2 = 3 ↔ g v.1 = v.2) := by
  simpa only using
    gradShafranov_local_flux_chart Prod.snd Prod.fst (2, 3) (by fun_prop) (by norm_num)
      (by fun_prop) (by simp [fderiv_snd])

example : (fun u : ℝ × ℝ => u.2) ((4 : ℝ), 3) = 3 := rfl

end Coelestis.Plasma
