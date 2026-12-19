import Coelestis.Plasma.WoltjerHelicityFlow

set_option autoImplicit false
namespace Coelestis.Plasma

example (t : ℝ) : (∑ _ : Fin 1, (1 : ℝ) * 2 ^ 2) / 1 ≤ ∑ _ : Fin 1, (2 : ℝ) ^ 2 := by
  refine woltjer_induction_energy (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ _ => 2)
    (fun _ _ _ => 0) (by simp) (by simp) ?_ one_pos (by simp) t
  intro u i
  simpa using (hasDerivAt_const u (2 : ℝ))

end Coelestis.Plasma
