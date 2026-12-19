import Coelestis.Plasma.VlasovModeDuhamel

set_option autoImplicit false
namespace Coelestis.Plasma

example (t : ℝ) : (t : ℂ) = ∫ _s in (0 : ℝ)..t, (1 : ℂ) := by
  simpa using vlasov_mode_duhamel 0 (fun s => (s : ℂ)) (fun _ => 1) t
    (by intro s _; simpa using (hasDerivAt_id s).ofReal_comp) continuous_const


example (t : ℝ) : (1 : ℂ) = Complex.exp (-(0 : ℂ) * (t : ℂ)) * 1 +
    ∫ _s in (0 : ℝ)..t, (0 : ℂ) := by simp

end Coelestis.Plasma
