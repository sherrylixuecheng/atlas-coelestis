import Coelestis.Plasma.VlasovModeDuhamel

set_option autoImplicit false
namespace Coelestis.Plasma

example (t : ℝ) : (t : ℂ) = ∫ _s in (0 : ℝ)..t, (1 : ℂ) := by
  simpa using vlasov_mode_duhamel 0 (fun s => (s : ℂ)) (fun _ => 1) t
    (by intro s _; simpa using (hasDerivAt_id s).ofReal_comp) continuous_const


/-- Damped mode `a = 2` with constant source `S = 1`: `f s = 1/2 + (5/2) e^{−2s}` solves
`f' = S − a f` with `f 0 = 3`. Known answer extracted from the Duhamel formula:
`∫₀ᵗ e^{−2(t−s)} ds = (1 − e^{−2t})/2`. -/
example (t : ℝ) : (∫ s in (0 : ℝ)..t, Complex.exp (-2 * ((t : ℂ) - s)) * 1) =
    (1 - Complex.exp (-2 * (t : ℂ))) / 2 := by
  have hODE : ∀ s ∈ Set.uIcc 0 t, HasDerivAt
      (fun s : ℝ => (1 / 2 : ℂ) + 5 / 2 * Complex.exp (-2 * (s : ℂ)))
      ((fun _ : ℝ => (1 : ℂ)) s - 2 * ((1 / 2 : ℂ) + 5 / 2 * Complex.exp (-2 * (s : ℂ)))) s := by
    intro s _
    have hlin : HasDerivAt (fun s : ℝ => (-2 : ℂ) * (s : ℂ)) (-2) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-2 : ℂ)
    have hf := (hlin.cexp.const_mul (5 / 2 : ℂ)).const_add (1 / 2 : ℂ)
    convert hf using 1
    ring
  have h := vlasov_mode_duhamel 2 (fun s : ℝ => (1 / 2 : ℂ) + 5 / 2 * Complex.exp (-2 * (s : ℂ)))
    (fun _ => 1) t hODE continuous_const
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  linear_combination -h

end Coelestis.Plasma
