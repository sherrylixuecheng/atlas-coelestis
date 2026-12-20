import Coelestis.Plasma.LorentzianLandauBridge
namespace Coelestis.Plasma

example (E : ℝ → ℝ) (a ω C : ℝ) (hE : Continuous E) (ha : 0 < a)
    (hEq : ∀ t : ℝ, Real.exp (a * t) * E t =
      C - ω ^ 2 * (∫ s in 0..t, ∫ r in 0..s, Real.exp (a * r) * E r))
    {t : ℝ} (ht : 0 ≤ t) :
    |E t| ≤ Real.exp (-a * t) * |C| := by
  exact landau_damping_bound_of_lorentzian_volterra E a ω C hE ha hEq ht

end Coelestis.Plasma

namespace Coelestis.Plasma

/-- Concrete zero-amplitude mode checks the profile, sign, and threshold
    assumptions without invoking any general kinetic construction. -/
example :
    |(0 : ℝ)| ≤ Real.exp (-(1 : ℝ) * 2) * |(0 : ℝ)| := by
  have hE : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hEq : ∀ t : ℝ, Real.exp ((1 : ℝ) * t) * 0 =
      (0 : ℝ) - (2 : ℝ) ^ 2 *
        (∫ s in 0..t, ∫ r in 0..s, Real.exp ((1 : ℝ) * r) * 0) := by
    intro t
    simp
  exact landau_damping_bound_of_lorentzian_volterra
    (fun _ : ℝ => 0) 1 2 0 hE (by norm_num) hEq (by norm_num)

end Coelestis.Plasma

namespace Coelestis.Plasma

example (t : ℝ) :
    (fun _ : ℝ => (0 : ℝ)) t = Real.exp (-(1 : ℝ) * t) *
      ((0 : ℝ) * Real.cos (2 * t)) := by
  have hE : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hEq : ∀ s : ℝ, Real.exp ((1 : ℝ) * s) * 0 =
      (0 : ℝ) - (2 : ℝ) ^ 2 *
        (∫ u in 0..s, ∫ r in 0..u, Real.exp ((1 : ℝ) * r) * 0) := by
    intro s
    simp
  exact (lorentzian_response_eq_and_bound
    (fun _ : ℝ => 0) 1 2 0 hE hEq t).1

end Coelestis.Plasma
