import Coelestis.ContinuumMechanics.RayleighBenardModeDecay
import Coelestis.ContinuumMechanics.RayleighBenardProfileDecay

/-!
# Critical fundamental-mode evolution (FL-20 supplement)

At the free–free neutral curve the linear two-amplitude equations conserve
the weighted combination `W + Pr * a * T`. The difference `W - a * T`
decays with rate `(Pr + 1) * a`. These formulas give the stationary
component and the transient component of the fundamental vertical sine
projection at the minimizing horizontal wavenumber. The result assumes a
solution of the projected evolution equations and is restricted to its
fundamental mode.

Background: Rayleigh (1916), DOI 10.1080/14786441608635602.
-/

namespace Coelestis.ContinuumMechanics

set_option autoImplicit false

private theorem critical_constant_from_zero_derivative
    (f : ℝ → ℝ) (hf : Continuous f)
    (hDeriv : ∀ t > 0, HasDerivAt f 0 t) (t : ℝ) (ht : 0 ≤ t) :
    f t = f 0 := by
  apply le_antisymm
  · simpa using decay_of_deriv_le f (fun _ => 0) 0 hf hDeriv (by simp) t ht
  · have hNeg (s : ℝ) (hs : 0 < s) : HasDerivAt (fun x => -f x) 0 s := by
      change HasDerivAt (-f) 0 s
      simpa only [neg_zero] using (hDeriv s hs).neg
    have h := decay_of_deriv_le (fun x => -f x) (fun _ => 0) 0
      hf.neg hNeg (by simp) t ht
    simpa using h

/-- On the neutral curve the modal system has one conserved combination and
one exponentially decaying combination. -/
theorem rayleigh_benard_critical_mode_evolution
    (a Pr : ℝ) (W T : ℝ → ℝ) (hW : Continuous W) (hT : Continuous T)
    (hWD : ∀ t > 0, HasDerivAt W (-(Pr * a) * W t + Pr * a ^ 2 * T t) t)
    (hTD : ∀ t > 0, HasDerivAt T (-a * T t + W t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    W t + Pr * a * T t = W 0 + Pr * a * T 0 ∧
      W t - a * T t = (W 0 - a * T 0) * Real.exp (-((Pr + 1) * a) * t) := by
  have hConserved (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => W x + Pr * a * T x) 0 s := by
    convert (hWD s hs).add ((hTD s hs).const_mul (Pr * a)) using 1 <;> ring
  refine ⟨critical_constant_from_zero_derivative _ (hW.add (continuous_const.mul hT))
    hConserved t ht, ?_⟩
  let Y : ℝ → ℝ := fun x => W x - a * T x
  let μ := (Pr + 1) * a
  have hY : Continuous Y := hW.sub (continuous_const.mul hT)
  have hYD (s : ℝ) (hs : 0 < s) : HasDerivAt Y (-μ * Y s) s := by
    convert (hWD s hs).sub ((hTD s hs).const_mul a) using 1 <;> simp only [Y, μ] <;> ring
  have hWeighted (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => Y x * Real.exp (μ * x)) 0 s := by
    have hExp : HasDerivAt (fun x => Real.exp (μ * x)) (Real.exp (μ * s) * μ) s := by
      simpa using ((hasDerivAt_id s).const_mul μ).exp
    convert (hYD s hs).mul hExp using 1 <;> ring
  have hEq := critical_constant_from_zero_derivative (fun x => Y x * Real.exp (μ * x))
    (hY.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    hWeighted t ht
  change Y t = Y 0 * Real.exp (-μ * t)
  have hAtT : Y t * Real.exp (μ * t) = Y 0 := by
    simpa only [mul_zero, Real.exp_zero, mul_one] using hEq
  calc
    Y t = (Y t * Real.exp (μ * t)) * Real.exp (-μ * t) := by
      rw [mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring,
        Real.exp_zero, mul_one]
    _ = _ := by rw [hAtT]

/-- The fundamental projected mode at the free–free critical wavenumber
obeys the exact conserved and transient formulas. -/
theorem rayleigh_benard_critical_fundamental_evolution (Pr : ℝ) (w θ : ℝ → ℝ → ℝ)
    (hEvol : RayleighBenardProjectedEvolution (Real.pi / Real.sqrt 2) Pr
      (27 * Real.pi ^ 4 / 4) w θ)
    (t : ℝ) (ht : 0 ≤ t) :
    let a := (Real.pi / Real.sqrt 2) ^ 2 + Real.pi ^ 2
    let W := fun s => rayleighSineCoefficient 1 (w s)
    let T := fun s => rayleighSineCoefficient 1 (θ s)
    W t + Pr * a * T t = W 0 + Pr * a * T 0 ∧
      W t - a * T t = (W 0 - a * T 0) * Real.exp (-((Pr + 1) * a) * t) := by
  let k := Real.pi / Real.sqrt 2
  let a := k ^ 2 + Real.pi ^ 2
  let Ra := 27 * Real.pi ^ 4 / 4
  let W := fun s => rayleighSineCoefficient 1 (w s)
  let T := fun s => rayleighSineCoefficient 1 (θ s)
  have ha : 0 < a := by dsimp [a]; positivity
  have hCrit := rayleigh_benard_free_free_neutral_minimum
  obtain ⟨hk, hMin⟩ : 0 < k ∧ a ^ 3 / k ^ 2 = Ra := by simpa [a, k, Ra] using hCrit
  have hBalance : Pr * Ra * k ^ 2 / a = Pr * a ^ 2 := by
    apply (div_eq_iff ha.ne').2
    have hMin' := (div_eq_iff (pow_ne_zero 2 hk.ne')).1 hMin
    calc
      Pr * Ra * k ^ 2 = Pr * (Ra * k ^ 2) := by ring
      _ = Pr * a ^ 3 := by rw [← hMin']
      _ = Pr * a ^ 2 * a := by ring
  have hMode :
      Continuous W ∧ Continuous T ∧ ∀ s > 0,
        HasDerivAt W (-(Pr * a) * W s + (Pr * Ra * k ^ 2 / a) * T s) s ∧
        HasDerivAt T (-a * T s + W s) s := by
    simpa [a, k, Ra, W, T] using hEvol 0
  exact rayleigh_benard_critical_mode_evolution a Pr W T hMode.1 hMode.2.1
    (fun s hs => by simpa only [hBalance] using (hMode.2.2 s hs).1)
    (fun s hs => (hMode.2.2 s hs).2) t ht

end Coelestis.ContinuumMechanics
