import Coelestis.Plasma.LorentzianForcedResponse

/-! Tests for PL-45 (causal resolvent of the Lorentzian memory law; module docstring says PL-08).

Gap: no solution pair with nonzero plasma frequency and nonzero forcing is constructed.
With `ω = 0` the theorem is applied to the concrete nonzero forcing `g(t) = t`; with
`ω = 2`, `a = 1` it is applied to zero data. -/

open Coelestis.Plasma

/-- Known answer: the sine kernel vanishes at zero frequency. -/
example (a t : ℝ) : lorentzianSineKernel a 0 t = 0 := by
  simp [lorentzianSineKernel]

/-- Known answer: the undamped unit-frequency kernel is one at a quarter period. -/
example : lorentzianSineKernel 0 1 (Real.pi / 2) = 1 := by
  simp [lorentzianSineKernel]

/-- Zero frequency, concrete forcing `g(t) = t`, evaluated at `t = 3`: the response is the
forcing. -/
example :
    ((3 : ℝ) : ℂ) = ((3 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..3, lorentzianSineKernel 1 0 (3 - s) * ((s : ℝ) : ℂ) :=
  lorentzian_forced_response (fun t => (t : ℂ)) (fun t => (t : ℂ)) 1 0
    Complex.continuous_ofReal Complex.continuous_ofReal (by intros; simp) 3 (by norm_num)

/-- Nonzero frequency `ω = 2`, damping `a = 1`, zero data, at `t = 1`. -/
example :=
  lorentzian_forced_response (fun _ => (0 : ℂ)) (fun _ => 0) 1 2
    continuous_const continuous_const (fun _ _ => by simp) 1 zero_le_one

example (g : ℝ → ℂ) (hg : Continuous g) (a t : ℝ) (ht : 0 ≤ t) :
    g t = g t - (0 : ℂ) * ∫ s in (0 : ℝ)..t, lorentzianSineKernel a 0 (t-s) * g s := by
  simpa only [Complex.ofReal_zero] using
    lorentzian_forced_response g g a 0 hg hg (by intros; simp) t ht

/-! PL-45: a genuine solution pair with non-zero frequency `ω = 2` and damping `a = 1`.
The response `ρ ≡ 1` determines its forcing `g` through the memory law, so the law holds by
construction and the resolvent formula recovers `ρ` from `g`. Since `g 0 = 1`, the forcing is
non-zero. -/

/-- Forcing that produces the constant response `1`. -/
private noncomputable def unitForcing (u : ℝ) : ℂ :=
  1 - ∫ s in (0 : ℝ)..u, (-((2 : ℝ) : ℂ) ^ 2) * ((u - s : ℝ) : ℂ) *
    (Real.exp (-1 * (u - s)) : ℂ) * 1

private lemma unitForcing_continuous : Continuous unitForcing := by
  refine continuous_const.sub ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun u s : ℝ => (-((2 : ℝ) : ℂ) ^ 2) * ((u - s : ℝ) : ℂ) *
      (Real.exp (-1 * (u - s)) : ℂ) * 1) ?_ continuous_id
  simp only [Function.uncurry_def]
  fun_prop

example : unitForcing 0 = 1 := by simp [unitForcing]

example (t : ℝ) (ht : 0 ≤ t) :
    (1 : ℂ) = unitForcing t -
      ((2 : ℝ) : ℂ) * ∫ s in (0 : ℝ)..t, lorentzianSineKernel 1 2 (t - s) * unitForcing s :=
  lorentzian_forced_response (fun _ => 1) unitForcing 1 2 continuous_const
    unitForcing_continuous (fun u _ => by simp [unitForcing]) t ht
