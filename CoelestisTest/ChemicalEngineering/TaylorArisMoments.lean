import Coelestis.ChemicalEngineering.TaylorArisMoments

/-!
# Tests for the Taylor–Aris moment balance and relaxation (CE-12)

An exact polynomial solution of Aris's first and second radial moment equations with
`a = 2`, `D = 1`, `U = 1` (so `κ = 1`): `c₁ = t + B(s)` with the steady corrector `B`, and
`c₂ = t² + (13/6) t + 2 t B(s) + ψ(s)` with an explicit quartic `ψ`. It satisfies every
hypothesis of `TaylorArisRadialMoment`, and its variance grows at rate `13/6 = 2 (1 + 1/12)`.
-/

set_option autoImplicit false

open Filter Set Function
open scoped Topology

namespace Coelestis.ChemicalEngineering

private lemma hasDerivAt_quartic (c0 c1 c2 c3 c4 x : ℝ) :
    HasDerivAt (fun y => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3) x := by
  have h := (((((hasDerivAt_id' x).const_mul c1).const_add c0).fun_add
    ((hasDerivAt_pow 2 x).const_mul c2)).fun_add ((hasDerivAt_pow 3 x).const_mul c3)).fun_add
    ((hasDerivAt_pow 4 x).const_mul c4)
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private noncomputable def tc₁ (t s : ℝ) : ℝ := t + taylorArisCorrector 2 1 1 s
private def tc₁t (_ _ : ℝ) : ℝ := 1
private def tc₁s (_ s : ℝ) : ℝ := -(1 - s)
private noncomputable def tc₂ (t s : ℝ) : ℝ :=
  t ^ 2 + 13 / 6 * t - 2 * t * (s - s ^ 2 / 2 - 1 / 3) +
    (s ^ 4 / 8 - 5 / 9 * s ^ 3 + 5 / 6 * s ^ 2 - s / 2)
private noncomputable def tc₂t (t s : ℝ) : ℝ := 2 * t + 13 / 6 - 2 * (s - s ^ 2 / 2 - 1 / 3)
private noncomputable def tc₂s (t s : ℝ) : ℝ :=
  -2 * t * (1 - s) + (s ^ 3 / 2 - 5 / 3 * s ^ 2 + 5 / 3 * s - 1 / 2)

/-- The first moment `t + B(s)` satisfies the first moment equation. -/
private lemma witness₁ : TaylorArisRadialMoment (4 * 1 / 2 ^ 2)
    (fun _ s => 1 + taylorArisShear 1 s) tc₁ tc₁t tc₁s where
  cont := by
    show ContinuousOn (fun p : ℝ × ℝ => p.1 + taylorArisCorrector 2 1 1 p.2) _
    apply Continuous.continuousOn
    unfold taylorArisCorrector
    fun_prop
  cont_t := by
    show ContinuousOn (fun _ : ℝ × ℝ => (1 : ℝ)) _
    exact continuousOn_const
  hasDerivAt_t := fun t _ s _ => by
    show HasDerivAt (fun τ => τ + taylorArisCorrector 2 1 1 s) 1 t
    exact (hasDerivAt_id' t).add_const _
  cont_s := fun t _ => by
    show ContinuousOn (fun s : ℝ => -(1 - s)) _
    fun_prop
  hasDerivAt_s := fun t _ s _ => by
    show HasDerivAt (fun σ => t + taylorArisCorrector 2 1 1 σ) (-(1 - s)) s
    have e : (fun σ => t + taylorArisCorrector 2 1 1 σ) = fun σ =>
        (t + 1 / 3) + (-1) * σ + (1 / 2) * σ ^ 2 + 0 * σ ^ 3 + 0 * σ ^ 4 := by
      funext σ; unfold taylorArisCorrector; ring
    rw [e]
    convert hasDerivAt_quartic (t + 1 / 3) (-1) (1 / 2) 0 0 s using 1
    ring
  flux_differentiable := fun t _ s _ => by
    show DifferentiableAt ℝ (fun σ : ℝ => σ * -(1 - σ)) s
    fun_prop
  transport := fun t _ s _ => by
    show (1 : ℝ) = 4 * 1 / 2 ^ 2 * deriv (fun σ : ℝ => σ * -(1 - σ)) s + (1 + taylorArisShear 1 s)
    have e : (fun σ : ℝ => σ * -(1 - σ)) = fun σ =>
        0 + (-1) * σ + 1 * σ ^ 2 + 0 * σ ^ 3 + 0 * σ ^ 4 := by
      funext σ; ring
    rw [e, (hasDerivAt_quartic 0 (-1) 1 0 0 s).deriv]
    unfold taylorArisShear
    ring
  wall := fun t _ => by
    show -(1 - (1 : ℝ)) = 0
    ring

/-- The second moment `t² + (13/6) t + 2 t B(s) + ψ(s)` satisfies the second moment
equation driven by `witness₁`. -/
private lemma witness₂ : TaylorArisRadialMoment (4 * 1 / 2 ^ 2)
    (fun t s => 2 * (1 + taylorArisShear 1 s) * tc₁ t s + 2 * 1) tc₂ tc₂t tc₂s where
  cont := by
    show ContinuousOn (fun p : ℝ × ℝ => p.1 ^ 2 + 13 / 6 * p.1 -
      2 * p.1 * (p.2 - p.2 ^ 2 / 2 - 1 / 3) +
        (p.2 ^ 4 / 8 - 5 / 9 * p.2 ^ 3 + 5 / 6 * p.2 ^ 2 - p.2 / 2)) _
    apply Continuous.continuousOn
    fun_prop
  cont_t := by
    show ContinuousOn (fun p : ℝ × ℝ => 2 * p.1 + 13 / 6 - 2 * (p.2 - p.2 ^ 2 / 2 - 1 / 3)) _
    apply Continuous.continuousOn
    fun_prop
  hasDerivAt_t := fun t _ s _ => by
    show HasDerivAt (fun τ => tc₂ τ s) (tc₂t t s) t
    have e : (fun τ => tc₂ τ s) = fun τ =>
        (s ^ 4 / 8 - 5 / 9 * s ^ 3 + 5 / 6 * s ^ 2 - s / 2) +
          (13 / 6 - 2 * (s - s ^ 2 / 2 - 1 / 3)) * τ + 1 * τ ^ 2 + 0 * τ ^ 3 + 0 * τ ^ 4 := by
      funext τ; unfold tc₂; ring
    rw [e]
    convert hasDerivAt_quartic (s ^ 4 / 8 - 5 / 9 * s ^ 3 + 5 / 6 * s ^ 2 - s / 2)
      (13 / 6 - 2 * (s - s ^ 2 / 2 - 1 / 3)) 1 0 0 t using 1
    unfold tc₂t
    ring
  cont_s := fun t _ => by
    show ContinuousOn
      (fun σ : ℝ => -2 * t * (1 - σ) + (σ ^ 3 / 2 - 5 / 3 * σ ^ 2 + 5 / 3 * σ - 1 / 2)) _
    fun_prop
  hasDerivAt_s := fun t _ s _ => by
    show HasDerivAt (tc₂ t) (tc₂s t s) s
    have e : tc₂ t = fun σ => (t ^ 2 + 13 / 6 * t + 2 * t / 3) + (-2 * t - 1 / 2) * σ +
        (t + 5 / 6) * σ ^ 2 + (-5 / 9) * σ ^ 3 + (1 / 8) * σ ^ 4 := by
      funext σ; unfold tc₂; ring
    rw [e]
    convert hasDerivAt_quartic (t ^ 2 + 13 / 6 * t + 2 * t / 3) (-2 * t - 1 / 2) (t + 5 / 6)
      (-5 / 9) (1 / 8) s using 1
    unfold tc₂s
    ring
  flux_differentiable := fun t _ s _ => by
    show DifferentiableAt ℝ
      (fun σ : ℝ => σ * (-2 * t * (1 - σ) + (σ ^ 3 / 2 - 5 / 3 * σ ^ 2 + 5 / 3 * σ - 1 / 2))) s
    fun_prop
  transport := fun t _ s _ => by
    show tc₂t t s = 4 * 1 / 2 ^ 2 * deriv (fun σ => σ * tc₂s t σ) s +
      (2 * (1 + taylorArisShear 1 s) * tc₁ t s + 2 * 1)
    have e : (fun σ => σ * tc₂s t σ) = fun σ =>
        0 + (-2 * t - 1 / 2) * σ + (2 * t + 5 / 3) * σ ^ 2 + (-5 / 3) * σ ^ 3 +
          (1 / 2) * σ ^ 4 := by
      funext σ; unfold tc₂s; ring
    rw [e, (hasDerivAt_quartic 0 (-2 * t - 1 / 2) (2 * t + 5 / 3) (-5 / 3) (1 / 2) s).deriv]
    unfold tc₂t tc₁ taylorArisShear taylorArisCorrector
    ring
  wall := fun t _ => by
    show -2 * t * (1 - 1) + ((1 : ℝ) ^ 3 / 2 - 5 / 3 * 1 ^ 2 + 5 / 3 * 1 - 1 / 2) = 0
    ring

/-- Known answer: for the exact solution the variance growth rate tends to
`2 (D + a² U² / (48 D)) = 13/6`. -/
example : Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, tc₂ t s) - (∫ s in (0 : ℝ)..1, tc₁ t s) ^ 2)
    atTop (𝓝 (13 / 6)) := by
  have h := taylor_aris_variance_rate_of_moment_equations (a := 2) (D := 1) (U := 1)
    two_pos one_pos witness₁ witness₂
  convert h using 2
  norm_num

/-- The shear moment of the exact first moment already equals the steady corrector value
`∫ (u - U) B ds = a² U² / (48 D) = 1/12`; the relaxation theorem applies to it. -/
example : Tendsto (fun t => ∫ s in (0 : ℝ)..1, taylorArisShear 1 s * tc₁ t s) atTop
    (𝓝 (1 / 12)) := by
  have h := taylor_aris_shear_moment_relaxation (a := 2) (D := 1) (U := 1) two_pos one_pos witness₁
  have hval := taylor_aris_dispersion (a := 2) (D := 1) two_pos one_pos 1
  unfold taylorArisDispersion at hval
  rw [show (∫ s in (0 : ℝ)..1, taylorArisShear 1 s * taylorArisCorrector 2 1 1 s) = 1 / 12 by
    linarith] at h
  exact h

end Coelestis.ChemicalEngineering
