import Coelestis.ClassicalMechanics.AdiabaticAction
import Coelestis.ClassicalMechanics.LiouvilleArnoldRadial

/-!
# CM-23 tests

For the one-mode Hamiltonian `H(I,θ,s) = I - ε sin θ`, the lifted solution from
`(1,0,0)` is `(1 + ε sin t,t,ε t)`. The correction `sin θ` has zero derivative
along the slow velocity, and the action changes by exactly `ε` at angle `π/2`.
The normalized action also equals `E/ω` in a frozen unit-mass harmonic oscillator.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.AdiabaticActionTest

open Set ContinuousLinearMap

/-- Frozen oscillator energy divided by frequency equals the radial action after the
canonical rescaling `q ↦ √ω q` and `p ↦ p / √ω`. -/
example (q p : ℝ) {ω : ℝ} (hω : 0 < ω) :
    radialAction (√ω * q, p / √ω) = (p ^ 2 + ω ^ 2 * q ^ 2) / (2 * ω) := by
  simp only [radialAction, mul_pow, div_pow, Real.sq_sqrt hω.le]
  field_simp
  ring

private noncomputable def angleProjection : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

private noncomputable def trajectory (ε t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + ε * Real.sin t, t, ε * t)

private lemma correction_hasFDerivAt (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ × ℝ => Real.sin z.2.1)
      (Real.cos x.2.1 • angleProjection) x := by
  have hProjection : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.2.1) angleProjection x :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp x hasFDerivAt_snd
  simpa [Function.comp_def] using (Real.hasDerivAt_sin x.2.1).comp_hasFDerivAt x hProjection

private lemma trajectory_drift {ε T t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 (T / ε)) :
    |(trajectory ε t).1 - (trajectory ε 0).1| ≤ 2 * ε := by
  have := adiabatic_action_drift (trajectory ε) (fun x => Real.cos x.2.1) (fun _ => 0)
    (fun _ => 1) (fun x => Real.sin x.2.1) (fun x => Real.cos x.2.1 • angleProjection)
    (B := 1) (M := 0) hε le_rfl ht
    (fun u _ => by
      change HasDerivAt (fun x : ℝ => (1 + ε * Real.sin x, x, ε * x)) _ u
      simpa [trajectory, id] using
        (((Real.hasDerivAt_sin u).const_mul ε).const_add 1).prodMk
          ((hasDerivAt_id u).prodMk ((hasDerivAt_id u).const_mul ε)))
    (fun u _ => correction_hasFDerivAt (trajectory ε u))
    (fun _ _ => by simp [angleProjection])
    (fun u _ => Real.abs_sin_le_one (trajectory ε u).2.1)
    (fun _ _ => by simp [angleProjection])
  simpa [mul_comm] using this

-- `adiabatic_action_drift` at `ε = 1/2`, `T = 1`, time `t = 1 ≤ T/ε = 2`.
example : |(trajectory (1 / 2) 1).1 - (trajectory (1 / 2) 0).1| ≤ 1 := by
  calc _ ≤ 2 * (1 / 2 : ℝ) :=
        trajectory_drift (T := 1) (by norm_num) ⟨by norm_num, by norm_num⟩
    _ = 1 := by norm_num

-- Known answer: the action changes by exactly `ε` at angle `π/2`.
example (ε : ℝ) : (trajectory ε (Real.pi / 2)).1 - (trajectory ε 0).1 = ε := by
  simp [trajectory]

example : (trajectory (1 / 2) 1).1 - (trajectory (1 / 2) 0).1 = Real.sin 1 / 2 := by
  simp only [trajectory, Real.sin_zero]
  ring

end Coelestis.ClassicalMechanics.AdiabaticActionTest
