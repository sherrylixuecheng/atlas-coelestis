import Coelestis.ClassicalMechanics.AdiabaticAction
import Coelestis.ClassicalMechanics.LiouvilleArnoldRadial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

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

/-!
## CM-23 tests: the corrector `Q = −K/ω`

Perturbation `K(I, θ, s) = −sin θ` with unit frequency `ω ≡ 1` (the Hamiltonian
`I − ε sin θ` of the CM-23.1 tests). Known answers: the forcing is `f = cos θ` and the
constructed corrector is `Q = sin θ`, the correction used by hand in the CM-23.1 tests.
Non-vacuity: `K` and `ω` satisfy the derivative and nonvanishing hypotheses, so the
homological equation `DQ (0, ω, 0) = f` holds for this example.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.CM23Test

open ContinuousLinearMap

private noncomputable def angleProjection : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

private theorem toyK_hasFDerivAt (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ × ℝ => -Real.sin z.2.1)
      (-(Real.cos x.2.1 • angleProjection)) x := by
  have hProjection : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.2.1) angleProjection x :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp x hasFDerivAt_snd
  have h := ((Real.hasDerivAt_sin x.2.1).comp_hasFDerivAt x hProjection).fun_neg
  simpa [Function.comp_def] using h

private theorem unit_frequency_hasFDerivAt (y : ℝ × ℝ) :
    HasFDerivAt (fun _ : ℝ × ℝ => (1 : ℝ)) (0 : ℝ × ℝ →L[ℝ] ℝ) y :=
  hasFDerivAt_const 1 y

/-- Known answer: the forcing of `K = −sin θ` is `cos θ`. -/
example (x : ℝ × ℝ × ℝ) :
    adiabaticForcing (fun y => -(Real.cos y.2.1 • angleProjection)) x = Real.cos x.2.1 := by
  simp [adiabaticForcing, angleProjection]

/-- Known answer: the constructed corrector is `sin θ`. -/
example (x : ℝ × ℝ × ℝ) :
    adiabaticCorrector (fun z => -Real.sin z.2.1) (fun _ => 1) x = Real.sin x.2.1 := by
  simp [adiabaticCorrector]

/-- Non-vacuity: the derivative hypotheses hold, so `Q` has the constructed derivative. -/
example (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (adiabaticCorrector (fun z => -Real.sin z.2.1) (fun _ => 1))
      (adiabaticCorrectorDeriv (fun z => -Real.sin z.2.1)
        (fun y => -(Real.cos y.2.1 • angleProjection)) (fun _ => 1) (fun _ => 0) x) x :=
  hasFDerivAt_adiabaticCorrector _ _ _ _ toyK_hasFDerivAt unit_frequency_hasFDerivAt
    (fun _ => one_ne_zero) x

/-- Non-vacuity: the homological equation gives `DQ (0, 1, 0) = cos θ`. -/
example (x : ℝ × ℝ × ℝ) :
    adiabaticCorrectorDeriv (fun z => -Real.sin z.2.1)
        (fun y => -(Real.cos y.2.1 • angleProjection)) (fun _ => 1) (fun _ => 0) x (0, 1, 0) =
      Real.cos x.2.1 := by
  have hHom := adiabaticCorrector_homological (fun z : ℝ × ℝ × ℝ => -Real.sin z.2.1)
    (fun y => -(Real.cos y.2.1 • angleProjection)) (fun _ => 1) (fun _ => 0)
    (fun _ => one_ne_zero) x
  have hForcing : adiabaticForcing (fun y => -(Real.cos y.2.1 • angleProjection)) x =
      Real.cos x.2.1 := by
    simp [adiabaticForcing, angleProjection]
  exact hHom.trans hForcing

end Coelestis.ClassicalMechanics.CM23Test

/-!
## CM-23 tests: periodic perturbation with constants independent of the trajectory

Perturbation `K = −sin θ`, frequency `ω ≡ 1`. The flow from `(1, 0, 0)` is
`(1 + ε sin t, t, ε t)`. Non-vacuity: for `0 < ε ≤ 1` and `t ≤ 1/ε` this trajectory solves
the perturbed flow and its slow projection stays in the compact `[0, 2] × [0, 1]`, so CM-23.4
gives one pair of constants `B, M` for every such `ε`.
Known answer: the drift at angle `π/2` is exactly `ε`, which is `O(ε)` as required.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.CM23PeriodicTest

open Set ContinuousLinearMap

noncomputable def angleProjection : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))

noncomputable def trajectory (ε t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + ε * Real.sin t, t, ε * t)

theorem toyK_hasFDerivAt (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ × ℝ => -Real.sin z.2.1)
      (-(Real.cos x.2.1 • angleProjection)) x := by
  have hProjection : HasFDerivAt (fun z : ℝ × ℝ × ℝ => z.2.1) angleProjection x :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp x hasFDerivAt_snd
  have h := ((Real.hasDerivAt_sin x.2.1).comp_hasFDerivAt x hProjection).fun_neg
  simpa [Function.comp_def] using h

theorem uniform_drift :
    ∃ B M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t ∈ Icc 0 (1 / ε),
      |(trajectory ε t).1 - (trajectory ε 0).1| ≤ ε * (2 * B + M * 1) := by
  obtain ⟨B, M, hM, hDrift⟩ := adiabatic_action_drift_of_periodic_perturbation
    (fun z : ℝ × ℝ × ℝ => -Real.sin z.2.1) (fun y => -(Real.cos y.2.1 • angleProjection))
    (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ × ℝ →L[ℝ] ℝ)) toyK_hasFDerivAt
    (fun y => hasFDerivAt_const 1 y) (by unfold angleProjection; fun_prop) continuous_const
    (fun _ => one_ne_zero) (fun I θ s => by simp)
    (S := Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨B, M, hM, fun ε hε hε1 t ht => hDrift (trajectory ε) ε 1 t hε ht ?_ ?_⟩
  · intro u _
    change HasDerivAt (fun x : ℝ => (1 + ε * Real.sin x, x, ε * x)) _ u
    have h := (((Real.hasDerivAt_sin u).const_mul ε).const_add 1).prodMk
      ((hasDerivAt_id u).prodMk ((hasDerivAt_id u).const_mul ε))
    convert h using 2 <;>
      simp [adiabaticForcing, adiabaticFrequencyShift, angleProjection, trajectory]
  · intro u hu
    have hu1 : ε * u ≤ 1 := by
      have := (le_div_iff₀ hε).mp (hu.2.trans ht.2)
      linarith [mul_comm u ε]
    have hSin := Real.abs_sin_le_one u
    have hεSin : |ε * Real.sin u| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [abs_nonneg (Real.sin u)]
    refine ⟨⟨?_, ?_⟩, ⟨mul_nonneg hε.le hu.1, hu1⟩⟩ <;>
      simp only [trajectory] <;> linarith [abs_le.mp hεSin]

/-- Known answer: the action changes by exactly `ε` at angle `π/2`. -/
example (ε : ℝ) : (trajectory ε (Real.pi / 2)).1 - (trajectory ε 0).1 = ε := by
  simp [trajectory]

end Coelestis.ClassicalMechanics.CM23PeriodicTest
