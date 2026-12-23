import Coelestis.Microstructure.AllenCahnRadialTrapping

set_option autoImplicit false

open Set Coelestis.Microstructure

/-! Tests for MK-31 (radial Allen–Cahn interface confinement). -/

/-- Known answer: the travelling wave vanishes on its centre line `x = r(t)`. -/
example (ε t : ℝ) : acRadialWave ε (fun _ => 3) (t,3) = 0 := by
  simp [acRadialWave, allenCahnWave]

/-- Residual of a resting planar front (`v = 0`, `m = 0`) at `ε = 1`, `r = 3`: zero. -/
example (t x : ℝ) :
    deriv (fun s => acRadialWave 1 (fun _ => 3) (s,x)) t -
      (deriv (deriv (fun y => acRadialWave 1 (fun _ => 3) (t,y))) x +
        0 / x * deriv (fun y => acRadialWave 1 (fun _ => 3) (t,y)) x +
        1 / 1 ^ 2 * (acRadialWave 1 (fun _ => 3) (t,x) -
        acRadialWave 1 (fun _ => 3) (t,x) ^ 3)) = 0 := by
  rw [ac_radial_residual one_pos _ t x 0 0 (hasDerivAt_const t (3 : ℝ))]
  ring

/-- Witness for the trapping theorem: `ε = 1`, `m = 0`, `T = 1`, `δ = 1`, `R ≡ 2`, `η ≡ 0`,
and `u` the standing tanh front centred at `2`. All hypotheses hold, and the theorem pins the
zero of `u` to `x = 2` on the whole tube. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc ((2 : ℝ) - 1) (2 + 1),
    acRadialWave 1 (fun _ => 2) (t,x) = 0 → |x - 2| ≤ 0 :=
  ac_radial_zero_trapping (acRadialWave 1 (fun _ => 2)) (fun _ => 2) (fun _ => 0) 1 1 0 1
    one_pos one_pos le_rfl one_pos (differentiable_const _) (differentiable_const _)
    (fun _ _ => by norm_num)
    (fun t _ => by simpa using hasDerivAt_const t (2 : ℝ))
    (fun _ _ => by simp)
    (by
      unfold acRadialWave
      exact (ac_wave_regular 1).1.continuous.comp (continuous_snd.sub continuous_const))
    (fun x => by
      simp only [acRadialWave]
      exact differentiable_const _)
    (fun t => by
      simp only [acRadialWave]
      exact (ac_wave_regular 1).1.comp (differentiable_id.sub_const 2))
    (fun t => by
      simp only [acRadialWave]
      rw [ac_wave_shift_deriv]
      exact (ac_wave_regular 1).2.comp (differentiable_id.sub_const 2))
    (fun t _ x _ => by
      have h := ac_radial_residual (ε := 1) one_pos (fun _ => (2 : ℝ)) t x 0 0
        (hasDerivAt_const t 2)
      exact sub_eq_zero.mp (h.trans (by simp)))
    (fun _ _ _ _ _ => by simp [acRadialWave])

/-- Known answer: on an inward-moving front centred on the sphere `x = 2` with curvature
coefficient `m = 2` and speed `r' = -1 = -m/x`, the radial residual vanishes exactly at `x = 2`. -/
example (t : ℝ) :
    deriv (fun s => acRadialWave 1 (fun s => 2 + t - s) (s,2)) t -
      (deriv (deriv (fun y => acRadialWave 1 (fun s => 2 + t - s) (t,y))) 2 +
        2 / 2 * deriv (fun y => acRadialWave 1 (fun s => 2 + t - s) (t,y)) 2 +
        1 / 1 ^ 2 * (acRadialWave 1 (fun s => 2 + t - s) (t,2) -
        acRadialWave 1 (fun s => 2 + t - s) (t,2) ^ 3)) = 0 := by
  rw [ac_radial_residual one_pos _ t 2 (-1) 2
    (by simpa using ((hasDerivAt_id t).const_sub (2 + t)))]
  norm_num

/-- A shrinking sphere glued smoothly to a constant radius after `t = 3`:
on `[0, 2]` it is `√(9 - 2t)`, the exact solution of `R' = -1/R` with `R(0) = 3`. -/
noncomputable def testRadius (t : ℝ) : ℝ :=
  Real.sqrt (9 - 2 * t + 2 * (t - 2) * Real.smoothTransition (t - 2))

lemma testRadius_arg_pos (t : ℝ) :
    0 < 9 - 2 * t + 2 * (t - 2) * Real.smoothTransition (t - 2) := by
  have h0 := Real.smoothTransition.nonneg (t - 2)
  have h1 := Real.smoothTransition.le_one (t - 2)
  rcases le_or_gt (t - 2) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]; linarith
  rcases le_or_gt (t - 2) 1 with h' | h'
  · nlinarith [mul_le_mul h' (by linarith : 1 - Real.smoothTransition (t - 2) ≤ 1)
      (by linarith) zero_le_one]
  · rw [Real.smoothTransition.one_of_one_le h'.le]; linarith

lemma testRadius_eq {t : ℝ} (ht : t < 2) : testRadius t = Real.sqrt (9 - 2 * t) := by
  rw [testRadius, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring_nf

lemma testRadius_differentiable : Differentiable ℝ testRadius := by
  intro t
  have hs : Differentiable ℝ (fun t : ℝ => Real.smoothTransition (t - 2)) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) |>.comp
      (differentiable_id.sub_const 2)
  exact (((differentiable_const _).sub (differentiable_id.const_mul 2)).add
    (((differentiable_id.sub_const 2).const_mul 2).mul hs) t).sqrt
      (testRadius_arg_pos t).ne'

lemma testRadius_flow {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt testRadius (-(1 / testRadius t)) t := by
  have hpos : (0 : ℝ) < 9 - 2 * t := by linarith [ht.2]
  have hd : HasDerivAt (fun y : ℝ => 9 - 2 * y) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 9
  have hsq := hd.sqrt hpos.ne'
  rw [testRadius_eq (by linarith [ht.2])]
  have hne : Real.sqrt (9 - 2 * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hval : -2 / (2 * Real.sqrt (9 - 2 * t)) = -(1 / Real.sqrt (9 - 2 * t)) := by
    field_simp
  rw [hval] at hsq
  refine hsq.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (show t < 2 by linarith [ht.2])] with y hy
  exact testRadius_eq hy

lemma testRadius_ge_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 2 ≤ testRadius t := by
  rw [testRadius_eq (by linarith [ht.2])]
  exact Real.le_sqrt_of_sq_le (by nlinarith [ht.2])

lemma wave_nonpos_of_nonpos {y : ℝ} (hy : y ≤ 0) : allenCahnWave 1 y ≤ 0 := by
  have hmono := (strictMono_of_deriv_pos (allenCahnWave_deriv_pos one_pos)).monotone
  simpa [allenCahnWave] using hmono hy

lemma wave_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ allenCahnWave 1 y := by
  have hmono := (strictMono_of_deriv_pos (allenCahnWave_deriv_pos one_pos)).monotone
  simpa [allenCahnWave] using hmono hy

/-- Joint satisfiability of the curved-front hypotheses: curvature coefficient `m = 1 > 0`, a
genuinely shrinking sphere `R(t) = √(9 - 2t)` obeying `R' = -m/R` on `(0, 1]`, tube half-width
`δ = 1`, and a growing error allowance `η(t) = 1 + t` whose speed `1` dominates the curvature
mismatch `m δ / (R (R - δ)) ≤ 1/2`. The solution is the unstable equilibrium `u ≡ 0`, which
solves the radial equation and is ordered between the two translated fronts at the initial time
and on both moving lateral boundaries. The conclusion `|x - R(t)| ≤ 1 + t` is degenerate here:
since `η ≥ δ`, every point of the tube already satisfies it, so this example checks only that
the hypotheses hold together with `m > 0`. (With `u ≡ 0` the initial ordering forces `η(0) ≥ δ`;
a curved witness with `η < δ` needs a non-constant exact radial solution, which is not
available in closed form. The planar witness above has `η ≡ 0 < δ`.) -/
example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (testRadius t - 1) (testRadius t + 1),
    (fun _ : ℝ × ℝ => (0 : ℝ)) (t,x) = 0 → |x - testRadius t| ≤ 1 + t :=
  ac_radial_zero_trapping (fun _ => 0) testRadius (fun t => 1 + t) 1 1 1 1
    one_pos one_pos zero_le_one one_pos testRadius_differentiable
    ((differentiable_const _).add differentiable_id)
    (fun t ht => by linarith [testRadius_ge_two ht])
    (fun t ht => testRadius_flow ht)
    (fun t ht => by
      have h2 := testRadius_ge_two ⟨ht.1.le, ht.2⟩
      have hderiv : deriv (fun t : ℝ => 1 + t) t = 1 := by
        simp
      rw [hderiv, div_le_one (by nlinarith)]
      nlinarith)
    continuous_const (fun _ => differentiable_const _) (fun _ => differentiable_const _)
    (fun _ => by simp)
    (fun _ _ _ _ => by simp)
    (fun t ht x hx _ => by
      refine ⟨wave_nonpos_of_nonpos ?_, wave_nonneg_of_nonneg ?_⟩
      · simp only [Pi.add_apply]; linarith [hx.2, ht.1]
      · simp only [Pi.sub_apply]; linarith [hx.1, ht.1])
