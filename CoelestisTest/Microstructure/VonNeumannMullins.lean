import Coelestis.Microstructure.VonNeumannMullins
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for MK-08 · von Neumann–Mullins law

1. **The hypotheses can hold together** (the statements are not vacuous): algebraic data for six
   straight sides and 120° junctions (`a = (1, 0)`, `b = (−1/2, √3/2)`, `c = (−1/2, −√3/2)` at
   every vertex, zero curvature and velocity) satisfy the hypotheses of `von_neumann_mullins`,
   giving `dA/dt = 0`. These repeated tangent vectors are local junction data; this witness does not
   construct a globally closed hexagonal boundary.
2. **Known answers**: a three-sided grain bounded by circular arcs of unit curvature and length
   `π/3` meeting at 120° shrinks at `dA/dt = −π M γ`; a five-sided grain shrinks at `π M γ / 3`, a
   seven-sided one grows at `π M γ / 3`.
-/

namespace Coelestis.Microstructure.Test.VNM

open InnerProductGeometry Real

local notation "E²" => EuclideanSpace ℝ (Fin 2)

private noncomputable def a : E² := !₂[1, 0]
private noncomputable def b : E² := !₂[-1 / 2, √3 / 2]
private noncomputable def c : E² := !₂[-1 / 2, -(√3 / 2)]

private theorem norm_a : ‖a‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [a, Fin.sum_univ_two]

private theorem norm_b : ‖b‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [b, Fin.sum_univ_two, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num

private theorem norm_c : ‖c‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [c, Fin.sum_univ_two, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num

private theorem balance (γ : ℝ) : γ • a + γ • b + γ • c = 0 := by
  ext i; fin_cases i <;> simp [a, b, c]; ring

private theorem angle_ab : angle a b = 2 * π / 3 :=
  (isotropic_junction_angles 1 a b c one_pos norm_a norm_b norm_c (balance 1)).2.2

/-- Test 1: the regular hexagonal grain satisfies all hypotheses; its area is stationary. -/
example (M γ : ℝ) (hγ : 0 < γ) :
    (0 : ℝ) = π * M * γ / 3 * ((6 : ℕ) - 6) :=
  von_neumann_mullins 6 M γ 0 hγ (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0) (fun _ => π / 3)
    (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => norm_a) (fun _ => norm_b) (fun _ => norm_c)
    (fun _ => balance γ) (fun _ => by rw [angle_ab]; ring)
    (by simp; ring) (fun _ _ _ => by simp) (by simp)

/-- Test 2a: a three-sided grain whose sides are circular arcs of unit curvature and length `π/3`
(total side curvature `π = 2π − 3 · π/3`) shrinks at `dA/dt = −π M γ`. -/
example (M γ : ℝ) (hγ : 0 < γ) : -(π * M * γ) = π * M * γ / 3 * ((3 : ℕ) - 6) :=
  von_neumann_mullins 3 M γ (-(π * M * γ)) hγ (fun _ => π / 3) (fun _ _ => 1)
    (fun _ _ => M * γ) (fun _ => π / 3)
    (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => norm_a) (fun _ => norm_b) (fun _ => norm_c)
    (fun _ => balance γ) (fun _ => by rw [angle_ab]; ring)
    (by simp; ring) (fun _ _ _ => by ring) (by simp; ring)

/-- Test 2b: five-sided grains shrink, seven-sided grains grow, at rate `π M γ / 3`. -/
example (M γ : ℝ) : π * M * γ / 3 * ((5 : ℕ) - 6) = -(π * M * γ / 3) ∧
    π * M * γ / 3 * ((7 : ℕ) - 6) = π * M * γ / 3 := by
  constructor <;> push_cast <;> ring

example : π * 1 * 1 / 3 * ((5 : ℕ) - 6) < 0 :=
  ((von_neumann_mullins_sign 5 1 1 one_pos one_pos).1).2 (by norm_num)

-- ==== appended: R-LEDGER-E (Claude Opus 5.5 medium, 2026-12-25) ====

section Reynolds

/-- A circle of radius `1 − 5t/6` traversed once counter-clockwise, as a single side. -/
private noncomputable def cX : ℝ × ℝ → ℝ := fun p => (1 - 5 / 6 * p.1) * Real.cos (2 * π * p.2)
private noncomputable def cY : ℝ × ℝ → ℝ := fun p => (1 - 5 / 6 * p.1) * Real.sin (2 * π * p.2)

private theorem cX_smooth : ContDiff ℝ 2 cX :=
  (contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))

private theorem cY_smooth : ContDiff ℝ 2 cY :=
  (contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))

private theorem cX_u (u : ℝ) : partialParam cX (0, u) = -(2 * π) * Real.sin (2 * π * u) := by
  have h1 := hasDerivAt_partialParam (cX_smooth.of_le (by norm_num)) 0 u
  have h2 : HasDerivAt (fun s => cX (0, s)) (-(2 * π) * Real.sin (2 * π * u)) u := by
    have := ((hasDerivAt_id u).const_mul (2 * π)).cos
    simp only [cX]; convert this.const_mul (1 - 5 / 6 * (0 : ℝ)) using 1 <;> simp; ring
  exact h1.unique h2

private theorem cY_u (u : ℝ) : partialParam cY (0, u) = 2 * π * Real.cos (2 * π * u) := by
  have h1 := hasDerivAt_partialParam (cY_smooth.of_le (by norm_num)) 0 u
  have h2 : HasDerivAt (fun s => cY (0, s)) (2 * π * Real.cos (2 * π * u)) u := by
    have := ((hasDerivAt_id u).const_mul (2 * π)).sin
    simp only [cY]; convert this.const_mul (1 - 5 / 6 * (0 : ℝ)) using 1 <;> simp; ring
  exact h1.unique h2

private theorem cX_t (u : ℝ) : partialTime cX (0, u) = -(5 / 6) * Real.cos (2 * π * u) := by
  have h1 := hasDerivAt_partialTime (cX_smooth.of_le (by norm_num)) 0 u
  have h2 : HasDerivAt (fun s => cX (s, u)) (-(5 / 6) * Real.cos (2 * π * u)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (5 / 6 : ℝ)).const_sub 1).mul_const
      (Real.cos (2 * π * u))
    simp only [cX]; convert this using 1 <;> first | rfl | ring
  exact h1.unique h2

private theorem cY_t (u : ℝ) : partialTime cY (0, u) = -(5 / 6) * Real.sin (2 * π * u) := by
  have h1 := hasDerivAt_partialTime (cY_smooth.of_le (by norm_num)) 0 u
  have h2 : HasDerivAt (fun s => cY (s, u)) (-(5 / 6) * Real.sin (2 * π * u)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (5 / 6 : ℝ)).const_sub 1).mul_const
      (Real.sin (2 * π * u))
    simp only [cY]; convert this using 1 <;> first | rfl | ring
  exact h1.unique h2

private theorem c_speed (u : ℝ) : sideSpeed cX cY (0, u) = 2 * π := by
  rw [sideSpeed, cX_u, cY_u]
  have : (-(2 * π) * Real.sin (2 * π * u)) ^ 2 + (2 * π * Real.cos (2 * π * u)) ^ 2 =
      (2 * π) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * u)]
  rw [this, Real.sqrt_sq (by positivity)]

private theorem c_velocity (u : ℝ) : inwardNormalVelocity cX cY (0, u) = 5 / 6 := by
  rw [inwardNormalVelocity, c_speed, cX_u, cY_u, cX_t, cY_t]
  have hπ : (2 * π) ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * u)]

/-- Known answer: the Green area of the unit circle is `π`. -/
example : greenArea (fun _ : Fin 1 => cX) (fun _ => cY) 0 = π := by
  simp only [greenArea, Finset.univ_unique, Finset.sum_singleton, cX_u, cY_u]
  have : ∀ u : ℝ, cX (0, u) * (2 * π * Real.cos (2 * π * u)) -
      cY (0, u) * (-(2 * π) * Real.sin (2 * π * u)) = 2 * π := by
    intro u; simp only [cX, cY]; linear_combination (2 * π) * Real.sin_sq_add_cos_sq (2 * π * u)
  simp only [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  ring

private theorem c_closeX (_k : Fin 1) (t : ℝ) :
    cX (t, 1) = cX (t, 0) := by
  simp [cX, Real.cos_two_pi]

private theorem c_closeY (_k : Fin 1) (t : ℝ) :
    cY (t, 1) = cY (t, 0) := by
  simp [cY, Real.sin_two_pi]

/-- Non-vacuity and known answer: the shrinking circle `r(t) = 1 − 5t/6` as a one-sided grain with
one isotropic junction (exterior angle `π/3`), curvature `5/6` per unit `κ`-budget and
`M = γ = 1` satisfies every hypothesis of `von_neumann_mullins_green` at `t = 0`; the law gives
`dA/dt = (π/3)(1 − 6) = −5π/3`, which equals `d(π r²)/dt = 2π r r' = −5π/3`. -/
example : HasDerivAt (greenArea (fun _ : Fin 1 => cX) (fun _ => cY))
    (π * 1 * 1 / 3 * ((1 : ℕ) - 6)) 0 :=
  von_neumann_mullins_green 1 1 1 one_pos (fun _ => cX) (fun _ => cY) (fun _ => cX_smooth)
    (fun _ => cY_smooth) (fun k t => by simpa using c_closeX k t)
    (fun k t => by simpa using c_closeY k t) 0 (fun _ _ => 5 / 6) (fun _ => π / 3)
    (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => norm_a) (fun _ => norm_b) (fun _ => norm_c)
    (fun _ => balance 1) (fun _ => by rw [angle_ab]; ring)
    (by simp only [c_speed, intervalIntegral.integral_const, Finset.univ_unique,
          Finset.sum_singleton, sub_zero, smul_eq_mul, one_mul]; ring)
    (fun _ u _ => by rw [c_velocity]; ring)

example : π * 1 * 1 / 3 * ((1 : ℕ) - 6) = 2 * π * 1 * (-(5 / 6) : ℝ) := by push_cast; ring

end Reynolds

-- ==== appended: R-MK08 (Claude Opus 5.5 medium, 2026-12-26) ====

section Umlauf

open Set

/-- Known answer: the unit tangent of the circle side at `t = 0` is `i e^{2π i u}`. -/
private theorem c_tangent (u : ℝ) :
    unitTangent cX cY (0, u) = Complex.I * Complex.exp ((2 * π * u : ℝ) * Complex.I) := by
  rw [unitTangent, c_speed, cX_u, cY_u, Complex.exp_mul_I]
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [div_eq_iff hπ, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Non-vacuity of MK-08.8: the circle side satisfies the Frenet equation with `ω = 2π` (curvature
`1`, speed `2π`) and no corner turning, and the total turning is `2π` (known answer). -/
example : ∑ _k : Fin 1, (∫ _u in (0 : ℝ)..1, (2 * π : ℝ)) + ∑ _k : Fin 1, (0 : ℝ) = 2 * π := by
  refine total_turning_eq_two_pi (fun _ u => unitTangent cX cY (0, u)) (fun _ _ => 2 * π)
    (fun _ => 0) (fun _ => continuous_const) ?_ ?_ ?_ ?_
  · intro _ u _
    simp only [c_tangent]
    have h := (((hasDerivAt_id u).const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp
    convert h.const_mul Complex.I using 1
    · funext s; simp
    · simp only [id]; push_cast; ring
  · intro _
    rw [c_tangent]; simp
  · intro _
    simp only [c_tangent, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [show ((2 * π * (1 : ℝ) : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
    simp
  · simp [Real.pi_pos]

/-- The regular hexagon with unit sides, vertices `e^{iπk/3}`. -/
private noncomputable def hx : Fin 6 → ℝ := ![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2]
private noncomputable def hy : Fin 6 → ℝ :=
  ![0, √3 / 2, √3 / 2, 0, -(√3 / 2), -(√3 / 2)]
private noncomputable def hdx (k : Fin 6) : ℝ := hx (finRotate 6 k) - hx k
private noncomputable def hdy (k : Fin 6) : ℝ := hy (finRotate 6 k) - hy k

/-- Side `k` of the (static) hexagon, from vertex `k` to vertex `k + 1`. -/
private noncomputable def HX (k : Fin 6) : ℝ × ℝ → ℝ := fun p => hx k + p.2 * hdx k
private noncomputable def HY (k : Fin 6) : ℝ × ℝ → ℝ := fun p => hy k + p.2 * hdy k

private theorem HX_eq (k : Fin 6) : HX k = fun p => hx k + p.2 * hdx k := rfl
private theorem HY_eq (k : Fin 6) : HY k = fun p => hy k + p.2 * hdy k := rfl

private theorem HX_smooth (k : Fin 6) : ContDiff ℝ 2 (HX k) :=
  contDiff_const.add (contDiff_snd.mul contDiff_const)
private theorem HY_smooth (k : Fin 6) : ContDiff ℝ 2 (HY k) :=
  contDiff_const.add (contDiff_snd.mul contDiff_const)

private theorem lin_param (a d t u : ℝ) :
    partialParam (fun p : ℝ × ℝ => a + p.2 * d) (t, u) = d := by
  have h1 := hasDerivAt_partialParam (f := fun p : ℝ × ℝ => a + p.2 * d)
    (contDiff_const.add (contDiff_snd.mul contDiff_const)) t u
  have h2 : HasDerivAt (fun s => a + s * d) d u := by
    simpa using ((hasDerivAt_id u).mul_const d).const_add a
  exact h1.unique h2

private theorem lin_time (a d t u : ℝ) :
    partialTime (fun p : ℝ × ℝ => a + p.2 * d) (t, u) = 0 := by
  have h1 := hasDerivAt_partialTime (f := fun p : ℝ × ℝ => a + p.2 * d)
    (contDiff_const.add (contDiff_snd.mul contDiff_const)) t u
  exact h1.unique (hasDerivAt_const t _)

private theorem s3 : (√3 / 2) ^ 2 = (3 / 4 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

private theorem h_unit (k : Fin 6) : hdx k ^ 2 + hdy k ^ 2 = 1 := by
  fin_cases k <;> simp [hdx, hdy, hx, hy] <;> first | nlinarith [s3] | norm_num

private theorem h_speed (k : Fin 6) (t u : ℝ) : sideSpeed (HX k) (HY k) (t, u) = 1 := by
  rw [sideSpeed, HX_eq, HY_eq, lin_param, lin_param, h_unit, Real.sqrt_one]

private theorem h_tangent (k : Fin 6) (t u : ℝ) :
    unitTangent (HX k) (HY k) (t, u) = (hdx k : ℂ) + (hdy k : ℂ) * Complex.I := by
  rw [unitTangent, h_speed]
  rw [HX_eq, HY_eq, lin_param, lin_param, Complex.ofReal_one, div_one]

private theorem h_corner (k : Fin 6) :
    (hdx (finRotate 6 k) : ℂ) + (hdy (finRotate 6 k) : ℂ) * Complex.I =
      Complex.exp ((π / 3 : ℝ) * Complex.I) * ((hdx k : ℂ) + (hdy k : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;>
  fin_cases k <;> simp [hdx, hdy, hx, hy] <;> ring_nf <;>
    nlinarith [s3]

/-- Non-vacuity and known answer for MK-08.9: the static regular hexagon (straight sides, `κ = 0`,
`v = 0`) with the 120° junction data `a, b, c` at every vertex satisfies every hypothesis of
`von_neumann_mullins_frenet`; the law gives `dA/dt = (π M γ / 3)(6 − 6) = 0`, the known area rate
of a static grain. -/
example : HasDerivAt (greenArea HX HY) (π * 1 * 1 / 3 * ((6 : ℕ) - 6)) 0 := by
  refine von_neumann_mullins_frenet 6 1 1 one_pos HX HY HX_smooth HY_smooth ?_ ?_ 0
    (fun _ _ => 0) (fun _ => continuous_const) (fun _ => π / 3) (fun _ => a) (fun _ => b)
    (fun _ => c) (fun _ => norm_a) (fun _ => norm_b) (fun _ => norm_c) (fun _ => balance 1)
    (fun _ => by rw [angle_ab]; ring) ?_ ?_ ?_ ?_ ?_
  · intro k t; simp only [HX_eq, hdx]; ring
  · intro k t; simp only [HY_eq, hdy]; ring
  · intro k u _
    simp only [h_tangent, zero_mul, Complex.ofReal_zero, mul_zero, zero_mul]
    exact hasDerivAt_const u _
  · intro k
    rw [h_speed]; exact one_ne_zero
  · intro k
    rw [h_tangent, h_tangent, h_corner]
  · simp only [zero_mul, intervalIntegral.integral_zero, Finset.sum_const_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (6 : ℕ) * (π / 3) - 2 * π = 0 by push_cast; ring, abs_zero]
    positivity
  · intro k u _
    rw [inwardNormalVelocity, HX_eq, HY_eq, lin_time, lin_time]
    simp

end Umlauf

end Coelestis.Microstructure.Test.VNM
