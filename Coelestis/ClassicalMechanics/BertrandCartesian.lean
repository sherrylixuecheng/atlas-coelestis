import Coelestis.ClassicalMechanics.BertrandNewtonReduction
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# CM-11 · Bertrand: from Newton's Cartesian equation to the polar equations

**Theory.** Bertrand's theorem (1873): if every bounded orbit of an attractive central force is
closed, the force is `k / r²` or `k r`. CM-11.20 proved it with Newton's equations in polar form,
`r'' = r θ'² - F(r)`, `r² θ' = L ≠ 0`. Here the hypothesis is moved to Newton's vector equation in
the plane, so no polar-coordinate input remains.

**Setting.** A particle of unit mass at `(x(t), y(t)) ∈ ℝ²`, velocity `(vx, vy)`, under the
attractive central force `-F(|x|) x / |x|`, `|x| = √(x² + y²)`:
`vx' = -F(|x|) x / |x|`, `vy' = -F(|x|) y / |x|`, with `(x(t), y(t)) ≠ 0` for all `t`. An orbit is
closed if the motion is periodic: `x(t + T) = x(t)` and `y(t + T) = y(t)` for some `T > 0`.

1. `angular_momentum_conserved` (helper): `L = x vy - y vx` is constant.
2. `polar_of_cartesian`: the radius `r = √(x² + y²)` and the continuous angle
   `θ(t) = θ₀ + ∫₀ᵗ L / r²` (`θ₀ = arg (x(0) + i y(0))`) satisfy `x = r cos θ`, `y = r sin θ`
   (`g = (x cos θ + y sin θ)/r` has zero derivative and `g(0) = 1`), `r² θ' = L` and
   `r'' = r θ'² - F(r)`.
3. `cartesian_closed_iff_polar_closed` (helper): for a polar representation with `r² θ' = L`, the
   Cartesian motion is `T`-periodic iff `r` is `T`-periodic and `θ(t + T) = θ(t) + 2π m` for one
   integer `m` (the same `T`; `θ(t + T) - θ(t)` has derivative `L/r(t+T)² - L/r(t)² = 0`).
4. `bertrand_of_cartesian_orbit_closure`: Bertrand's theorem with closure of the bounded
   non-radial Cartesian orbits as the only closure input, from CM-11.20: a polar orbit is turned
   into the Cartesian orbit `(r cos θ, r sin θ)`, whose periodicity is round 5's closure by (3).

**Assumptions not derived here.** `F > 0`, `C⁴` on `(0, ∞)` and stability of every circular orbit
(`3 + r F'/F > 0`) are hypotheses, as in CM-11.18 and CM-11.20. The closure hypothesis is asked only
of orbits with `L ≠ 0`, which makes the theorem stronger (for `F > 0` there are no bounded radial
orbits).
-/

namespace Coelestis.ClassicalMechanics

open Set Real

/-- **Conservation of angular momentum** for Newton's equation `x'' = -F(|x|) x / |x|` in `ℝ²`. -/
theorem angular_momentum_conserved {F x y vx vy : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (-(F (√(x t ^ 2 + y t ^ 2)) * x t / √(x t ^ 2 + y t ^ 2))) t)
    (hvy : ∀ t, HasDerivAt vy (-(F (√(x t ^ 2 + y t ^ 2)) * y t / √(x t ^ 2 + y t ^ 2))) t) :
    ∀ t, x t * vy t - y t * vx t = x 0 * vy 0 - y 0 * vx 0 := by
  have hd : ∀ t, HasDerivAt (fun t => x t * vy t - y t * vx t) 0 t := fun t => by
    convert ((hx t).mul (hvy t)).sub ((hy t).mul (hvx t)) using 1; ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  exact fun t => hc t 0

/-- **Polar form of Newton's Cartesian equation.** Let `(x(t), y(t))` solve
`x'' = -F(|x|) x / |x|` in `ℝ²` (velocities `vx`, `vy`), with `(x(t), y(t)) ≠ 0` for all `t`. Then
the angular momentum `L = x vy - y vx` is conserved, and there are a radius `r = √(x² + y²)` and a
differentiable angle `θ` with `x = r cos θ`, `y = r sin θ`, `r² θ' = L` and `r'' = r θ'² - F(r)`. -/
theorem polar_of_cartesian {F x y vx vy : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (vx t) t) (hy : ∀ t, HasDerivAt y (vy t) t)
    (hvx : ∀ t, HasDerivAt vx (-(F (√(x t ^ 2 + y t ^ 2)) * x t / √(x t ^ 2 + y t ^ 2))) t)
    (hvy : ∀ t, HasDerivAt vy (-(F (√(x t ^ 2 + y t ^ 2)) * y t / √(x t ^ 2 + y t ^ 2))) t)
    (hne : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0) :
    ∃ (L : ℝ) (r r' θ ω : ℝ → ℝ), (∀ t, x t * vy t - y t * vx t = L) ∧
      (∀ t, r t = √(x t ^ 2 + y t ^ 2)) ∧
      (∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t)) ∧
      (∀ t, HasDerivAt r (r' t) t) ∧ (∀ t, HasDerivAt θ (ω t) t) ∧
      (∀ t, r t ^ 2 * ω t = L) ∧ (∀ t, HasDerivAt r' (r t * ω t ^ 2 - F (r t)) t) := by
  have hL := angular_momentum_conserved hx hy hvx hvy
  set L := x 0 * vy 0 - y 0 * vx 0 with hLdef
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ → ℝ, ∀ t, r t = √(x t ^ 2 + y t ^ 2) := ⟨_, fun _ => rfl⟩
  have hq : ∀ t, 0 < x t ^ 2 + y t ^ 2 := fun t => lt_of_le_of_ne (by positivity) (hne t).symm
  have hrpos : ∀ t, 0 < r t := fun t => by rw [hrdef]; exact Real.sqrt_pos.2 (hq t)
  have hrsq : ∀ t, r t ^ 2 = x t ^ 2 + y t ^ 2 := fun t => by rw [hrdef]; exact sq_sqrt (hq t).le
  have hr : ∀ t, HasDerivAt r ((x t * vx t + y t * vy t) / r t) t := fun t => by
    have h := (((hx t).pow 2).add ((hy t).pow 2)).sqrt (hne t)
    have hs : √(x t ^ 2 + y t ^ 2) ≠ 0 := by rw [← hrdef]; exact (hrpos t).ne'
    have h2 : HasDerivAt (fun t => √(x t ^ 2 + y t ^ 2))
        ((x t * vx t + y t * vy t) / √(x t ^ 2 + y t ^ 2)) t := by
      convert h using 1
      simp only [Pi.add_apply, Pi.pow_apply]
      field_simp
      ring
    rw [show r = fun t => √(x t ^ 2 + y t ^ 2) from funext hrdef]
    exact h2
  have hvx' : ∀ t, HasDerivAt vx (-(F (r t) * x t / r t)) t := fun t => by
    rw [hrdef]; exact hvx t
  have hvy' : ∀ t, HasDerivAt vy (-(F (r t) * y t / r t)) t := fun t => by
    rw [hrdef]; exact hvy t
  have hrcont : Continuous r := continuous_iff_continuousAt.2 fun t => (hr t).continuousAt
  set ω : ℝ → ℝ := fun t => L / r t ^ 2 with hωdef
  have hωcont : Continuous ω :=
    continuous_const.div (hrcont.pow 2) fun t => pow_ne_zero 2 (hrpos t).ne'
  have hang : ∀ t, r t ^ 2 * ω t = L := fun t => by
    have := (hrpos t).ne'
    simp only [hωdef]; field_simp
  -- the initial angle
  set z : ℂ := ⟨x 0, y 0⟩ with hz
  have hz0 : z ≠ 0 := fun h => hne 0 (by
    have h1 : x 0 = 0 := congrArg Complex.re h
    have h2 : y 0 = 0 := congrArg Complex.im h
    rw [h1, h2]; ring)
  have hnz : ‖z‖ = r 0 := by
    rw [Complex.norm_def, Complex.normSq_mk, hrdef]; congr 1; ring
  have hc0 : cos (Complex.arg z) = x 0 / r 0 := by rw [Complex.cos_arg hz0, hnz]
  have hs0 : sin (Complex.arg z) = y 0 / r 0 := by rw [Complex.sin_arg, hnz]
  set θ : ℝ → ℝ := fun t => Complex.arg z + ∫ s in (0 : ℝ)..t, ω s with hθdef
  have hθ : ∀ t, HasDerivAt θ (ω t) t := fun t =>
    ((hωcont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hθ0 : θ 0 = Complex.arg z := by simp [hθdef]
  -- `g = (x cos θ + y sin θ) / r` is constant
  have hg : ∀ t, HasDerivAt (fun t => (x t * cos (θ t) + y t * sin (θ t)) / r t) 0 t := fun t => by
    have hnum := ((hx t).mul (hθ t).cos).add ((hy t).mul (hθ t).sin)
    convert hnum.div (hr t) (hrpos t).ne' using 1
    have hr0 := (hrpos t).ne'
    have hω : ω t * r t ^ 2 = L := by rw [mul_comm]; exact hang t
    have key : (vx t * cos (θ t) + x t * (-sin (θ t) * ω t) +
        (vy t * sin (θ t) + y t * (cos (θ t) * ω t))) * r t ^ 2 -
        (x t * cos (θ t) + y t * sin (θ t)) * (x t * vx t + y t * vy t) = 0 := by
      linear_combination (vx t * cos (θ t) + vy t * sin (θ t)) * hrsq t +
        (y t * cos (θ t) - x t * sin (θ t)) * hω - (y t * cos (θ t) - x t * sin (θ t)) * hL t
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [show (vx t * cos (θ t) + x t * (-sin (θ t) * ω t) +
        (vy t * sin (θ t) + y t * (cos (θ t) * ω t))) * r t -
        (x t * cos (θ t) + y t * sin (θ t)) * ((x t * vx t + y t * vy t) / r t) =
        ((vx t * cos (θ t) + x t * (-sin (θ t) * ω t) +
        (vy t * sin (θ t) + y t * (cos (θ t) * ω t))) * r t ^ 2 -
        (x t * cos (θ t) + y t * sin (θ t)) * (x t * vx t + y t * vy t)) / r t by
      field_simp, key, zero_div, zero_div]
  have hgc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv)
  have hg1 : ∀ t, x t * cos (θ t) + y t * sin (θ t) = r t := fun t => by
    have h := hgc t 0
    simp only [hθ0, hc0, hs0] at h
    have := (hrpos t).ne'
    have h0 := (hrpos 0).ne'
    field_simp at h
    rw [← hrsq 0] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 h0) h
  have hxy : ∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t) := fun t => by
    have hsum : (x t - r t * cos (θ t)) ^ 2 + (y t - r t * sin (θ t)) ^ 2 = 0 := by
      linear_combination (-1) * hrsq t - 2 * r t * hg1 t + r t ^ 2 * sin_sq_add_cos_sq (θ t)
    have h1 : (x t - r t * cos (θ t)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x t - r t * cos (θ t)), sq_nonneg (y t - r t * sin (θ t))]
    have h2 : (y t - r t * sin (θ t)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x t - r t * cos (θ t)), sq_nonneg (y t - r t * sin (θ t))]
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)⟩
  refine ⟨L, r, fun t => (x t * vx t + y t * vy t) / r t, θ, ω, hL, hrdef, hxy, hr, hθ, hang,
    fun t => ?_⟩
  have hnum := ((hx t).mul (hvx' t)).add ((hy t).mul (hvy' t))
  convert hnum.div (hr t) (hrpos t).ne' using 1
  have hr0 := (hrpos t).ne'
  have key2 : (vx t ^ 2 + vy t ^ 2) * r t ^ 2 - (x t * vx t + y t * vy t) ^ 2 = L ^ 2 := by
    rw [← hL t]; linear_combination (vx t ^ 2 + vy t ^ 2) * hrsq t
  simp only [Pi.add_apply, Pi.mul_apply, hωdef]
  rw [show ((vx t * vx t + x t * -(F (r t) * x t / r t) + (vy t * vy t + y t * -(F (r t) * y t / r t)))
      * r t - (x t * vx t + y t * vy t) * ((x t * vx t + y t * vy t) / r t)) / r t ^ 2 =
      (((vx t ^ 2 + vy t ^ 2) * r t ^ 2 - (x t * vx t + y t * vy t) ^ 2) -
        F (r t) * (x t ^ 2 + y t ^ 2) * r t) / r t ^ 3 by field_simp; ring, key2, ← hrsq t]
  field_simp

/-- **Closed Cartesian orbits are round 5's closed polar orbits, with the same period.** If
`x = r cos θ`, `y = r sin θ` with `r > 0`, `θ' = ω` and `r² ω = L`, then the Cartesian motion is
`T`-periodic iff `r` is `T`-periodic and the angle advances by `2π m` over every time `T`, for one
integer `m`. -/
theorem cartesian_closed_iff_polar_closed {x y r θ ω : ℝ → ℝ} {L : ℝ}
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hang : ∀ t, r t ^ 2 * ω t = L) (hpos : ∀ t, 0 < r t)
    (hxy : ∀ t, x t = r t * cos (θ t) ∧ y t = r t * sin (θ t)) (T : ℝ) :
    (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ↔
      ∃ m : ℤ, ∀ t, r (t + T) = r t ∧ θ (t + T) = θ t + 2 * π * m := by
  have hsq : ∀ t, r t ^ 2 = x t ^ 2 + y t ^ 2 := fun t => by
    rw [(hxy t).1, (hxy t).2]; linear_combination (-(r t) ^ 2) * sin_sq_add_cos_sq (θ t)
  have hωeq : ∀ t, ω t = L / r t ^ 2 := fun t => by
    rw [← hang t]; field_simp [(hpos t).ne']
  constructor
  · intro hper
    have hrT : ∀ t, r (t + T) = r t := fun t => by
      have h : r (t + T) ^ 2 = r t ^ 2 := by rw [hsq, hsq, (hper t).1, (hper t).2]
      exact (pow_left_inj₀ (hpos _).le (hpos _).le two_ne_zero).1 h
    have hcos : ∀ t, cos (θ (t + T)) = cos (θ t) := fun t => by
      have h := (hper t).1
      rw [(hxy _).1, (hxy t).1, hrT] at h
      exact mul_left_cancel₀ (hpos t).ne' h
    have hsin : ∀ t, sin (θ (t + T)) = sin (θ t) := fun t => by
      have h := (hper t).2
      rw [(hxy _).2, (hxy t).2, hrT] at h
      exact mul_left_cancel₀ (hpos t).ne' h
    have hd : ∀ t, HasDerivAt (fun t => θ (t + T) - θ t) 0 t := fun t => by
      convert (HasDerivAt.comp_add_const t T (hθ (t + T))).sub (hθ t) using 1
      rw [hωeq, hωeq, hrT, sub_self]
    have hdc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv)
    have hcos1 : cos (θ (0 + T) - θ 0) = 1 := by
      rw [cos_sub, hcos, hsin]; linear_combination sin_sq_add_cos_sq (θ 0)
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 hcos1
    refine ⟨n, fun t => ⟨hrT t, ?_⟩⟩
    have := hdc t 0
    linear_combination this - hn
  · rintro ⟨m, hm⟩ t
    have hc : cos (θ (t + T)) = cos (θ t) := by
      rw [(hm t).2, show θ t + 2 * π * m = θ t + m * (2 * π) by ring, cos_add_int_mul_two_pi]
    have hs : sin (θ (t + T)) = sin (θ t) := by
      rw [(hm t).2, show θ t + 2 * π * m = θ t + m * (2 * π) by ring, sin_add_int_mul_two_pi]
    rw [(hxy _).1, (hxy t).1, (hxy _).2, (hxy t).2, (hm t).1, hc, hs]
    exact ⟨rfl, rfl⟩

/-- **Bertrand's theorem (Newton's Cartesian equation).** Let a particle of unit mass move in the
plane under the attractive central force `x'' = -F(|x|) x / |x|`, with `F(r) > 0`, `F` of class
`C⁴` on `(0, ∞)` and every circular orbit stable (`3 + r F'(r)/F(r) > 0`). If every bounded orbit
with nonzero angular momentum is closed — every solution with `a ≤ |x(t)| ≤ b` for some `a > 0`
and `x(0) vy(0) - y(0) vx(0) ≠ 0` is periodic in time — then `F = k / r²` or `F = k r` with
`k > 0`. Proof: each polar orbit of CM-11.20 is the polar form of the Cartesian orbit
`(r cos θ, r sin θ)`, whose periodicity is CM-11.20's closure by
`cartesian_closed_iff_polar_closed`. -/
theorem bertrand_of_cartesian_orbit_closure {F : ℝ → ℝ}
    (hF : ∀ r, 0 < r → 0 < F r) (hF4 : ContDiffOn ℝ 4 F (Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * deriv F r / F r)
    (hclosed : ∀ x y vx vy : ℝ → ℝ,
      (∀ t, HasDerivAt x (vx t) t) → (∀ t, HasDerivAt y (vy t) t) →
      (∀ t, HasDerivAt vx (-(F (√(x t ^ 2 + y t ^ 2)) * x t / √(x t ^ 2 + y t ^ 2))) t) →
      (∀ t, HasDerivAt vy (-(F (√(x t ^ 2 + y t ^ 2)) * y t / √(x t ^ 2 + y t ^ 2))) t) →
      x 0 * vy 0 - y 0 * vx 0 ≠ 0 →
      (∃ a b : ℝ, 0 < a ∧ ∀ t, a ≤ √(x t ^ 2 + y t ^ 2) ∧ √(x t ^ 2 + y t ^ 2) ≤ b) →
      ∃ T > 0, ∀ t, x (t + T) = x t ∧ y (t + T) = y t) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  refine bertrand_of_newton_orbit_closure hF hF4 hstable
    fun r r' θ ω L hL hr hθ hang hr'' hbd => ?_
  obtain ⟨a, b, ha, hab⟩ := hbd
  have hpos : ∀ t, 0 < r t := fun t => ha.trans_le (hab t).1
  have hωeq : ∀ t, ω t = L / r t ^ 2 := fun t => by
    rw [← hang t]; field_simp [(hpos t).ne']
  have hρ : ∀ t, √((r t * cos (θ t)) ^ 2 + (r t * sin (θ t)) ^ 2) = r t := fun t => by
    rw [show (r t * cos (θ t)) ^ 2 + (r t * sin (θ t)) ^ 2 = r t ^ 2 by
      linear_combination r t ^ 2 * cos_sq_add_sin_sq (θ t)]
    exact sqrt_sq (hpos t).le
  have hLr : ∀ t, HasDerivAt (fun t => L / r t) ((0 * r t - L * r' t) / r t ^ 2) t := fun t =>
    (hasDerivAt_const t L).div (hr t) (hpos t).ne'
  obtain ⟨T, hT, hper⟩ := hclosed (fun t => r t * cos (θ t)) (fun t => r t * sin (θ t))
    (fun t => r' t * cos (θ t) - L / r t * sin (θ t))
    (fun t => r' t * sin (θ t) + L / r t * cos (θ t))
    (fun t => by
      convert (hr t).mul (hθ t).cos using 1
      rw [hωeq]; field_simp [(hpos t).ne']; ring)
    (fun t => by
      convert (hr t).mul (hθ t).sin using 1
      rw [hωeq]; field_simp [(hpos t).ne'])
    (fun t => by
      rw [hρ]
      convert ((hr'' t).mul (hθ t).cos).sub ((hLr t).mul (hθ t).sin) using 1
      rw [hωeq]; field_simp [(hpos t).ne']; ring)
    (fun t => by
      rw [hρ]
      convert ((hr'' t).mul (hθ t).sin).add ((hLr t).mul (hθ t).cos) using 1
      rw [hωeq]; field_simp [(hpos t).ne']; ring)
    (by
      have h0 := (hpos 0).ne'
      have : r 0 * cos (θ 0) * (r' 0 * sin (θ 0) + L / r 0 * cos (θ 0)) -
          r 0 * sin (θ 0) * (r' 0 * cos (θ 0) - L / r 0 * sin (θ 0)) = L := by
        field_simp; linear_combination L * sin_sq_add_cos_sq (θ 0)
      rw [this]; exact hL)
    ⟨a, b, ha, fun t => by rw [hρ]; exact hab t⟩
  exact ⟨T, hT, (cartesian_closed_iff_polar_closed hθ hang hpos (fun t => ⟨rfl, rfl⟩) T).1 hper⟩

end Coelestis.ClassicalMechanics
