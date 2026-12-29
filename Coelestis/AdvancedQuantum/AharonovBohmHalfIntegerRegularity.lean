import Coelestis.AdvancedQuantum.AharonovBohmHalfIntegerChannels

/-!
# QA-11 · Regularity of the half-integer-order Aharonov–Bohm profile

At normalized flux `α = 1/2` every channel has order `ν = n + 1/2`, and
`AharonovBohmHalfIntegerChannels` shows that every radial solution bounded on `(0, 1]` is a
multiple of `r^{−1/2} S_n(kr)`, with `S_n = abRiccatiBessel n` the Riccati–Bessel function
`x j_n(x)`. This module proves that the profile itself is regular, for every `n`.

* **Bound at the origin.** `|S_n(x)| ≤ x^{n+1}` for every `x > 0` (DLMF 10.52.1 gives the
  leading term `j_n(z) ∼ z^n/(2n+1)!!`; this bound loses only the constant). Proof by induction:
  `|sin x| ≤ x`; the lowering identity `(x^{n+1} S_{n+1})' = x^{n+1} S_n` (from the raising
  recurrence `S_{n+1} = ((n+1)/x) S_n − S_n'` and `S_n'' = (n(n+1)/x² − 1) S_n`), the smooth
  extension of `x^{n+1} S_{n+1}` with value `0` at `x = 0`, and the mean value theorem on
  `[0, x]` give `x^{n+1} |S_{n+1}(x)| ≤ x · x^{2n+2}`.
* **Bounded profile.** `|r^{−1/2} S_n(kr)| ≤ k^{n+1}` on `(0, 1]` for `k > 0`.
* **Existence and uniqueness.** For `k > 0` the profile is twice differentiable on `r > 0`,
  solves the radial equation of order `n + 1/2`, is bounded on `(0, 1]` and is not identically
  zero; every solution with these properties is a real multiple of it.

Not covered: general flux, the free reference channels `J_{|m|}`, the operator domain and the
assembled planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Calculus of `S_n` on `x > 0`: its derivative, the Riccati–Bessel equation and the raising
recurrence, in terms of `deriv`. -/
theorem abRiccatiBessel_calculus (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (abRiccatiBessel n) (deriv (abRiccatiBessel n) y) y ∧
    HasDerivAt (deriv (abRiccatiBessel n))
      (((n : ℝ) * (n + 1) * y⁻¹ ^ 2 - 1) * abRiccatiBessel n y) y ∧
    abRiccatiBessel (n + 1) y =
      ((n : ℝ) + 1) * y⁻¹ * abRiccatiBessel n y - deriv (abRiccatiBessel n) y := by
  have h4 := ((hasDerivAt_abRB n 0 hy.ne').congr_of_eventuallyEq (f₁ := abRiccatiBessel n)
    (Eventually.of_forall fun w => (abRB_zero_phase n w).symm))
  have hD := (hasDerivAt_abRB1 n 0 hy.ne').congr_of_eventuallyEq
    (f₁ := deriv (abRiccatiBessel n)) (by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact ((hasDerivAt_abRB n 0 hz.ne').congr_of_eventuallyEq (f₁ := abRiccatiBessel n)
        (Eventually.of_forall fun w => (abRB_zero_phase n w).symm)).deriv)
  have h3 := abRB_succ n 0 hy.ne'
  rw [abRB_zero_phase, abRB_zero_phase, ← h4.deriv] at h3
  rw [abRB_ode 0 n y hy, abRB_zero_phase] at hD
  exact ⟨h4.differentiableAt.hasDerivAt, hD, h3⟩

/-- Lowering identity `(x^{n+1} S_{n+1})' = x^{n+1} S_n` on `x > 0`. -/
theorem hasDerivAt_pow_mul_abRiccatiBessel_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y ^ (n + 1) * abRiccatiBessel (n + 1) y)
      (x ^ (n + 1) * abRiccatiBessel n x) x := by
  obtain ⟨h1, h2, h3⟩ := abRiccatiBessel_calculus n hx
  have hinv := hasDerivAt_inv hx.ne'
  have hR := ((hinv.const_mul ((n : ℝ) + 1)).mul h1).sub h2
  have hT := hR.congr_of_eventuallyEq (f₁ := abRiccatiBessel (n + 1)) (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using (abRiccatiBessel_calculus n hy).2.2)
  refine ((hasDerivAt_pow (n + 1) x).mul hT).congr_deriv ?_
  rw [h3, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- **Bound at the origin.** `|S_n(x)| ≤ x^{n+1}` for every `x > 0`. -/
theorem abs_abRiccatiBessel_le (n : ℕ) : ∀ {x : ℝ}, 0 < x →
    |abRiccatiBessel n x| ≤ x ^ (n + 1) := by
  induction n with
  | zero =>
    intro x hx
    have h0 : abRiccatiBessel 0 x = Real.sin x := by
      simp [abRiccatiBessel, abRiccatiForm, abRiccatiCoeffs]
    rw [h0, zero_add, pow_one]
    exact Real.abs_sin_le_abs.trans (abs_of_pos hx).le
  | succ n ih =>
    intro x hx
    obtain ⟨F, hF, hFx, hF0⟩ := abRB_origin 0 (n + 1)
    simp only [Real.sin_zero, mul_zero] at hF0
    have hFx' : ∀ y, 0 < y → F y = y ^ (n + 1) * abRiccatiBessel (n + 1) y := fun y hy => by
      rw [hFx y hy, abRB_zero_phase]
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope F
      (fun y => y ^ (n + 1) * abRiccatiBessel n y) hx hF.continuous.continuousOn
      (fun y hy => (hasDerivAt_pow_mul_abRiccatiBessel_succ n hy.1).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hy.1] with z hz using hFx' z hz))
    rw [hF0, sub_zero, sub_zero, hFx' x hx] at hcd
    have hc0 : 0 < c := hc.1
    have hcx : c ≤ x := hc.2.le
    have hb := ih hc0
    have hxn : 0 < x ^ (n + 1) := pow_pos hx _
    have e : x ^ (n + 1) * abRiccatiBessel (n + 1) x =
        x * (c ^ (n + 1) * abRiccatiBessel n c) := by
      rw [hcd]; field_simp
    have hcp := pow_le_pow_left₀ hc0.le hcx (n + 1)
    have key : x ^ (n + 1) * |abRiccatiBessel (n + 1) x| ≤ x ^ (n + 1) * x ^ (n + 1 + 1) := by
      calc x ^ (n + 1) * |abRiccatiBessel (n + 1) x|
          = |x ^ (n + 1) * abRiccatiBessel (n + 1) x| := by rw [abs_mul, abs_of_pos hxn]
        _ = x * (c ^ (n + 1) * |abRiccatiBessel n c|) := by
            rw [e, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (pow_pos hc0 _)]
        _ ≤ x * (c ^ (n + 1) * c ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (pow_nonneg hc0.le _)) hx.le
        _ ≤ x * (x ^ (n + 1) * x ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcp hcp (pow_nonneg hc0.le _) (pow_nonneg hx.le _)) hx.le
        _ = x ^ (n + 1) * x ^ (n + 1 + 1) := by ring
    exact le_of_mul_le_mul_left key hxn

/-- The owed estimate of round 2: `|S_n(x)| ≤ C x^{n+1}` on `(0, 1]` (here `C = 1`). -/
theorem abRiccatiBessel_le_pow (n : ℕ) :
    ∃ C, ∀ x, 0 < x → x ≤ 1 → |abRiccatiBessel n x| ≤ C * x ^ (n + 1) :=
  ⟨1, fun x hx _ => by rw [one_mul]; exact abs_abRiccatiBessel_le n hx⟩

/-- **Bounded profile.** `|r^{−1/2} S_n(kr)| ≤ k^{n+1}` on `(0, 1]`. -/
theorem abRiccatiBessel_profile_bounded (n : ℕ) {k : ℝ} (hk : 0 < k) :
    ∃ C, ∀ r, 0 < r → r ≤ 1 → |r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)| ≤ C := by
  refine ⟨k ^ (n + 1), fun r hr hr1 => ?_⟩
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hpow : r ^ (-(1 / 2) : ℝ) = (Real.sqrt r)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
  have hb := abs_abRiccatiBessel_le n (mul_pos hk hr)
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hq1 : Real.sqrt r ≤ 1 := by nlinarith
  have hrn : r ^ (n + 1) ≤ Real.sqrt r := by
    calc r ^ (n + 1) = r ^ n * r := pow_succ _ _
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hr1) hr.le
      _ ≤ Real.sqrt r := by nlinarith
  rw [hpow, abs_mul, abs_inv, abs_of_pos hq, inv_mul_le_iff₀ hq]
  calc |abRiccatiBessel n (k * r)| ≤ (k * r) ^ (n + 1) := hb
    _ = k ^ (n + 1) * r ^ (n + 1) := mul_pow _ _ _
    _ ≤ k ^ (n + 1) * Real.sqrt r := mul_le_mul_of_nonneg_left hrn (pow_nonneg hk.le _)
    _ = Real.sqrt r * k ^ (n + 1) := mul_comm _ _

/-- `S_n` is smooth away from the origin. -/
theorem contDiffAt_abRiccatiBessel (n : ℕ) {m : WithTop ℕ∞} {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ m (abRiccatiBessel n) x := by
  have hpoly : ∀ P : Polynomial ℝ, ContDiffAt ℝ m (fun y : ℝ => P.eval y⁻¹) x := fun P => by
    have hP : ContDiff ℝ m (fun y : ℝ => P.eval y) := by
      simpa using P.contDiff_aeval (𝕜 := ℝ) m
    exact hP.contDiffAt.comp x (contDiffAt_inv ℝ hx)
  have hlin : ContDiffAt ℝ m (fun y : ℝ => y - (n : ℝ) * Real.pi / 2) x :=
    contDiffAt_id.sub contDiffAt_const
  unfold abRiccatiBessel abRiccatiForm
  exact ((hpoly _).mul (Real.contDiff_sin.contDiffAt.comp x hlin)).add
    ((hpoly _).mul (Real.contDiff_cos.contDiffAt.comp x hlin))

/-- `S_n` is not identically zero on `x > 0` (its large-`x` phase is `sin(x − nπ/2)`). -/
theorem abRiccatiBessel_exists_ne_zero (n : ℕ) : ∃ x, 0 < x ∧ abRiccatiBessel n x ≠ 0 := by
  obtain ⟨K, hK⟩ := abRB_asymp n 0
  obtain ⟨j, hj⟩ := exists_nat_ge (2 * |K| + 1)
  have hpi := Real.pi_gt_three
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set x := (n : ℝ) * Real.pi / 2 + Real.pi / 2 + j * (2 * Real.pi) with hxdef
  have hx1 : 2 * |K| + 1 ≤ x := by
    nlinarith [mul_nonneg hj0 (by linarith : (0 : ℝ) ≤ 2 * Real.pi - 1),
      mul_nonneg hn Real.pi_pos.le]
  have hK0 := abs_nonneg K
  have hx0 : 0 < x := by linarith
  have hs : Real.sin (x - (n : ℝ) * Real.pi / 2 + 0) = 1 := by
    rw [show x - (n : ℝ) * Real.pi / 2 + 0 = Real.pi / 2 + j * (2 * Real.pi) by rw [hxdef]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have h := hK x (by linarith)
  rw [abRB_zero_phase, hs] at h
  refine ⟨x, hx0, fun h0 => ?_⟩
  rw [h0, zero_sub, abs_neg, abs_one] at h
  have : K / x < 1 := by rw [div_lt_one hx0]; linarith [le_abs_self K]
  linarith

/-- **Regular solution of every half-integer channel: existence and uniqueness.** For
`ν = n + 1/2` and `k > 0`, the profile `φ(r) = r^{−1/2} S_n(kr)` is twice differentiable on
`r > 0`, solves the radial equation, is bounded on `(0, 1]` and is not identically zero; every
solution with these properties is a real multiple of `φ`. -/
theorem ab_half_integer_regular_exists_unique (n : ℕ) (k : ℝ) (hk : 0 < k) :
    ((∀ r, 0 < r → DifferentiableAt ℝ
        (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x)) r) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ
        (deriv (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x))) r) ∧
      (∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2)
        (fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x)) r =
          k ^ 2 * r ^ 2 * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r))) ∧
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)| ≤ C) ∧
      (∃ r, 0 < r ∧ r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r) ≠ 0)) ∧
    ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ((n : ℝ) + 1 / 2) f r = k ^ 2 * r ^ 2 * f r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) →
      ∃ a : ℝ, ∀ r, 0 < r → f r = a * (r ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * r)) := by
  set φ : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * abRiccatiBessel n (k * x) with hφ
  have hC : ContDiffOn ℝ 2 φ (Ioi 0) := fun x hx => by
    have hx0 : x ≠ 0 := ne_of_gt hx
    exact ((Real.contDiffAt_rpow_const_of_ne hx0).mul
      ((contDiffAt_abRiccatiBessel n (mul_pos hk hx).ne').comp x
        (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) := hC.deriv_of_isOpen isOpen_Ioi (by norm_num)
  obtain ⟨x, hx0, hxS⟩ := abRiccatiBessel_exists_ne_zero n
  refine ⟨⟨fun r hr => ?_, fun r hr => ?_, fun r hr => abRiccatiBessel_radial n hk hr,
    abRiccatiBessel_profile_bounded n hk, ⟨x / k, div_pos hx0 hk, ?_⟩⟩,
    fun f h1 h2 h3 h4 => ab_half_integer_regular_unique n k hk f h1 h2 h3 h4⟩
  · exact (hC.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  · exact (hD.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  · rw [mul_div_cancel₀ x hk.ne']
    exact mul_ne_zero (Real.rpow_pos_of_pos (div_pos hx0 hk) _).ne' hxS

end Coelestis.AdvancedQuantum
