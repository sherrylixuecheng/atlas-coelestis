import Mathlib

/-!
# Bjerrum ion-pair association constant: strong-association asymptotic

Gap of EC-13 (Bjerrum ion-pair association constant), proof-queue row 687. The parent entry
imports only the threshold limit (`a → (L/2)⁻`) of the stoodfast spec. This module defines the
association constant from the Boltzmann pair integral and proves its strong-association
asymptotic.

**Setting.** Two oppositely charged ions in a dielectric continuum. Their dimensionless
Coulomb energy at separation `r` is `−L/r`, where `L = |z₁z₂| e²/(4π ε₀ ε_r k_B T) > 0` is
the charge product times the Bjerrum length. The ions have contact distance `a > 0`, and
`N_A` is the Avogadro constant (any positive scale factor). Bjerrum counts a pair as
associated when `a ≤ r ≤ q` with cutoff `q = L/2`, the minimum of the radial weight (EC-27).
The association constant used here is the definition

  `K_A = 4π N_A ∫_a^{L/2} r² exp(L/r) dr`   (`bjerrumAssociationConstant N_A L a`),

the Boltzmann pair-distribution integral over associated separations. For `a ≥ L/2` the
interval integral is oriented, so it vanishes at `a = L/2` and is negative beyond; Bjerrum's
theory concerns `a < L/2`. The substitution `y = L/r` turns it into the stoodfast form
`4π N_A L³ ∫₂^{L/a} e^y/y⁴ dy`; that change of variables is not proved here.

**Results.**

* `bjerrum_pair_integral_lower`: for `2a ≤ L`,
  `(a⁴ e^{L/a} − (L/2)⁴ e²)/L ≤ ∫_a^{L/2} r² e^{L/r} dr`.
* `bjerrum_pair_integral_upper`: for `10a ≤ L`,
  `∫_a^{L/2} r² e^{L/r} dr ≤ (a⁴/L + 8a⁵/L²) e^{L/a} + L³ e¹⁰/10`.
* `bjerrum_strong_association`: for fixed `a > 0` and `N_A > 0`,
  `K_A / (4π N_A a⁴ e^{L/a}/L) → 1` as `L → ∞`.

Divided by the leading term, the two bounds read
`1 − (e²/16) t⁴ e^{−t} ≤ ratio ≤ 1 + 8/t + (e¹⁰/10) t⁴ e^{−t}` with `t = L/a`. They depend
only on `t`, so the limit is the strong-association limit `L/a → ∞`. Holding `a` fixed loses
no generality, and the explicit bounds give the rate.

**Version.** Bjerrum's sharp-cutoff pair model with the cutoff at `L/2`. The limit variable
is `L` with `a` fixed. This is equivalent to `t = L/a → ∞`.

**Proof sketch.** `H(r) = −(r⁴/L) e^{L/r}` has `H' = (r² − 4r³/L) e^{L/r} ≤ r² e^{L/r}`.
This gives the lower bound by the fundamental theorem of calculus. On `[a, L/10]`,
`F(r) = −(r⁴/L + 8r⁵/L²) e^{L/r}` has `F' = (r² + 4r³(L − 10r)/L²) e^{L/r} ≥ r² e^{L/r}`
and `F ≤ 0`. On `[L/10, L/2]` the integrand is at most `(L/2)² e¹⁰`. Then
`t⁴ e^{−t} → 0` and `8a/L → 0`, so the squeeze theorem gives the limit.

**Not covered.** The derivation of the Boltzmann pair integral from statistical mechanics,
the identification `q = L/2` (EC-27 proves the radial-weight minimum), the change of
variables to the stoodfast `y`-integral, ion-pair equilibria in finite concentration,
conductance data, and higher-order terms of the asymptotic expansion.

Written by Claude Opus 5.5 (medium effort), 2026-12-19. Catalogue id: EC-30 (extension of EC-13).
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Real Filter Topology Set MeasureTheory

/-- Bjerrum association constant from the Boltzmann pair integral:
`K_A = 4π N_A ∫_a^{L/2} r² exp(L/r) dr` (dimensionless Coulomb energy `−L/r`, contact
distance `a`, cutoff `L/2`). -/
noncomputable def bjerrumAssociationConstant (N_A L a : ℝ) : ℝ :=
  4 * π * N_A * ∫ r in a..L / 2, r ^ 2 * exp (L / r)

/-! ## Proof-only helpers -/

private lemma contOn_mul_exp {P : ℝ → ℝ} (hP : Continuous P) {L a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : ContinuousOn (fun r => P r * exp (L / r)) (uIcc a b) := by
  intro x hx
  rw [uIcc_of_le hab] at hx
  have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
  exact (hP.continuousAt.mul
    (continuousAt_const.div continuousAt_id hx0).rexp).continuousWithinAt

private lemma hasDerivAt_mul_exp {P : ℝ → ℝ} {P' L x : ℝ} (hx : x ≠ 0)
    (hP : HasDerivAt P P' x) :
    HasDerivAt (fun r => P r * exp (L / r))
      (P' * exp (L / x) - P x * exp (L / x) * L / x ^ 2) x := by
  have hq : HasDerivAt (fun r => L / r) (-L / x ^ 2) x := by
    have h := (hasDerivAt_inv hx).const_mul L
    have hfun : (fun r : ℝ => L / r) = fun y => L * y⁻¹ := by
      funext r
      rw [div_eq_mul_inv]
    rw [hfun]
    exact h.congr_deriv (by ring)
  exact (hP.mul hq.exp).congr_deriv (by ring)

private lemma ratio_eq {N_A a L : ℝ} (hN : 0 < N_A) (ha : 0 < a) (hL : 0 < L) :
    bjerrumAssociationConstant N_A L a / (4 * π * N_A * a ^ 4 * exp (L / a) / L) =
      (∫ r in a..L / 2, r ^ 2 * exp (L / r)) * L / (a ^ 4 * exp (L / a)) := by
  unfold bjerrumAssociationConstant
  have hpi := pi_pos
  have hE := exp_pos (L / a)
  first
    | (field_simp; ring1)
    | field_simp

/-- Lower bound on the Bjerrum pair integral. -/
theorem bjerrum_pair_integral_lower {L a : ℝ} (ha : 0 < a) (hL : 2 * a ≤ L) :
    (a ^ 4 * exp (L / a) - (L / 2) ^ 4 * exp 2) / L ≤ ∫ r in a..L / 2, r ^ 2 * exp (L / r) := by
  have hL0 : 0 < L := by linarith
  have hab : a ≤ L / 2 := by linarith
  have hderiv : ∀ x ∈ uIcc a (L / 2), HasDerivAt (fun r => -(r ^ 4 / L) * exp (L / r))
      ((x ^ 2 - 4 * x ^ 3 / L) * exp (L / x)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have h := hasDerivAt_mul_exp (L := L) hx0.ne' ((hasDerivAt_pow 4 x).div_const L).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub]
    first
      | (field_simp; ring1)
      | field_simp
  have hint : IntervalIntegrable (fun x => (x ^ 2 - 4 * x ^ 3 / L) * exp (L / x)) volume a
      (L / 2) :=
    (contOn_mul_exp (P := fun x => x ^ 2 - 4 * x ^ 3 / L) (by fun_prop) ha hab).intervalIntegrable
  have hfint : IntervalIntegrable (fun x => x ^ 2 * exp (L / x)) volume a (L / 2) :=
    (contOn_mul_exp (P := fun x => x ^ 2) (by fun_prop) ha hab).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmono : ∫ x in a..L / 2, (x ^ 2 - 4 * x ^ 3 / L) * exp (L / x) ≤
      ∫ x in a..L / 2, x ^ 2 * exp (L / x) := by
    apply intervalIntegral.integral_mono_on hab hint hfint
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hpos : 0 ≤ 4 * x ^ 3 / L * exp (L / x) := by positivity
    have hexp : (x ^ 2 - 4 * x ^ 3 / L) * exp (L / x) =
        x ^ 2 * exp (L / x) - 4 * x ^ 3 / L * exp (L / x) := by ring
    linarith
  have h2 : L / (L / 2) = 2 := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hL0.ne']
  rw [hFTC, h2] at hmono
  calc (a ^ 4 * exp (L / a) - (L / 2) ^ 4 * exp 2) / L
      = -((L / 2) ^ 4 / L) * exp 2 - -(a ^ 4 / L) * exp (L / a) := by ring
    _ ≤ _ := hmono

/-- Upper bound on the Bjerrum pair integral when `L ≥ 10a`. -/
theorem bjerrum_pair_integral_upper {L a : ℝ} (ha : 0 < a) (hL : 10 * a ≤ L) :
    ∫ r in a..L / 2, r ^ 2 * exp (L / r) ≤
      (a ^ 4 / L + 8 * a ^ 5 / L ^ 2) * exp (L / a) + L ^ 3 * exp 10 / 10 := by
  have hL0 : 0 < L := by linarith
  have ham : a ≤ L / 10 := by linarith
  have hmb : L / 10 ≤ L / 2 := by linarith
  have hm0 : 0 < L / 10 := by positivity
  have hf1 : IntervalIntegrable (fun x => x ^ 2 * exp (L / x)) volume a (L / 10) :=
    (contOn_mul_exp (P := fun x => x ^ 2) (by fun_prop) ha ham).intervalIntegrable
  have hf2 : IntervalIntegrable (fun x => x ^ 2 * exp (L / x)) volume (L / 10) (L / 2) :=
    (contOn_mul_exp (P := fun x => x ^ 2) (by fun_prop) hm0 hmb).intervalIntegrable
  -- `[a, L/10]`: comparison with the derivative of `F`.
  have hderiv : ∀ x ∈ uIcc a (L / 10),
      HasDerivAt (fun r => -(r ^ 4 / L + 8 * r ^ 5 / L ^ 2) * exp (L / r))
        ((x ^ 2 + 4 * x ^ 3 / L ^ 2 * (L - 10 * x)) * exp (L / x)) x := by
    intro x hx
    rw [uIcc_of_le ham] at hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have h := hasDerivAt_mul_exp (L := L) hx0.ne'
      (((hasDerivAt_pow 4 x).div_const L).add
        (((hasDerivAt_pow 5 x).const_mul 8).div_const (L ^ 2))).neg
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply, Nat.cast_ofNat, Nat.reduceSub]
    first
      | (field_simp; ring1)
      | field_simp
  have hint : IntervalIntegrable
      (fun x => (x ^ 2 + 4 * x ^ 3 / L ^ 2 * (L - 10 * x)) * exp (L / x)) volume a (L / 10) :=
    (contOn_mul_exp (P := fun x => x ^ 2 + 4 * x ^ 3 / L ^ 2 * (L - 10 * x)) (by fun_prop)
      ha ham).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h1 : ∫ x in a..L / 10, x ^ 2 * exp (L / x) ≤
      (a ^ 4 / L + 8 * a ^ 5 / L ^ 2) * exp (L / a) := by
    have hmono : ∫ x in a..L / 10, x ^ 2 * exp (L / x) ≤
        ∫ x in a..L / 10, (x ^ 2 + 4 * x ^ 3 / L ^ 2 * (L - 10 * x)) * exp (L / x) := by
      apply intervalIntegral.integral_mono_on ham hf1 hint
      intro x hx
      have hx0 : 0 < x := ha.trans_le hx.1
      have hx10 : 0 ≤ L - 10 * x := by linarith [hx.2]
      have hpos : 0 ≤ 4 * x ^ 3 / L ^ 2 * (L - 10 * x) * exp (L / x) :=
        mul_nonneg (mul_nonneg (by positivity) hx10) (exp_pos _).le
      have hexp : (x ^ 2 + 4 * x ^ 3 / L ^ 2 * (L - 10 * x)) * exp (L / x) =
          x ^ 2 * exp (L / x) + 4 * x ^ 3 / L ^ 2 * (L - 10 * x) * exp (L / x) := by ring
      linarith
    rw [hFTC] at hmono
    have hend : 0 ≤ ((L / 10) ^ 4 / L + 8 * (L / 10) ^ 5 / L ^ 2) * exp (L / (L / 10)) := by
      positivity
    linarith
  -- `[L/10, L/2]`: the integrand is at most `(L/2)² e¹⁰`.
  have h2 : ∫ x in L / 10..L / 2, x ^ 2 * exp (L / x) ≤ L ^ 3 * exp 10 / 10 := by
    have hmono : ∫ x in L / 10..L / 2, x ^ 2 * exp (L / x) ≤
        ∫ x in L / 10..L / 2, (L / 2) ^ 2 * exp 10 := by
      apply intervalIntegral.integral_mono_on hmb hf2 intervalIntegrable_const
      intro x hx
      have hx0 : 0 < x := hm0.trans_le hx.1
      have hsq : x ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
      have hexp : exp (L / x) ≤ exp 10 := by
        apply exp_le_exp.mpr
        rw [div_le_iff₀ hx0]
        linarith [hx.1]
      exact mul_le_mul hsq hexp (exp_pos _).le (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have heq : (L / 2 - L / 10) * ((L / 2) ^ 2 * exp 10) = L ^ 3 * exp 10 / 10 := by ring
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2]
  linarith

/-- **Strong-association asymptotic.** `K_A ~ 4π N_A a⁴ e^{L/a}/L` as `L/a → ∞`
(here `L → ∞` with `a` fixed). -/
theorem bjerrum_strong_association {N_A a : ℝ} (hN : 0 < N_A) (ha : 0 < a) :
    Tendsto (fun L => bjerrumAssociationConstant N_A L a /
      (4 * π * N_A * a ^ 4 * exp (L / a) / L)) atTop (𝓝 1) := by
  have hg : Tendsto (fun L => (L / a) ^ 4 * exp (-(L / a))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (tendsto_id.atTop_div_const ha)
  have h8 : Tendsto (fun L : ℝ => 8 * a / L) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds tendsto_id
  have hlo : Tendsto (fun L => 1 - exp 2 / 16 * ((L / a) ^ 4 * exp (-(L / a)))) atTop
      (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hg.const_mul (exp 2 / 16))
    rw [mul_zero, sub_zero] at h
    exact h
  have hhi : Tendsto (fun L => 1 + 8 * a / L + exp 10 / 10 * ((L / a) ^ 4 * exp (-(L / a))))
      atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).add h8).add (hg.const_mul (exp 10 / 10))
    rw [add_zero, mul_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (10 * a)] with L hL
    have hL0 : 0 < L := by linarith
    have hlow := bjerrum_pair_integral_lower ha (by linarith : 2 * a ≤ L)
    rw [ratio_eq hN ha hL0, le_div_iff₀ (by positivity)]
    have hkey : (1 - exp 2 / 16 * ((L / a) ^ 4 * exp (-(L / a)))) * (a ^ 4 * exp (L / a)) =
        (a ^ 4 * exp (L / a) - (L / 2) ^ 4 * exp 2) / L * L := by
      rw [Real.exp_neg]
      have hE := exp_pos (L / a)
      field_simp
      ring1
    rw [hkey]
    exact mul_le_mul_of_nonneg_right hlow hL0.le
  · filter_upwards [eventually_ge_atTop (10 * a)] with L hL
    have hL0 : 0 < L := by linarith
    have hup := bjerrum_pair_integral_upper ha hL
    rw [ratio_eq hN ha hL0, div_le_iff₀ (by positivity)]
    have hkey : (1 + 8 * a / L + exp 10 / 10 * ((L / a) ^ 4 * exp (-(L / a)))) *
        (a ^ 4 * exp (L / a)) =
        ((a ^ 4 / L + 8 * a ^ 5 / L ^ 2) * exp (L / a) + L ^ 3 * exp 10 / 10) * L := by
      rw [Real.exp_neg]
      have hE := exp_pos (L / a)
      field_simp
    rw [hkey]
    exact mul_le_mul_of_nonneg_right hup hL0.le

end Coelestis.Electrochemistry
