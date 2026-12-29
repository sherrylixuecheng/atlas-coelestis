import Coelestis.ContinuumMechanics.RayleighCentrifugalCriterion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false

/-!
# Tests for Rayleigh's circulation criterion

Known answer: for solid-body rotation `Ω ≡ ω`, `(r²Ω)² = ω² r⁴`, so the discriminant is
`Φ = r⁻³ · 4ω² r³ = 4ω²` (the square of the epicyclic frequency `κ² = 4ω²`), and Rayleigh's
condition holds.

Non-vacuity of `rayleigh_centrifugal_stable` with a nonzero mode. On the annulus `[1, 2]` take
`k = 1`, `σ² = −1` (a neutral oscillation) and the amplitude
`v(r) = sin(π(r² − 1)/3) / r`, which vanishes at both walls and is positive in between.
With `u = r v = w(r²)`, `w(t) = sin(π(t − 1)/3)`, one has `D D_* v = 4 r w''(r²) = −(4π²/9) r² v`.
The mode equation then holds with `Φ(r) = 1 + (4π²/9) r²`, which is the Rayleigh discriminant of
the differentially rotating flow `Ω(r) = √(1/4 + (2π²/27) r²)`, since
`(r²Ω)² = r⁴/4 + (2π²/27) r⁶` increases outward. Every hypothesis, including
`hNontrivial : ∫ r v² ≠ 0`, holds together, and the theorem returns `σ² ≤ 0` as it must.

Consistency: with the same flow the zero amplitude satisfies the hypotheses of
`rayleigh_growing_mode_trivial` for a positive `σ² = 1`.
-/

namespace Coelestis.ContinuumMechanics.Test.RayleighCentrifugalCriterion

open Set Coelestis.ContinuumMechanics

private lemma deriv_solidBody (ω r : ℝ) :
    deriv (fun s : ℝ => (s ^ 2 * ω) ^ 2) r = 4 * ω ^ 2 * r ^ 3 := by
  have hf : (fun s : ℝ => (s ^ 2 * ω) ^ 2) = fun s => ω ^ 2 * s ^ 4 := by
    funext s
    ring
  rw [hf, ((hasDerivAt_pow 4 r).const_mul (ω ^ 2)).deriv]
  norm_num <;> ring

/-- Known answer: solid-body rotation has `Φ = 4ω²`. -/
example (ω r : ℝ) (hr : r ≠ 0) : rayleighDiscriminant (fun _ => ω) r = 4 * ω ^ 2 := by
  unfold rayleighDiscriminant
  rw [deriv_solidBody, mul_div_assoc, div_self (pow_ne_zero 3 hr), mul_one]

/-! ## A nonzero neutral mode in a differentially rotating flow -/

/-- Phase `θ(r) = π(r² − 1)/3`, running from `0` at `r = 1` to `π` at `r = 2`. -/
private noncomputable def θ (r : ℝ) : ℝ := Real.pi * (r ^ 2 - 1) / 3

/-- Angular velocity `Ω(r) = √(1/4 + (2π²/27) r²)`. -/
private noncomputable def Ωw (s : ℝ) : ℝ := Real.sqrt (1 / 4 + 2 * Real.pi ^ 2 / 27 * s ^ 2)

/-- Radial-velocity amplitude `v(r) = sin θ(r) / r`. -/
private noncomputable def vw (r : ℝ) : ℝ := Real.sin (θ r) / r

private noncomputable def vw' (r : ℝ) : ℝ :=
  2 * Real.pi / 3 * Real.cos (θ r) - Real.sin (θ r) / r ^ 2

private noncomputable def vw'' (r : ℝ) : ℝ :=
  -(4 * Real.pi ^ 2 * r / 9) * Real.sin (θ r) - 2 * Real.pi / 3 * Real.cos (θ r) / r +
    2 * Real.sin (θ r) / r ^ 3

private lemma hasDerivAt_θ (r : ℝ) : HasDerivAt θ (2 * Real.pi * r / 3) r := by
  have h := (((hasDerivAt_pow 2 r).sub_const 1).const_mul Real.pi).div_const 3
  refine h.congr_deriv ?_
  push_cast
  ring

private lemma hasDerivAt_vw (r : ℝ) (hr : r ≠ 0) : HasDerivAt vw (vw' r) r := by
  have h := ((hasDerivAt_θ r).sin).div (hasDerivAt_id r) hr
  refine h.congr_deriv ?_
  simp only [vw', id]
  field_simp

private lemma hasDerivAt_vw' (r : ℝ) (hr : r ≠ 0) : HasDerivAt vw' (vw'' r) r := by
  have h := (((hasDerivAt_θ r).cos).const_mul (2 * Real.pi / 3)).sub
    (((hasDerivAt_θ r).sin).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr))
  refine h.congr_deriv ?_
  simp only [vw'']
  push_cast
  field_simp
  ring

private lemma circulation_sq_eq :
    (fun s : ℝ => (s ^ 2 * Ωw s) ^ 2) = fun s => s ^ 4 / 4 + 2 * Real.pi ^ 2 / 27 * s ^ 6 := by
  funext s
  have hNonneg : 0 ≤ 1 / 4 + 2 * Real.pi ^ 2 / 27 * s ^ 2 := by positivity
  rw [mul_pow, Ωw, Real.sq_sqrt hNonneg]
  ring

private lemma deriv_circulation_sq (r : ℝ) :
    deriv (fun s : ℝ => (s ^ 2 * Ωw s) ^ 2) r = r ^ 3 + 4 * Real.pi ^ 2 / 9 * r ^ 5 := by
  rw [circulation_sq_eq]
  have h : HasDerivAt (fun s : ℝ => s ^ 4 / 4 + 2 * Real.pi ^ 2 / 27 * s ^ 6) _ r :=
    ((hasDerivAt_pow 4 r).div_const 4).add ((hasDerivAt_pow 6 r).const_mul
      (2 * Real.pi ^ 2 / 27))
  rw [h.deriv]
  push_cast
  ring

/-- Known answer: the flow `Ωw` has discriminant `Φ(r) = 1 + (4π²/9) r²`. -/
private lemma discriminant_Ωw (r : ℝ) (hr : r ≠ 0) :
    rayleighDiscriminant Ωw r = 1 + 4 * Real.pi ^ 2 / 9 * r ^ 2 := by
  unfold rayleighDiscriminant
  rw [deriv_circulation_sq]
  field_simp

private lemma mode_equation (r : ℝ) (hr : r ≠ 0) :
    vw'' r + vw' r / r - vw r / r ^ 2 - (1 : ℝ) ^ 2 * vw r =
      (1 : ℝ) ^ 2 / (-1) * rayleighDiscriminant Ωw r * vw r := by
  rw [discriminant_Ωw r hr]
  simp only [vw, vw', vw'']
  field_simp
  ring

private lemma vw''_continuousOn : ContinuousOn vw'' (Icc 1 2) := by
  refine continuousOn_of_forall_continuousAt fun r hr => ?_
  have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr.1).ne'
  have hθ : Continuous θ := by unfold θ; fun_prop
  have hs : Continuous fun x => Real.sin (θ x) := Real.continuous_sin.comp hθ
  have hc : Continuous fun x => Real.cos (θ x) := Real.continuous_cos.comp hθ
  have h3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr0
  unfold vw''
  fun_prop (disch := first | assumption | norm_num)

/-- The mode is nonzero: `∫₁² r v² dr > 0`, since `sin θ > 0` on the open gap. -/
private lemma vw_weighted_norm_pos : 0 < ∫ r in (1 : ℝ)..2, r * vw r ^ 2 := by
  have hθ : Continuous θ := by unfold θ; fun_prop
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ one_lt_two
  · apply ContinuousOn.intervalIntegrable
    refine continuousOn_of_forall_continuousAt fun r hr => ?_
    rw [uIcc_of_le one_le_two] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le one_pos hr.1).ne'
    have hs : Continuous fun x => Real.sin (θ x) := Real.continuous_sin.comp hθ
    unfold vw
    fun_prop (disch := assumption)
  · intro r hr
    have hr0 : 0 < r := lt_trans one_pos hr.1
    have hSin : 0 < Real.sin (θ r) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · unfold θ
        have : 1 < r ^ 2 := by nlinarith [hr.1]
        have : 0 < r ^ 2 - 1 := by linarith
        positivity
      · unfold θ
        have : r ^ 2 < 4 := by nlinarith [hr.2]
        nlinarith [Real.pi_pos]
    unfold vw
    positivity

/-- Non-vacuity of `rayleigh_centrifugal_stable`: all hypotheses, including `hNontrivial`, hold
together for the nonzero mode `v = sin θ / r` of the flow `Ωw` with `k = 1`, `σ² = −1`. -/
example : (-1 : ℝ) ≤ 0 :=
  rayleigh_centrifugal_stable 1 2 1 (-1) vw vw' vw'' Ωw
    one_pos one_le_two
    (fun r hr => hasDerivAt_vw r (lt_of_lt_of_le one_pos hr.1).ne')
    (fun r hr => hasDerivAt_vw' r (lt_of_lt_of_le one_pos hr.1).ne')
    vw''_continuousOn
    (by simp [vw, θ])
    (by
      have : θ 2 = Real.pi := by unfold θ; ring
      simp [vw, this])
    one_ne_zero
    (fun r hr => mode_equation r (lt_of_lt_of_le one_pos hr.1).ne')
    (fun r hr => by
      rw [deriv_circulation_sq]
      have : 0 ≤ r := le_trans zero_le_one hr.1
      positivity)
    vw_weighted_norm_pos.ne'

/-- Consistency of `rayleigh_growing_mode_trivial`: the zero amplitude with `σ² = 1`. -/
example : ∫ r in (1 : ℝ)..2, r * (fun _ : ℝ => (0 : ℝ)) r ^ 2 = 0 :=
  rayleigh_growing_mode_trivial 1 2 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    one_pos one_le_two
    (fun r _ => hasDerivAt_const r (0 : ℝ)) (fun r _ => hasDerivAt_const r (0 : ℝ))
    continuousOn_const rfl rfl one_ne_zero
    (fun r _ => by simp)
    (fun r hr => by
      show 0 ≤ deriv (fun s : ℝ => (s ^ 2 * 1) ^ 2) r
      rw [deriv_solidBody]
      have : 0 ≤ r := le_trans zero_le_one hr.1
      exact mul_nonneg (by norm_num) (pow_nonneg this 3))
    one_pos

-- ==== appended: R-FL61-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## The same mode as a solution of the linearized Euler equations

With `k = 1`, `σ² = −1`, time factors `T = cos`, `S = sin` (so `T' = −S`, `S' = T`) and
`t₀ = 1/2`, the fields `u_r = cos t cos z v(r)`, `u_θ = sin t cos z v_θ(r)`,
`u_z = cos t sin z w(r)`, `p = sin t cos z P(r)` with `v_θ = −Z v`, `Z = r⁻¹ d(r²Ω)/dr`,
`w = −(2π/3) cos θ`, `P = (2π/3) cos θ` solve the four linearized axisymmetric Euler equations
about `Ωw` on the open gap. Known answer: `2 Ωw Z = 1 + (4π²/9) r²`, the discriminant above. -/

private lemma Ωw_differentiableAt (r : ℝ) : DifferentiableAt ℝ Ωw r := by
  have hpos : 0 < 1 / 4 + 2 * Real.pi ^ 2 / 27 * r ^ 2 := by positivity
  exact (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => 1 / 4 + 2 * Real.pi ^ 2 / 27 * s ^ 2)
    r).sqrt hpos.ne'

/-- Known answer: `2 Ωw Z = Φ = 1 + (4π²/9) r²` for the vorticity `Z = r⁻¹ d(r²Ωw)/dr`. -/
private lemma two_Ωw_vorticity (r : ℝ) (hr : r ≠ 0) :
    2 * Ωw r * (deriv (fun s => s ^ 2 * Ωw s) r / r) = 1 + 4 * Real.pi ^ 2 / 9 * r ^ 2 := by
  have hq : DifferentiableAt ℝ (fun s => s ^ 2 * Ωw s) r :=
    (differentiableAt_pow 2).mul (Ωw_differentiableAt r)
  have hd : deriv (fun s => (s ^ 2 * Ωw s) ^ 2) r =
      2 * (r ^ 2 * Ωw r) * deriv (fun s => s ^ 2 * Ωw s) r := by
    simpa [pow_one] using (hq.hasDerivAt.fun_pow 2).deriv
  rw [deriv_circulation_sq] at hd
  have h2 : 2 * Ωw r * deriv (fun s => s ^ 2 * Ωw s) r = r * (1 + 4 * Real.pi ^ 2 / 9 * r ^ 2) := by
    have h0 : r ^ 2 * (2 * Ωw r * deriv (fun s => s ^ 2 * Ωw s) r -
        r * (1 + 4 * Real.pi ^ 2 / 9 * r ^ 2)) = 0 := by
      linear_combination -hd
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero 2 hr)
    · linarith
  calc 2 * Ωw r * (deriv (fun s => s ^ 2 * Ωw s) r / r)
      = 2 * Ωw r * deriv (fun s => s ^ 2 * Ωw s) r / r := by ring
    _ = r * (1 + 4 * Real.pi ^ 2 / 9 * r ^ 2) / r := by rw [h2]
    _ = 1 + 4 * Real.pi ^ 2 / 9 * r ^ 2 := by field_simp

/-- Basic vorticity `Z(r) = r⁻¹ d(r²Ωw)/dr`. -/
private noncomputable def Zw (r : ℝ) : ℝ := deriv (fun s => s ^ 2 * Ωw s) r / r

private noncomputable def vθw (r : ℝ) : ℝ := -(Zw r) * vw r

private noncomputable def ww (r : ℝ) : ℝ := -(2 * Real.pi / 3 * Real.cos (θ r))

private noncomputable def Pw (r : ℝ) : ℝ := 2 * Real.pi / 3 * Real.cos (θ r)

private lemma deriv_Pw (r : ℝ) :
    deriv Pw r = -(4 * Real.pi ^ 2 * r / 9) * Real.sin (θ r) := by
  have h := ((hasDerivAt_θ r).cos).const_mul (2 * Real.pi / 3)
  rw [show Pw = fun s => 2 * Real.pi / 3 * Real.cos (θ s) from rfl, h.deriv]
  ring

private lemma t₀_cos : Real.cos (1 / 2) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩).ne'

private lemma t₀_sin : Real.sin (1 / 2) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi one_half_pos (by linarith [Real.two_le_pi])).ne'

private noncomputable def urW (t r z : ℝ) : ℝ := Real.cos t * Real.cos (1 * z) * vw r
private noncomputable def uθW (t r z : ℝ) : ℝ := Real.sin t * Real.cos (1 * z) * vθw r
private noncomputable def uzW (t r z : ℝ) : ℝ := Real.cos t * Real.sin (1 * z) * ww r
private noncomputable def pW (t r z : ℝ) : ℝ := Real.sin t * Real.cos (1 * z) * Pw r

private lemma radialW : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s => urW s r z) t - 2 * Ωw r * uθW t r z = -deriv (fun s => pW t s z) r := by
  intro t z r hr
  have hr0 : r ≠ 0 := (lt_trans one_pos hr.1).ne'
  have h1 : HasDerivAt (fun s => urW s r z) (-Real.sin t * Real.cos (1 * z) * vw r) t :=
    ((Real.hasDerivAt_cos t).mul_const _).mul_const _
  have e : (fun s => pW t s z) = fun s => (Real.sin t * Real.cos (1 * z)) * Pw s := rfl
  rw [h1.deriv, e, deriv_const_mul_field, deriv_Pw]
  have hZ : 2 * Ωw r * Zw r = 1 + 4 * Real.pi ^ 2 / 9 * r ^ 2 := two_Ωw_vorticity r hr0
  have e2 : 2 * Ωw r * uθW t r z =
      -(Real.sin t * Real.cos (1 * z) * vw r) * (2 * Ωw r * Zw r) := by
    simp only [uθW, vθw]; ring
  rw [e2, hZ]
  simp only [vw]
  field_simp
  ring

private lemma azimuthalW : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s => uθW s r z) t + deriv (fun s => s ^ 2 * Ωw s) r / r * urW t r z = 0 := by
  intro t z r _
  have h1 : HasDerivAt (fun s => uθW s r z) (Real.cos t * Real.cos (1 * z) * vθw r) t :=
    ((Real.hasDerivAt_sin t).mul_const _).mul_const _
  rw [h1.deriv]
  simp only [urW, vθw, Zw]
  ring

private lemma axialW : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s => uzW s r z) t = -deriv (fun s => pW t r s) z := by
  intro t z r _
  have h1 : HasDerivAt (fun s => uzW s r z) (-Real.sin t * Real.sin (1 * z) * ww r) t :=
    ((Real.hasDerivAt_cos t).mul_const _).mul_const _
  have h2 : HasDerivAt (fun s => pW t r s) (Real.sin t * (-Real.sin (1 * z) * (1 * 1)) * Pw r) z :=
    ((((hasDerivAt_id' (x := z)).const_mul 1).cos).const_mul _).mul_const _
  rw [h1.deriv, h2.deriv]
  simp only [ww, Pw]
  ring

private lemma continuityW : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s => s * urW t s z) r / r + deriv (fun s => uzW t r s) z = 0 := by
  intro t z r hr
  have hr0 : r ≠ 0 := (lt_trans one_pos hr.1).ne'
  have h1 : HasDerivAt (fun s => s * urW t s z)
      (1 * (Real.cos t * Real.cos (1 * z) * vw r) + r * (Real.cos t * Real.cos (1 * z) * vw' r)) r :=
    (hasDerivAt_id' (x := r)).fun_mul ((hasDerivAt_vw r hr0).const_mul _)
  have h2 : HasDerivAt (fun s => uzW t r s) (Real.cos t * (Real.cos (1 * z) * (1 * 1)) * ww r) z :=
    ((((hasDerivAt_id' (x := z)).const_mul 1).sin).const_mul _).mul_const _
  rw [h1.deriv, h2.deriv]
  simp only [vw, vw', ww]
  field_simp
  ring

/-- Non-vacuity of `rayleigh_mode_equation_of_linearized_euler`: the fields above satisfy all its
hypotheses; the conclusion is the radial mode equation of `mode_equation`. -/
example : ∀ r ∈ Ioo (1 : ℝ) 2, vw'' r + vw' r / r - vw r / r ^ 2 - (1 : ℝ) ^ 2 * vw r =
    (1 : ℝ) ^ 2 / (-1) * rayleighDiscriminant Ωw r * vw r :=
  rayleigh_mode_equation_of_linearized_euler 1 2 1 (-1) (1 / 2) Ωw Real.cos Real.sin vw vw' vw'' vθw ww
    Pw urW uθW uzW pW one_pos one_ne_zero (by norm_num)
    (fun r _ => Ωw_differentiableAt r)
    (fun r hr => hasDerivAt_vw r (lt_trans one_pos hr.1).ne')
    (fun r hr => hasDerivAt_vw' r (lt_trans one_pos hr.1).ne')
    (fun t => (Real.hasDerivAt_cos t).congr_deriv (by ring))
    (fun t => Real.hasDerivAt_sin t)
    t₀_cos t₀_sin
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    radialW azimuthalW axialW continuityW

/-- Non-vacuity of `rayleigh_linearized_euler_stable`: the nonzero neutral mode above solves the
linearized Euler equations with impermeable walls, and every hypothesis holds together, including
`hNontrivial`; the theorem returns `σ² = −1 ≤ 0`. -/
example : (-1 : ℝ) ≤ 0 :=
  rayleigh_linearized_euler_stable 1 2 1 (-1) (1 / 2) Ωw Real.cos Real.sin vw vw' vw'' vθw ww Pw
    urW uθW uzW pW one_pos one_le_two one_ne_zero
    (fun r _ => Ωw_differentiableAt r)
    (fun r hr => hasDerivAt_vw r (lt_of_lt_of_le one_pos hr.1).ne')
    (fun r hr => hasDerivAt_vw' r (lt_of_lt_of_le one_pos hr.1).ne')
    vw''_continuousOn
    (by simp [vw, θ])
    (by
      have : θ 2 = Real.pi := by unfold θ; ring
      simp [vw, this])
    (fun t => (Real.hasDerivAt_cos t).congr_deriv (by ring))
    (fun t => Real.hasDerivAt_sin t)
    t₀_cos t₀_sin
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    radialW azimuthalW axialW continuityW
    (fun r hr => by
      rw [deriv_circulation_sq]
      have : 0 ≤ r := le_trans zero_le_one hr.1
      positivity)
    vw_weighted_norm_pos.ne'

/-- Known answer: `2 Ωw(1) Z(1) = 1 + 4π²/9`, equal to the discriminant `Φ(1)`. -/
example : 2 * Ωw 1 * Zw 1 = 1 + 4 * Real.pi ^ 2 / 9 ∧
    rayleighDiscriminant Ωw 1 = 1 + 4 * Real.pi ^ 2 / 9 := by
  constructor
  · have h : 2 * Ωw 1 * Zw 1 = 1 + 4 * Real.pi ^ 2 / 9 * 1 ^ 2 := two_Ωw_vorticity 1 one_ne_zero
    simpa using h
  · simpa using discriminant_Ωw 1 one_ne_zero

/-! ## Complex normal modes

The same neutral mode as a complex normal mode `e^{it} e^{iz}` (`σ = i`, `k = 1`) with
`u = v`, `v_θ = i Z v`, `w = i P_w`, `P = −i P_w` (`P_w = (2π/3) cos θ`) solves the complex
linearized Euler equations. Known answer: `k²/σ² = 1/i² = −1`, so the complex radial equation is
the real `mode_equation`, and `σ² = −1` is real and negative. -/

private lemma hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (c * Complex.exp (c * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  exact ((h1.const_mul c).cexp).congr_deriv (by ring)

private noncomputable def uC (r : ℝ) : ℂ := (vw r : ℂ)
private noncomputable def u'C (r : ℝ) : ℂ := (vw' r : ℂ)
private noncomputable def u''C (r : ℝ) : ℂ := (vw'' r : ℂ)
private noncomputable def vθC (r : ℝ) : ℂ := Complex.I * (Zw r : ℂ) * (vw r : ℂ)
private noncomputable def wC (r : ℝ) : ℂ := Complex.I * (Pw r : ℂ)
private noncomputable def PC (r : ℝ) : ℂ := -(Complex.I * (Pw r : ℂ))

private noncomputable def urC (t r z : ℝ) : ℂ :=
  Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * uC r
private noncomputable def uθC (t r z : ℝ) : ℂ :=
  Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * vθC r
private noncomputable def uzC (t r z : ℝ) : ℂ :=
  Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * wC r
private noncomputable def pC (t r z : ℝ) : ℂ :=
  Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * PC r

private lemma hasDerivAt_Pw (r : ℝ) :
    HasDerivAt Pw (2 * Real.pi / 3 * (-Real.sin (θ r) * (2 * Real.pi * r / 3))) r :=
  ((hasDerivAt_θ r).cos).const_mul _

private lemma radialC : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s : ℝ => urC s r z) t - 2 * (Ωw r : ℂ) * uθC t r z =
      -deriv (fun s : ℝ => pC t s z) r := by
  intro t z r hr
  have hr0 : r ≠ 0 := (lt_trans one_pos hr.1).ne'
  set E : ℂ := Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) with hE
  have h1 : HasDerivAt (fun s : ℝ => urC s r z)
      (Complex.I * Complex.exp (Complex.I * t) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * uC r) t :=
    ((hasDerivAt_cexp_mul Complex.I t).mul_const _).mul_const _
  have h2 : HasDerivAt PC (-(Complex.I *
      ((2 * Real.pi / 3 * (-Real.sin (θ r) * (2 * Real.pi * r / 3)) : ℝ) : ℂ))) r :=
    ((hasDerivAt_Pw r).ofReal_comp.const_mul Complex.I).neg
  have e : (fun s : ℝ => pC t s z) = fun s => E * PC s := rfl
  rw [h1.deriv, e, deriv_const_mul_field, h2.deriv]
  have hZ : 2 * Ωw r * Zw r = 1 + 4 * Real.pi ^ 2 / 9 * r ^ 2 := two_Ωw_vorticity r hr0
  have R : vw r - 2 * Ωw r * Zw r * vw r =
      2 * Real.pi / 3 * (-Real.sin (θ r) * (2 * Real.pi * r / 3)) := by
    have e2 : 2 * Ωw r * Zw r * vw r = (1 + 4 * Real.pi ^ 2 / 9 * r ^ 2) * vw r := by rw [hZ]
    rw [e2]
    simp only [vw]
    field_simp
    ring
  have Rc : (vw r : ℂ) - 2 * (Ωw r : ℂ) * (Zw r : ℂ) * (vw r : ℂ) =
      ((2 * Real.pi / 3 * (-Real.sin (θ r) * (2 * Real.pi * r / 3)) : ℝ) : ℂ) := by
    exact_mod_cast R
  simp only [uθC, uC, vθC, ← hE]
  linear_combination (Complex.I * E) * Rc

private lemma azimuthalC : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s : ℝ => uθC s r z) t +
      ((deriv (fun s => s ^ 2 * Ωw s) r / r : ℝ) : ℂ) * urC t r z = 0 := by
  intro t z r _
  have h1 : HasDerivAt (fun s : ℝ => uθC s r z)
      (Complex.I * Complex.exp (Complex.I * t) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * vθC r) t :=
    ((hasDerivAt_cexp_mul Complex.I t).mul_const _).mul_const _
  rw [h1.deriv]
  have hz : ((deriv (fun s => s ^ 2 * Ωw s) r / r : ℝ) : ℂ) = (Zw r : ℂ) := rfl
  rw [hz]
  simp only [urC, vθC, uC]
  linear_combination (Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) *
    (Zw r : ℂ) * (vw r : ℂ)) * Complex.I_sq

private lemma axialC : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s : ℝ => uzC s r z) t = -deriv (fun s : ℝ => pC t r s) z := by
  intro t z r _
  have h1 : HasDerivAt (fun s : ℝ => uzC s r z)
      (Complex.I * Complex.exp (Complex.I * t) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) * wC r) t :=
    ((hasDerivAt_cexp_mul Complex.I t).mul_const _).mul_const _
  have h2 : HasDerivAt (fun s : ℝ => pC t r s)
      (Complex.exp (Complex.I * t) * ((Complex.I * ((1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z)) * PC r) z :=
    ((hasDerivAt_cexp_mul (Complex.I * ((1 : ℝ) : ℂ)) z).const_mul _).mul_const _
  rw [h1.deriv, h2.deriv]
  simp only [wC, PC]
  push_cast
  ring

private lemma continuityC : ∀ t z : ℝ, ∀ r ∈ Ioo (1 : ℝ) 2,
    deriv (fun s : ℝ => (s : ℂ) * urC t s z) r / r + deriv (fun s : ℝ => uzC t r s) z = 0 := by
  intro t z r hr
  have hr0 : r ≠ 0 := (lt_trans one_pos hr.1).ne'
  set E : ℂ := Complex.exp (Complex.I * t) * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z) with hE
  have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * urC t s z)
      (1 * (E * (vw r : ℂ)) + (r : ℂ) * (E * (vw' r : ℂ))) r :=
    hid.fun_mul ((hasDerivAt_vw r hr0).ofReal_comp.const_mul E)
  have h2 : HasDerivAt (fun s : ℝ => uzC t r s)
      (Complex.exp (Complex.I * t) * ((Complex.I * ((1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * z)) * wC r) z :=
    ((hasDerivAt_cexp_mul (Complex.I * ((1 : ℝ) : ℂ)) z).const_mul _).mul_const _
  rw [h1.deriv, h2.deriv]
  have R : (vw r + r * vw' r) / r = Pw r := by
    simp only [vw, vw', Pw]
    field_simp
    ring
  have Rc : ((vw r : ℂ) + (r : ℂ) * (vw' r : ℂ)) / (r : ℂ) = (Pw r : ℂ) := by
    exact_mod_cast R
  simp only [wC]
  push_cast
  linear_combination E * Rc + (E * (Pw r : ℂ)) * Complex.I_sq

private lemma modeC : ∀ r ∈ Ioo (1 : ℝ) 2,
    u''C r + u'C r / r - uC r / r ^ 2 - ((1 : ℝ) : ℂ) ^ 2 * uC r =
      ((1 : ℝ) : ℂ) ^ 2 / Complex.I ^ 2 * (rayleighDiscriminant Ωw r : ℂ) * uC r := by
  intro r hr
  have hr0 : r ≠ 0 := (lt_trans one_pos hr.1).ne'
  have hc := congrArg (fun x : ℝ => (x : ℂ)) (mode_equation r hr0)
  simp only [uC, u'C, u''C]
  rw [Complex.I_sq]
  push_cast at hc ⊢
  linear_combination hc

private lemma uC_norm_pos : ∫ r in (1 : ℝ)..2, r * Complex.normSq (uC r) ≠ 0 := by
  have e : ∫ r in (1 : ℝ)..2, r * Complex.normSq (uC r) = ∫ r in (1 : ℝ)..2, r * vw r ^ 2 := by
    congr 1; funext r; simp [uC, Complex.normSq_ofReal, pow_two]
  rw [e]
  exact vw_weighted_norm_pos.ne'

/-- Non-vacuity and known answer of `rayleigh_complex_mode_sq_real_neg`: with the nonzero mode,
`σ = i` gives `σ² = −1`, real and negative. -/
example : (Complex.I ^ 2).im = 0 ∧ (Complex.I ^ 2).re < 0 :=
  rayleigh_complex_mode_sq_real_neg 1 2 1 Complex.I uC u'C u''C Ωw one_pos one_le_two
    (fun r hr => (hasDerivAt_vw r (lt_of_lt_of_le one_pos hr.1).ne').ofReal_comp)
    (fun r hr => (hasDerivAt_vw' r (lt_of_lt_of_le one_pos hr.1).ne').ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn vw''_continuousOn)
    (by simp [uC, vw, θ])
    (by
      have : θ 2 = Real.pi := by unfold θ; ring
      simp [uC, vw, this])
    one_ne_zero modeC
    (fun r hr => by
      rw [deriv_circulation_sq]
      have : 0 ≤ r := le_trans zero_le_one hr.1
      positivity)
    uC_norm_pos

/-- Non-vacuity of `rayleigh_complex_mode_equation_of_linearized_euler`: the complex fields above
satisfy all its hypotheses. -/
example : ∀ r ∈ Ioo (1 : ℝ) 2,
    u''C r + u'C r / r - uC r / r ^ 2 - ((1 : ℝ) : ℂ) ^ 2 * uC r =
      ((1 : ℝ) : ℂ) ^ 2 / Complex.I ^ 2 * (rayleighDiscriminant Ωw r : ℂ) * uC r :=
  rayleigh_complex_mode_equation_of_linearized_euler 1 2 1 Complex.I Ωw uC u'C u''C vθC wC PC
    urC uθC uzC pC one_pos one_ne_zero Complex.I_ne_zero
    (fun r _ => Ωw_differentiableAt r)
    (fun r hr => (hasDerivAt_vw r (lt_trans one_pos hr.1).ne').ofReal_comp)
    (fun r hr => (hasDerivAt_vw' r (lt_trans one_pos hr.1).ne').ofReal_comp)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    radialC azimuthalC axialC continuityC

/-- Non-vacuity of `rayleigh_complex_linearized_euler_stable`: every hypothesis holds for the
nonzero complex mode, and the theorem returns `Re σ = Re i = 0`. -/
example : Complex.I.re = 0 :=
  rayleigh_complex_linearized_euler_stable 1 2 1 Complex.I Ωw uC u'C u''C vθC wC PC
    urC uθC uzC pC one_pos one_le_two one_ne_zero
    (fun r _ => Ωw_differentiableAt r)
    (fun r hr => (hasDerivAt_vw r (lt_of_lt_of_le one_pos hr.1).ne').ofReal_comp)
    (fun r hr => (hasDerivAt_vw' r (lt_of_lt_of_le one_pos hr.1).ne').ofReal_comp)
    (Complex.continuous_ofReal.comp_continuousOn vw''_continuousOn)
    (by simp [uC, vw, θ])
    (by
      have : θ 2 = Real.pi := by unfold θ; ring
      simp [uC, vw, this])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    radialC azimuthalC axialC continuityC
    (fun r hr => by
      rw [deriv_circulation_sq]
      have : 0 ≤ r := le_trans zero_le_one hr.1
      positivity)
    uC_norm_pos

/-! ## Necessity milestones

Step 1: for `Ω(r) = r⁻³` the circulation `r²Ω = 1/r` decreases outward and
`Φ = −2/r⁶` (known answer), so a destabilizing test amplitude exists on `[1, 2]`.

Step 3: on `(1, 2)` take `Ω(r) = √(2r²/3 − 1/4)`, so `(r²Ω)² = 2r⁶/3 − r⁴/4` and
`Φ = 4r² − 1` (known answer). The amplitude `u = e^{r²}/r` has `D D_* u = 4 r² u` and solves the
radial equation with `k = 1`, `σ = 1`; it is a growing mode of the linearized Euler equations. -/

private noncomputable def Ωd (s : ℝ) : ℝ := 1 / s ^ 3

private lemma circ_Ωd : (fun s : ℝ => (s ^ 2 * Ωd s) ^ 2) = fun s => s⁻¹ ^ 2 := by
  funext s
  by_cases hs : s = 0
  · simp [hs, Ωd]
  · simp only [Ωd]; field_simp

/-- Known answer: `Ω = r⁻³` has `Φ = −2/r⁶`. -/
private lemma discriminant_Ωd (r : ℝ) (hr : r ≠ 0) : rayleighDiscriminant Ωd r = -2 / r ^ 6 := by
  unfold rayleighDiscriminant
  rw [circ_Ωd, ((hasDerivAt_inv hr).fun_pow 2).deriv]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

private lemma deriv_circ_Ωd (r : ℝ) (hr : r ≠ 0) :
    deriv (fun s : ℝ => (s ^ 2 * Ωd s) ^ 2) r = -2 / r ^ 3 := by
  rw [circ_Ωd, ((hasDerivAt_inv hr).fun_pow 2).deriv]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  field_simp
  ring

/-- Non-vacuity of `rayleigh_unstable_test_function` for the decreasing circulation `1/r`. -/
example : ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ u 1 = 0 ∧ u 2 = 0 ∧
    ∫ r in (1 : ℝ)..2, r * rayleighDiscriminant Ωd r * u r ^ 2 < 0 :=
  rayleigh_unstable_test_function 1 2 (3 / 2) Ωd one_pos ⟨by norm_num, by norm_num⟩
    (by
      have hc : ContinuousOn (fun r : ℝ => -2 / r ^ 6) (Icc 1 2) :=
        continuousOn_const.div (continuousOn_id.pow 6)
          fun r hr => pow_ne_zero 6 (lt_of_lt_of_le one_pos hr.1).ne'
      exact hc.congr fun r hr => discriminant_Ωd r (lt_of_lt_of_le one_pos hr.1).ne')
    (by rw [deriv_circ_Ωd (3 / 2) (by norm_num)]; norm_num)

/-- `H(r) = 2r²/3 − 1/4`, positive for `r > 3/4`. -/
private noncomputable def Hg (s : ℝ) : ℝ := 2 * s ^ 2 / 3 - 1 / 4

private noncomputable def Ωg (s : ℝ) : ℝ := Real.sqrt (Hg s)

private lemma Hg_pos {s : ℝ} (hs : 3 / 4 < s) : 0 < Hg s := by
  unfold Hg; nlinarith

private lemma deriv_circ_Ωg (r : ℝ) (hr : 3 / 4 < r) :
    deriv (fun s : ℝ => (s ^ 2 * Ωg s) ^ 2) r = 4 * r ^ 5 - r ^ 3 := by
  have hev : (fun s : ℝ => (s ^ 2 * Ωg s) ^ 2) =ᶠ[nhds r]
      fun s => 2 * s ^ 6 / 3 - s ^ 4 / 4 := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [mul_pow, Ωg, Real.sq_sqrt (Hg_pos hs).le, Hg]
    ring
  have hd : HasDerivAt (fun s : ℝ => 2 * s ^ 6 / 3 - s ^ 4 / 4) (4 * r ^ 5 - r ^ 3) r := by
    have h := (((hasDerivAt_pow 6 r).const_mul 2).div_const 3).sub ((hasDerivAt_pow 4 r).div_const 4)
    refine h.congr_deriv ?_
    push_cast; ring
  rw [hev.deriv_eq, hd.deriv]

/-- Known answer: `Ωg` has `Φ = 4r² − 1` for `r > 3/4`. -/
private lemma discriminant_Ωg (r : ℝ) (hr : 3 / 4 < r) : rayleighDiscriminant Ωg r = 4 * r ^ 2 - 1 := by
  have hr0 : r ≠ 0 := by linarith
  unfold rayleighDiscriminant
  rw [deriv_circ_Ωg r hr]
  field_simp

private noncomputable def ug (r : ℝ) : ℝ := Real.exp (r ^ 2) / r
private noncomputable def ug' (r : ℝ) : ℝ := 2 * Real.exp (r ^ 2) - Real.exp (r ^ 2) / r ^ 2
private noncomputable def ug'' (r : ℝ) : ℝ :=
  4 * r * Real.exp (r ^ 2) - 2 * Real.exp (r ^ 2) / r + 2 * Real.exp (r ^ 2) / r ^ 3

private lemma hasDerivAt_exp_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s ^ 2)) (Real.exp (r ^ 2) * (2 * r)) r := by
  have h := (hasDerivAt_pow 2 r).exp
  refine h.congr_deriv ?_
  push_cast; ring

private lemma hasDerivAt_ug (r : ℝ) (hr : r ≠ 0) : HasDerivAt ug (ug' r) r := by
  have h := (hasDerivAt_exp_sq r).div (hasDerivAt_id r) hr
  refine h.congr_deriv ?_
  simp only [ug', id]
  field_simp

private lemma hasDerivAt_ug' (r : ℝ) (hr : r ≠ 0) : HasDerivAt ug' (ug'' r) r := by
  have h := ((hasDerivAt_exp_sq r).const_mul 2).sub
    ((hasDerivAt_exp_sq r).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr))
  refine h.congr_deriv ?_
  simp only [ug'']
  push_cast
  field_simp
  ring

/-- Non-vacuity of `rayleigh_growing_mode_of_mode_equation`: `u = e^{r²}/r` solves the radial
equation for `Ωg` with `k = σ = 1` on `(1, 2)`, so it yields a growing solution of the linearized
Euler equations. -/
example : ∃ (vθ w P : ℝ → ℝ) (ur uθ uz p : ℝ → ℝ → ℝ → ℝ),
      (∀ t r z, ur t r z = Real.exp (1 * t) * Real.cos (1 * z) * ug r) ∧
      (∀ t r z, uθ t r z = Real.exp (1 * t) / 1 * Real.cos (1 * z) * vθ r) ∧
      (∀ t r z, uz t r z = Real.exp (1 * t) * Real.sin (1 * z) * w r) ∧
      (∀ t r z, p t r z = Real.exp (1 * t) / 1 * Real.cos (1 * z) * P r) ∧
      (∀ t z, ∀ r ∈ Ioo (1 : ℝ) 2,
        deriv (fun s => ur s r z) t - 2 * Ωg r * uθ t r z = -deriv (fun s => p t s z) r) ∧
      (∀ t z, ∀ r ∈ Ioo (1 : ℝ) 2,
        deriv (fun s => uθ s r z) t + deriv (fun s => s ^ 2 * Ωg s) r / r * ur t r z = 0) ∧
      (∀ t z, ∀ r ∈ Ioo (1 : ℝ) 2,
        deriv (fun s => uz s r z) t = -deriv (fun s => p t r s) z) ∧
      (∀ t z, ∀ r ∈ Ioo (1 : ℝ) 2,
        deriv (fun s => s * ur t s z) r / r + deriv (fun s => uz t r s) z = 0) :=
  rayleigh_growing_mode_of_mode_equation 1 2 1 1 Ωg ug ug' ug'' one_pos one_ne_zero one_pos
    (fun r hr => by
      have hH : Hg r ≠ 0 := (Hg_pos (by linarith [hr.1])).ne'
      exact (by unfold Hg; fun_prop : DifferentiableAt ℝ Hg r).sqrt hH)
    (fun r hr => hasDerivAt_ug r (lt_trans one_pos hr.1).ne')
    (fun r hr => hasDerivAt_ug' r (lt_trans one_pos hr.1).ne')
    (fun r hr => by
      have hr0 : r ≠ 0 := (lt_trans one_pos hr.1).ne'
      rw [discriminant_Ωg r (by linarith [hr.1])]
      simp only [ug, ug', ug'']
      field_simp
      ring)

end Coelestis.ContinuumMechanics.Test.RayleighCentrifugalCriterion
