import Mathlib
import Stoodfast.Chemistry.DeLevie

/-!
# de Levie closed-pore impedance: real and imaginary parts and their limits

Gap of EC-15 (de Levie porous-electrode impedance limits), proof-queue row 688. The parent
entry imports the stoodfast limits of the real-part formula, taken there as given. This
module starts instead from the complex closed-pore impedance and derives both components.

**Setting.** A cylindrical pore of depth `L > 0` with electrolyte resistance `R > 0` and
double-layer capacitance `c > 0` per unit length, driven at angular frequency `ω > 0`. The
far end of the pore is closed (blocking). The transmission-line equations then give the
input impedance

  `Z(ω) = (R/q) coth(q L)`,  `q = (1 + i) √(ωRc/2)`,

the closed-end ratio of EC-28 with shunt admittance `Y = iωc`. Here `q` is the principal
square root of `iωRc`; `deLeviePropagation_sq` checks `q² = R (iωc)`, the hypothesis
`hqSq` of EC-28 (`Electrochemistry.DeLevieLine`). This module does not import EC-28: the
definition `deLevieImpedance` writes the closed-pore formula directly.

**Results.** With `x = 2L√(ωRc/2)`,

* `Re Z = √(R/(2ωc)) (sinh x − sin x)/(cosh x − cos x)` (`deLevieImpedance_re`);
* `Im Z = −√(R/(2ωc)) (sinh x + sin x)/(cosh x − cos x)` (`deLevieImpedance_im`);
* low frequency, `ω → 0⁺`: `Re Z → RL/3` and `ω · Im Z → −1/(cL)`, i.e. the pore
  behaves as the resistance `RL/3` in series with the total capacitance `cL`;
* high frequency, `ω → ∞`: `Re Z/√(R/(2ωc)) → 1` and `Im Z/√(R/(2ωc)) → −1`, the
  semi-infinite-pore (Warburg-like, 45°) response `Z ≈ √(R/(2ωc)) (1 − i)`.

The real-part formula has exactly the shape used by the stoodfast limits
`spec_de_levie_low_frequency` and `spec_de_levie_high_frequency` (EC-15.1, EC-15.2), so
the two real-part limits are those results transported to `Re Z`.

**Version.** Uniform pore, constant `R` and `c`, ideal capacitive interface (no Faradaic
leak), closed far end, principal branch of the square root.

**Proof sketch.** Write `q L = y + i y` with `y = L√(ωRc/2)`. Then
`cosh(qL) = cosh y cos y + i sinh y sin y` and `sinh(qL) = sinh y cos y + i cosh y sin y`.
Clearing the denominators reduces `Z = a + i b` to two real polynomial identities,
which use `cosh² − sinh² = 1` and `sin² + cos² = 1`. Double-angle formulas then give the
stated components. The imaginary-part limits use `(sinh x + sin x)/x → 2`,
`(cosh x − cos x)/x² → 1` near `0`, and an exponential comparison at infinity.

**Not covered.** Derivation of the transmission-line equations themselves, open-ended or
non-uniform pores, Faradaic admittances, constant-phase elements, pore-size
distributions, and the next-order low-frequency correction `Im Z + 1/(ωcL) → 0`.

Written by Claude Opus 5.5 (medium effort), 2026-12-19. Catalogue id: EC-29 (extension of EC-15).
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Real Filter Topology

/-- Propagation constant `q = (1 + i) √(ωRc/2)` of the capacitive pore, the principal
square root of `iωRc`. -/
noncomputable def deLeviePropagation (R c ω : ℝ) : ℂ :=
  (1 + Complex.I) * ((√(ω * R * c / 2) : ℝ) : ℂ)

/-- Closed-pore de Levie impedance `Z(ω) = (R/q) coth(qL)` with `q = deLeviePropagation`. -/
noncomputable def deLevieImpedance (R c L ω : ℝ) : ℂ :=
  (R : ℂ) / deLeviePropagation R c ω *
    (Complex.cosh (deLeviePropagation R c ω * L) / Complex.sinh (deLeviePropagation R c ω * L))

/-! ## Proof-only helpers -/

private lemma cosh_sub_cos_two_mul (y : ℝ) :
    cosh (2 * y) - cos (2 * y) = 2 * (sinh y ^ 2 + sin y ^ 2) := by
  rw [Real.cosh_two_mul, Real.cos_two_mul]
  linear_combination Real.cosh_sq y - 2 * Real.sin_sq_add_cos_sq y

private lemma cosh_sub_cos_pos {x : ℝ} (hx : 0 < x) : 0 < cosh x - cos x := by
  have h1 := Real.one_lt_cosh.mpr hx.ne'
  have h2 := Real.cos_le_one x
  linarith

/-- `√(R/(2ωc)) = R/(2√(ωRc/2))`. -/
private lemma sqrt_ratio {R c ω : ℝ} (hR : 0 < R) (hc : 0 < c) (hω : 0 < ω) :
    √(R / (2 * ω * c)) = R / (2 * √(ω * R * c / 2)) := by
  have hk : 0 < √(ω * R * c / 2) := Real.sqrt_pos.mpr (by positivity)
  have hk2 : √(ω * R * c / 2) ^ 2 = ω * R * c / 2 := Real.sq_sqrt (by positivity)
  have h : R / (2 * ω * c) = (R / (2 * √(ω * R * c / 2))) ^ 2 := by
    rw [div_pow, mul_pow, hk2]
    field_simp
  rw [h, Real.sqrt_sq (by positivity)]

private lemma neg_mul_div_div {s N D : ℝ} (hs : s ≠ 0) : -(s * N / D) / s = -(N / D) := by
  rw [neg_div, mul_div_assoc, mul_div_cancel_left₀ _ hs]

private lemma re_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  simp

private lemma im_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp

/-- The closed-pore ratio `(R/q) coth(qL)` with `q = (1 + i) k` in real and imaginary parts,
before the double-angle rewriting. -/
private lemma impedance_aux {R k L : ℝ} (hk : 0 < k) (hL : 0 < L) :
    (R : ℂ) / ((1 + Complex.I) * (k : ℂ)) *
        (Complex.cosh ((1 + Complex.I) * (k : ℂ) * (L : ℂ)) /
          Complex.sinh ((1 + Complex.I) * (k : ℂ) * (L : ℂ))) =
      ((R * (sinh (L * k) * cosh (L * k) - sin (L * k) * cos (L * k)) *
          (2 * k * (sinh (L * k) ^ 2 + sin (L * k) ^ 2))⁻¹ : ℝ) : ℂ) +
        ((-(R * (sinh (L * k) * cosh (L * k) + sin (L * k) * cos (L * k)) *
          (2 * k * (sinh (L * k) ^ 2 + sin (L * k) ^ 2))⁻¹) : ℝ) : ℂ) * Complex.I := by
  set y : ℝ := L * k with hy
  have hy0 : 0 < y := mul_pos hL hk
  have hsh : 0 < sinh y := Real.sinh_pos_iff.mpr hy0
  have hch : 0 < cosh y := Real.cosh_pos y
  have hN : 0 < sinh y ^ 2 + sin y ^ 2 := by
    have h1 := pow_pos hsh 2
    have h2 := sq_nonneg (sin y)
    linarith
  have hinv : (2 * k * (sinh y ^ 2 + sin y ^ 2))⁻¹ * (2 * k * (sinh y ^ 2 + sin y ^ 2)) = 1 :=
    inv_mul_cancel₀ (mul_pos (mul_pos two_pos hk) hN).ne'
  set w : ℝ := (2 * k * (sinh y ^ 2 + sin y ^ 2))⁻¹ with hw
  have hch' : cosh y ^ 2 - sinh y ^ 2 = 1 := by linear_combination Real.cosh_sq y
  have hsc : sin y ^ 2 + cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have harg : (1 + Complex.I) * (k : ℂ) * (L : ℂ) = (y : ℂ) + (y : ℂ) * Complex.I := by
    rw [hy]
    push_cast
    ring
  have hC : Complex.cosh ((1 + Complex.I) * (k : ℂ) * (L : ℂ)) =
      ((cosh y * cos y : ℝ) : ℂ) + ((sinh y * sin y : ℝ) : ℂ) * Complex.I := by
    rw [harg, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast
    ring
  have hS : Complex.sinh ((1 + Complex.I) * (k : ℂ) * (L : ℂ)) =
      ((sinh y * cos y : ℝ) : ℂ) + ((cosh y * sin y : ℝ) : ℂ) * Complex.I := by
    rw [harg, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast
    ring
  have hq : (1 + Complex.I) * (k : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr hk.ne')
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
  have hSne : ((sinh y * cos y : ℝ) : ℂ) + ((cosh y * sin y : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h
    have h1 : sinh y * cos y = 0 := by
      simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, zero_mul, sub_zero,
        add_zero] using congrArg Complex.re h
    have h2 : cosh y * sin y = 0 := by
      simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, mul_one, zero_add,
        add_zero] using congrArg Complex.im h
    have hco : cos y = 0 := (mul_eq_zero.mp h1).resolve_left hsh.ne'
    have hsi : sin y = 0 := (mul_eq_zero.mp h2).resolve_left hch.ne'
    have h3 := Real.sin_sq_add_cos_sq y
    rw [hco, hsi] at h3
    norm_num at h3
  rw [hC, hS, div_mul_div_comm, div_eq_iff (mul_ne_zero hq hSne),
    show (1 + Complex.I) * (k : ℂ) = (k : ℂ) + (k : ℂ) * Complex.I by ring]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · linear_combination (-(R * cosh y * cos y)) * hinv
  · linear_combination (-(R * sinh y * sin y)) * hinv - (2 * k * w * R * sinh y * sin y) * hch' +
      (2 * k * w * R * sinh y * sin y) * hsc

/-- `(sinh x + sin x)/x → 2` as `x → 0⁺`. -/
private lemma tendsto_sinh_add_sin_div :
    Tendsto (fun x => (sinh x + sin x) / x) (𝓝[>] 0) (𝓝 2) := by
  apply Stoodfast.Chemistry.DeLevie.tendsto_of_abs_sub_le (C := 5 / 96 + 1 / 100)
  intro x hx hx1
  have hax : |x| = x := abs_of_pos hx
  have hx' : |x| ≤ 1 := by rw [hax]; exact hx1
  have h1 := Stoodfast.Chemistry.DeLevie.sinh_taylor hx'
  have h2 := Real.sin_bound hx'
  rw [hax] at h1 h2
  have e : (sinh x + sin x) / x - 2 =
      ((sinh x - (x + x ^ 3 / 6)) + (sin x - (x - x ^ 3 / 6))) / x := by
    field_simp
    ring1
  rw [e, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  have := abs_add_le (sinh x - (x + x ^ 3 / 6)) (sin x - (x - x ^ 3 / 6))
  have hx4 : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  have hx5 : x ^ 5 ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
  nlinarith

/-- `x (sinh x + sin x)/(cosh x − cos x)`, written as a quotient of two normalized limits,
tends to `2` as `x → 0⁺`. -/
private lemma tendsto_im_ratio_zero :
    Tendsto (fun x => (sinh x + sin x) / x / ((cosh x - cos x) / x ^ 2)) (𝓝[>] 0) (𝓝 2) := by
  have h := tendsto_sinh_add_sin_div.div Stoodfast.Chemistry.DeLevie.tendsto_cosh_sub_cos
    one_ne_zero
  rw [div_one] at h
  exact h

/-- `(sinh x + sin x)/(cosh x − cos x) → 1` as `x → ∞`. -/
private lemma tendsto_im_ratio_atTop :
    Tendsto (fun x => (sinh x + sin x) / (cosh x - cos x)) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have he2 : Tendsto (fun x : ℝ => exp (-x) * exp (-x)) atTop (𝓝 0) := by
    simpa using he.mul he
  have hb : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ 1) →
      Tendsto (fun x => exp (-x) * f x) atTop (𝓝 0) := by
    intro f hf
    apply squeeze_zero_norm _ he
    intro x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (hf x)
  have hn := (tendsto_const_nhds (x := (1:ℝ))).sub
    (he2.sub ((hb sin abs_sin_le_one).const_mul 2))
  have hd := (tendsto_const_nhds (x := (1:ℝ))).add
    (he2.sub ((hb cos abs_cos_le_one).const_mul 2))
  simp only [add_zero, mul_zero, sub_zero] at hn hd
  have h := hn.div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hE := exp_pos x
  rw [sinh_eq, cosh_eq]
  have hden : 0 < (exp x + exp (-x)) / 2 - cos x := by
    have : x + 1 < exp x := add_one_lt_exp (by linarith)
    have := cos_le_one x
    have := exp_pos (-x)
    linarith
  simp only [Pi.div_apply]
  rw [div_eq_div_iff (by
      have : 0 < 1 + (exp (-x) * exp (-x) - 2 * (exp (-x) * cos x)) := by
        have h1 : 0 < exp (-x) := exp_pos _
        have : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
        nlinarith [cos_le_one x, neg_one_le_cos x]
      exact this.ne') hden.ne']
  have : exp (-x) = (exp x)⁻¹ := by rw [exp_neg]
  rw [this]
  field_simp
  ring1

/-- `q² = R · (iωc)`: the propagation constant matches EC-28 with `Y = iωc`. -/
theorem deLeviePropagation_sq {R c ω : ℝ} (hR : 0 < R) (hc : 0 < c) (hω : 0 < ω) :
    deLeviePropagation R c ω ^ 2 = (R : ℂ) * (Complex.I * ω * c) := by
  unfold deLeviePropagation
  have hk2 : √(ω * R * c / 2) ^ 2 = ω * R * c / 2 := Real.sq_sqrt (by positivity)
  rw [mul_pow, ← Complex.ofReal_pow, hk2]
  push_cast
  linear_combination ((ω : ℂ) * (R : ℂ) * (c : ℂ) / 2) * Complex.I_sq

/-- Real part of the closed-pore impedance. -/
theorem deLevieImpedance_re {R c L ω : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L)
    (hω : 0 < ω) :
    (deLevieImpedance R c L ω).re = √(R / (2 * ω * c)) *
      (sinh (2 * L * √(ω * R * c / 2)) - sin (2 * L * √(ω * R * c / 2))) /
      (cosh (2 * L * √(ω * R * c / 2)) - cos (2 * L * √(ω * R * c / 2))) := by
  have hk : 0 < √(ω * R * c / 2) := Real.sqrt_pos.mpr (by positivity)
  have hZ : deLevieImpedance R c L ω = _ := impedance_aux (R := R) hk hL
  rw [hZ, re_add_mul_I, sqrt_ratio hR hc hω,
    show 2 * L * √(ω * R * c / 2) = 2 * (L * √(ω * R * c / 2)) by ring,
    Real.sinh_two_mul, Real.sin_two_mul, cosh_sub_cos_two_mul]
  field_simp

/-- Imaginary part of the closed-pore impedance. -/
theorem deLevieImpedance_im {R c L ω : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L)
    (hω : 0 < ω) :
    (deLevieImpedance R c L ω).im = -(√(R / (2 * ω * c)) *
      (sinh (2 * L * √(ω * R * c / 2)) + sin (2 * L * √(ω * R * c / 2))) /
      (cosh (2 * L * √(ω * R * c / 2)) - cos (2 * L * √(ω * R * c / 2)))) := by
  have hk : 0 < √(ω * R * c / 2) := Real.sqrt_pos.mpr (by positivity)
  have hZ : deLevieImpedance R c L ω = _ := impedance_aux (R := R) hk hL
  rw [hZ, im_add_mul_I, sqrt_ratio hR hc hω,
    show 2 * L * √(ω * R * c / 2) = 2 * (L * √(ω * R * c / 2)) by ring,
    Real.sinh_two_mul, Real.sin_two_mul, cosh_sub_cos_two_mul]
  field_simp

/-- Low frequency: `Re Z → RL/3` as `ω → 0⁺`. -/
theorem deLevieImpedance_re_tendsto_low {R c L : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun ω => (deLevieImpedance R c L ω).re) (𝓝[>] 0) (𝓝 (R * L / 3)) := by
  refine (Stoodfast.Chemistry.DeLevie.spec_de_levie_low_frequency hR hc hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact (deLevieImpedance_re hR hc hL hω).symm

/-- Low frequency: `ω · Im Z → −1/(cL)` as `ω → 0⁺` (capacitive branch of total
capacitance `cL`). -/
theorem deLevieImpedance_im_tendsto_low {R c L : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun ω => ω * (deLevieImpedance R c L ω).im) (𝓝[>] 0) (𝓝 (-1 / (c * L))) := by
  set xf : ℝ → ℝ := fun ω => 2 * L * √(ω * R * c / 2) with hxf
  have hx : Tendsto xf (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous xf := by rw [hxf]; fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [hxf] using this
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have : (0:ℝ) < w := hw
      simp only [hxf, Set.mem_Ioi]; positivity
  have h := (tendsto_im_ratio_zero.comp hx).const_mul (-(1 / (2 * L * c)))
  rw [show -(1 / (2 * L * c)) * 2 = -1 / (c * L) by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hω0 : (0:ℝ) < ω := hω
  simp only [Function.comp, hxf]
  rw [deLevieImpedance_im hR hc hL hω0, sqrt_ratio hR hc hω0]
  have hk : 0 < √(ω * R * c / 2) := Real.sqrt_pos.mpr (by positivity)
  have hk2 : √(ω * R * c / 2) ^ 2 = ω * R * c / 2 := Real.sq_sqrt (by positivity)
  have hD := cosh_sub_cos_pos (show 0 < 2 * L * √(ω * R * c / 2) by positivity)
  obtain ⟨s, hs⟩ : ∃ s, √(ω * R * c / 2) = s := ⟨_, rfl⟩
  rw [hs] at hk hk2 hD ⊢
  have hω' : ω = 2 * s ^ 2 / (R * c) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-2 : ℝ) * hk2
  rw [hω']
  have hD' := hD.ne'
  field_simp

/-- High frequency: `Re Z / √(R/(2ωc)) → 1` as `ω → ∞`. -/
theorem deLevieImpedance_re_tendsto_high {R c L : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun ω => (deLevieImpedance R c L ω).re / √(R / (2 * ω * c))) atTop (𝓝 1) := by
  refine (Stoodfast.Chemistry.DeLevie.spec_de_levie_high_frequency hR hc hL).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  rw [deLevieImpedance_re hR hc hL hω]

/-- High frequency: `Im Z / √(R/(2ωc)) → −1` as `ω → ∞`. -/
theorem deLevieImpedance_im_tendsto_high {R c L : ℝ} (hR : 0 < R) (hc : 0 < c) (hL : 0 < L) :
    Tendsto (fun ω => (deLevieImpedance R c L ω).im / √(R / (2 * ω * c))) atTop (𝓝 (-1)) := by
  have hx : Tendsto (fun ω => 2 * L * √(ω * R * c / 2)) atTop atTop := by
    apply Tendsto.const_mul_atTop (by positivity)
    apply tendsto_sqrt_atTop.comp
    have : 0 < R * c / 2 := by positivity
    refine (tendsto_id.const_mul_atTop this).congr' ?_
    filter_upwards with w
    simp only [id]; ring
  refine (tendsto_im_ratio_atTop.comp hx).neg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  have hs : 0 < √(R / (2 * ω * c)) := Real.sqrt_pos.mpr (by positivity)
  have hD := cosh_sub_cos_pos (show 0 < 2 * L * √(ω * R * c / 2) by positivity)
  have hD' := hD.ne'
  simp only [Function.comp]
  rw [deLevieImpedance_im hR hc hL hω, neg_mul_div_div hs.ne']

end Coelestis.Electrochemistry
