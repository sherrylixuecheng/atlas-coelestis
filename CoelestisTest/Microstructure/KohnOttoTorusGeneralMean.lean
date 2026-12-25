import Coelestis.Microstructure.KohnOttoTorusGeneralMean

/-!
# Tests for MK-15 · Kohn–Otto interpolation and coarsening for a general mean

Known answer: constants have zero `Ḣ⁻¹` norm, `‖-c‖_{Ḣ⁻¹} = 0`, from
`torusHMinusOneNorm_sub_const` applied to the zero field.
Non-vacuity: a sharper mean-zero profile `u₁ = P^[12](cos 2πx)` (`P z = (3z - z³)/2`, the profile
of the `KohnOttoTorusCoarsening` tests with four more iterations) with `ε = 10⁻⁶` has
`E ≤ 1/208`, bounded with a Wallis product; it satisfies every hypothesis of the general-mean
interpolation theorem with `m = 0`, and, held fixed in time, every hypothesis of the general-mean
coarsening theorem. The helper lemmas of the earlier test are private, so they are repeated here.

Nonzero mean: the shifted profile `u₂ = u₁ + 10⁻⁴` (same gradient) has mean `m = 10⁻⁴` and
`E ≤ (1-|m|)³/208` (the shift costs at most `(2B + B²)/2`, `B = 2η + η²`, pointwise); it satisfies
every hypothesis of both general-mean theorems with this `m`.

Not instantiated: `chTorus_coarsening_cahnHilliard_mean` (it needs a nonconstant Cahn–Hilliard solution; constant
states have `L = 0` and violate the smallness condition).
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Real
open Coelestis.Microstructure

noncomputable section

namespace CoelestisTest.Microstructure.KohnOttoTorusGeneralMean

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Known answer: a constant has zero `Ḣ⁻¹` norm. -/
example (c : ℝ) : torusHMinusOneNorm (fun _ : UnitAddTorus (Fin 2) => -c) = 0 := by
  have h := torusHMinusOneNorm_sub_const (fun _ : UnitAddTorus (Fin 2) => (0 : ℝ))
    continuous_const c
  have hz : torusHMinusOneNorm (d := Fin 2) (fun _ => 0) = 0 := by
    simp [torusHMinusOneNorm, mFourierCoeff]
  simp only [zero_sub] at h
  rw [h, hz]

private def kP (z : ℝ) : ℝ := (3 * z - z ^ 3) / 2
private def kP' (z : ℝ) : ℝ := 3 * (1 - z ^ 2) / 2

/-- derivative of the iterate -/
private def kD : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, z => kP' (kP^[m] z) * kD m z

private theorem kP_hasDerivAt (z : ℝ) : HasDerivAt kP (kP' z) z := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x) 3 z := by simpa using (hasDerivAt_id' z).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
  have h := (h1.sub h2).div_const 2
  unfold kP kP'
  convert h using 1
  ring

private theorem kP_odd (z : ℝ) : kP (-z) = -kP z := by simp [kP]; ring

private theorem kP_iter_odd (m : ℕ) (z : ℝ) : kP^[m] (-z) = -kP^[m] z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, kP_odd]

private theorem kP_iter_hasDerivAt (m : ℕ) (z : ℝ) : HasDerivAt (kP^[m]) (kD m z) z := by
  induction m with
  | zero => simpa [kD] using hasDerivAt_id z
  | succ m ih =>
    have h := (kP_hasDerivAt (kP^[m] z)).comp z ih
    rw [Function.iterate_succ']
    simpa [kD] using h

private theorem kP_iter_continuous (m : ℕ) : Continuous (kP^[m]) :=
  continuous_iff_continuousAt.2 fun z => (kP_iter_hasDerivAt m z).continuousAt

private theorem kD_continuous (m : ℕ) : Continuous (kD m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    have : Continuous fun z => kP' (kP^[m] z) := by
      unfold kP'; have := kP_iter_continuous m; fun_prop
    exact this.mul ih

private theorem kP_step {z : ℝ} (hz : |z| ≤ 1) : |kP z| ≤ 1 ∧ 1 - kP z ^ 2 ≤ (1 - z ^ 2) ^ 2 := by
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z]
  have e : 1 - kP z ^ 2 = (1 - z ^ 2) ^ 2 * (4 - z ^ 2) / 4 := by simp [kP]; ring
  have h0 : 0 ≤ 1 - kP z ^ 2 := by rw [e]; have := sq_nonneg (1 - z^2); nlinarith
  refine ⟨?_, ?_⟩
  · have : kP z ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff_abs_le_one _).1 this
  · rw [e]; have := sq_nonneg (1 - z ^ 2); nlinarith [sq_nonneg z]

private theorem kP_iter_bound (m : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |kP^[m] z| ≤ 1 ∧ 1 - (kP^[m] z) ^ 2 ≤ (1 - z ^ 2) ^ (2 ^ m) ∧ |kD m z| ≤ (3 / 2) ^ m := by
  induction m with
  | zero => simp [kD, hz]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨s1, s2⟩ := kP_step h1
    have hw0 : 0 ≤ 1 - (kP^[m] z) ^ 2 := by nlinarith [sq_abs (kP^[m] z), abs_nonneg (kP^[m] z)]
    refine ⟨by rw [Function.iterate_succ_apply']; exact s1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', pow_succ (2:ℕ) m, pow_mul]
      exact s2.trans (pow_le_pow_left₀ hw0 h2 2)
    · simp only [kD, kP', abs_mul]
      rw [pow_succ (3 / 2 : ℝ) m]
      have : |3 * (1 - (kP^[m] z) ^ 2) / 2| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> nlinarith
      rw [mul_comm]
      exact mul_le_mul h3 this (abs_nonneg _) (by positivity)

/-- The twelfth iterate and its derivative, kept irreducible so that elaboration never unfolds
the iterate. -/
@[irreducible] private def kP12 : ℝ → ℝ := kP^[12]
@[irreducible] private def kD12 : ℝ → ℝ := kD 12

private theorem kP12_hasDerivAt (z : ℝ) : HasDerivAt kP12 (kD12 z) z := by
  unfold kP12 kD12; exact kP_iter_hasDerivAt 12 z

private theorem kP12_continuous : Continuous kP12 :=
  continuous_iff_continuousAt.2 fun z => (kP12_hasDerivAt z).continuousAt

private theorem kD12_continuous : Continuous kD12 := by
  unfold kD12; exact kD_continuous 12

private theorem kP12_odd (z : ℝ) : kP12 (-z) = -kP12 z := by
  unfold kP12; exact kP_iter_odd 12 z

private theorem kP12_bound {z : ℝ} (hz : |z| ≤ 1) :
    |kP12 z| ≤ 1 ∧ 1 - (kP12 z) ^ 2 ≤ (1 - z ^ 2) ^ (2 ^ 12) ∧ |kD12 z| ≤ (3 / 2) ^ 12 := by
  unfold kP12 kD12; exact kP_iter_bound 12 hz

/-- Wallis-type bound. -/
private theorem wallis_sq_le (k : ℕ) :
    (∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * i + 2)) ^ 2 ≤ 1 / (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hq : 0 ≤ ((2 * (k : ℝ) + 1) / (2 * k + 2)) ^ 2 := sq_nonneg _
    calc _ ≤ 1 / (2 * k + 1) * ((2 * (k : ℝ) + 1) / (2 * k + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right ih hq
      _ ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_pow, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (k : ℝ)]

private theorem sin_pow_avg (k : ℕ) :
    ∫ s in (0 : ℝ)..1, Real.sin (2 * π * s) ^ (2 * k) =
      ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) / (2 * i + 2) := by
  have h1 : ∫ s in (0 : ℝ)..1, Real.sin (2 * π * s) ^ (2 * k) =
      (2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * k) := by
    have := intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ (2 * k))
      (a := 0) (b := 1) (c := 2 * π) (by positivity)
    simpa using this
  have h2 : ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * k) =
      2 * ∫ x in (0 : ℝ)..π, Real.sin x ^ (2 * k) := by
    have hc : Continuous fun x => Real.sin x ^ (2 * k) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have h3 : ∫ x in π..(2 * π), Real.sin x ^ (2 * k) = ∫ x in (0 : ℝ)..π, Real.sin x ^ (2 * k) := by
      have := intervalIntegral.integral_comp_add_right (fun x => Real.sin x ^ (2 * k))
        (a := 0) (b := π) π
      simp only [zero_add] at this
      rw [show 2 * π = π + π by ring, ← this]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [Real.sin_add_pi, pow_mul]
    rw [h3]; ring
  rw [h1, h2, integral_sin_pow_even]
  field_simp


/-- `cos 2πx` and `sin 2πx` on the circle. -/
private def cs (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).re
private def sn (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).im

private theorem fourier_one_coe (t : ℝ) :
    AddCircle.fourier 1 (t : UnitAddCircle) = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; ring

private theorem cs_coe (t : ℝ) : cs (t : UnitAddCircle) = Real.cos (2 * π * t) := by
  rw [cs, fourier_one_coe, Complex.exp_ofReal_mul_I_re]

private theorem sn_coe (t : ℝ) : sn (t : UnitAddCircle) = Real.sin (2 * π * t) := by
  rw [sn, fourier_one_coe, Complex.exp_ofReal_mul_I_im]

private theorem cs_continuous : Continuous cs :=
  Complex.continuous_re.comp (AddCircle.fourier 1).continuous
private theorem sn_continuous : Continuous sn :=
  Complex.continuous_im.comp (AddCircle.fourier 1).continuous

private theorem cs_sq_add_sn_sq (x : UnitAddCircle) : cs x ^ 2 + sn x ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [cs_coe, sn_coe, Real.cos_sq_add_sin_sq]

private theorem cs_half (x : UnitAddCircle) : cs (x + ((1 / 2 : ℝ) : UnitAddCircle)) = -cs x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change cs ((t : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)) = -cs (t : UnitAddCircle)
  rw [← AddCircle.coe_add, cs_coe, cs_coe, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring,
    Real.cos_add_pi]

/-- The witness field and its gradient (one space dimension). -/
def u1 (y : UnitAddTorus (Fin 1)) : ℝ := kP12 (cs (y 0))
def γ1 (y : UnitAddTorus (Fin 1)) (_j : Fin 1) : ℝ :=
  kD12 (cs (y 0)) * (-(2 * π) * sn (y 0))
def ε1 : ℝ := 1 / 1000000

theorem u1_continuous : Continuous u1 :=
  kP12_continuous.comp (cs_continuous.comp (continuous_apply 0))

theorem γ1_continuous : Continuous γ1 := by
  refine continuous_pi fun _ => ?_
  exact (kD12_continuous.comp (cs_continuous.comp (continuous_apply 0))).mul
    (continuous_const.mul (sn_continuous.comp (continuous_apply 0)))

theorem u1_grad (x v : Fin 1 → ℝ) :
    HasDerivAt (fun s : ℝ => u1 (torusProj (x + s • v))) (∑ j, γ1 (torusProj x) j * v j) 0 := by
  have hfun : (fun s : ℝ => u1 (torusProj (x + s • v))) =
      fun s => kP12 (Real.cos (2 * π * (x 0 + s * v 0))) := by
    funext s
    change kP12 (cs ((x 0 + s * v 0 : ℝ) : UnitAddCircle)) = _
    rw [cs_coe]
  rw [hfun]
  have hin : HasDerivAt (fun s : ℝ => 2 * π * (x 0 + s * v 0)) (2 * π * v 0) 0 := by
    have := (((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).const_add (x 0)).const_mul (2 * π)
    simpa using this
  have hcos := (Real.hasDerivAt_cos _).comp (0:ℝ) hin
  have h := (kP12_hasDerivAt _).comp (0:ℝ) hcos
  refine h.congr_deriv ?_
  simp [γ1, torusProj, cs_coe, sn_coe]
  ring

theorem u1_mean : ∫ y, u1 y = 0 := by
  set c : UnitAddTorus (Fin 1) := fun _ => ((1 / 2 : ℝ) : UnitAddCircle)
  have hshift : ∀ y, u1 (y + c) = -u1 y := by
    intro y; simp only [u1, Pi.add_apply, c, cs_half, kP12_odd]
  have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1)))) u1 c
  simp only [hshift, integral_neg] at h
  linarith

private theorem circle_integral (F : ℝ → ℝ) (hF : Continuous F) :
    ∫ y : UnitAddTorus (Fin 1), F (sn (y 0)) = ∫ s in (0 : ℝ)..1, F (Real.sin (2 * π * s)) := by
  have hmp := measurePreserving_eval (μ := fun _ : Fin 1 => (AddCircle.haarAddCircle :
    Measure UnitAddCircle)) 0
  have hg : Continuous fun x : UnitAddCircle => F (sn x) := hF.comp sn_continuous
  have h1 : ∫ y : UnitAddTorus (Fin 1), F (sn (y 0)) =
      ∫ x, F (sn x) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      hg.aestronglyMeasurable]
    rfl
  rw [h1, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [sn_coe]

/-- The bound on the double-well density used for the witness. -/
private def pot (z : ℝ) : ℝ := ((z ^ 2) ^ (2 ^ 12)) ^ 2 / 2

private theorem pot_eq (z : ℝ) : pot z = z ^ (2 * 8192) / 2 := by
  rw [pot, ← pow_mul, ← pow_mul]
  norm_num

private theorem pot_continuous : Continuous pot := by
  unfold pot; fun_prop

private theorem wallis_8192 :
    ∫ s in (0 : ℝ)..1, pot (Real.sin (2 * π * s)) ≤ 1 / 250 := by
  have h := sin_pow_avg 8192
  have hw := wallis_sq_le 8192
  simp only [pot_eq]
  rw [intervalIntegral.integral_div, h]
  have h0 : 0 ≤ ∏ i ∈ Finset.range 8192, (2 * (i : ℝ) + 1) / (2 * i + 2) :=
    Finset.prod_nonneg fun i _ => by positivity
  generalize (∏ i ∈ Finset.range 8192, (2 * (i : ℝ) + 1) / (2 * i + 2)) = W at h0 hw ⊢
  norm_num at hw ⊢
  nlinarith

/-- Energy bound for the witness, kept explicit for the shifted witness below. -/
theorem u1_energy_le : chTorusEnergy ε1 u1 γ1 ≤ ε1 ^ 2 / 2 * 1077400 + 1 / 250 := by
  have hpt : ∀ y : UnitAddTorus (Fin 1), ε1 ^ 2 / 2 * ∑ j, γ1 y j ^ 2 + (1 - u1 y ^ 2) ^ 2 / 2 ≤
      ε1 ^ 2 / 2 * 1077400 + pot (sn (y 0)) := by
    intro y
    have hcs : |cs (y 0)| ≤ 1 := by
      have := cs_sq_add_sn_sq (y 0)
      exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (sn (y 0))])
    obtain ⟨h1, h2, h3⟩ := kP12_bound hcs
    have hsn : sn (y 0) ^ 2 ≤ 1 := by nlinarith [cs_sq_add_sn_sq (y 0), sq_nonneg (cs (y 0))]
    have hg : ∑ j, γ1 y j ^ 2 ≤ 1077400 := by
      simp only [Fin.sum_univ_one, γ1]
      have hD : kD12 (cs (y 0)) ^ 2 ≤ ((3 / 2 : ℝ) ^ 12) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h4 : (2 * π) ^ 2 * sn (y 0) ^ 2 ≤ 64 := by
        have hpi : (2 * π) ^ 2 ≤ 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        nlinarith [sq_nonneg (sn (y 0))]
      have e : (kD12 (cs (y 0)) * (-(2 * π) * sn (y 0))) ^ 2 =
          kD12 (cs (y 0)) ^ 2 * ((2 * π) ^ 2 * sn (y 0) ^ 2) := by ring
      rw [e]
      calc kD12 (cs (y 0)) ^ 2 * ((2 * π) ^ 2 * sn (y 0) ^ 2)
          ≤ ((3 / 2 : ℝ) ^ 12) ^ 2 * 64 :=
            mul_le_mul hD h4 (by positivity) (by positivity)
        _ ≤ 1077400 := by norm_num
    have hpot : (1 - u1 y ^ 2) ^ 2 / 2 ≤ pot (sn (y 0)) := by
      have hsn' : 1 - cs (y 0) ^ 2 = sn (y 0) ^ 2 := by linarith [cs_sq_add_sn_sq (y 0)]
      rw [hsn'] at h2
      have h0 : 0 ≤ 1 - u1 y ^ 2 := by
        simp only [u1]; nlinarith [sq_abs (kP12 (cs (y 0))), abs_nonneg (kP12 (cs (y 0)))]
      have := pow_le_pow_left₀ h0 h2 2
      rw [pot]
      exact div_le_div_of_nonneg_right this (by norm_num)
    have hε : 0 ≤ ε1 ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hg hε
    linarith
  have hpc : Continuous (fun y : UnitAddTorus (Fin 1) => pot (sn (y 0))) :=
    pot_continuous.comp (sn_continuous.comp (continuous_apply 0))
  have hint1 : Integrable (fun y : UnitAddTorus (Fin 1) => pot (sn (y 0))) :=
    hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : Integrable (fun y : UnitAddTorus (Fin 1) => ε1 ^ 2 / 2 * 1077400 + pot (sn (y 0))) :=
    (continuous_const.add hpc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdens : Integrable (fun y : UnitAddTorus (Fin 1) =>
      ε1 ^ 2 / 2 * ∑ j, γ1 y j ^ 2 + (1 - u1 y ^ 2) ^ 2 / 2) := by
    have : Continuous (fun y : UnitAddTorus (Fin 1) =>
        ε1 ^ 2 / 2 * ∑ j, γ1 y j ^ 2 + (1 - u1 y ^ 2) ^ 2 / 2) := by
      have hγj : ∀ j, Continuous fun y => γ1 y j := fun j => (continuous_apply j).comp γ1_continuous
      exact (continuous_const.mul (continuous_finsetSum _ fun j _ => (hγj j).pow 2)).add
        (((continuous_const.sub (u1_continuous.pow 2)).pow 2).div_const 2)
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsin := circle_integral pot pot_continuous
  have hw := wallis_8192
  have hconst : ∫ _y : UnitAddTorus (Fin 1), ε1 ^ 2 / 2 * 1077400 = ε1 ^ 2 / 2 * 1077400 := by simp
  calc chTorusEnergy ε1 u1 γ1
      ≤ ∫ y : UnitAddTorus (Fin 1), (ε1 ^ 2 / 2 * 1077400 + pot (sn (y 0))) :=
        integral_mono hdens hint hpt
    _ = ε1 ^ 2 / 2 * 1077400 + ∫ s in (0 : ℝ)..1, pot (Real.sin (2 * π * s)) := by
        rw [integral_add (integrable_const _) hint1, hconst, hsin]
    _ ≤ ε1 ^ 2 / 2 * 1077400 + 1 / 250 := by linarith

theorem u1_energy : chTorusEnergy ε1 u1 γ1 ≤ 1 / 208 := by
  have := u1_energy_le
  simp only [ε1] at this ⊢; norm_num at this ⊢; linarith

/-- Non-vacuity of the general-mean interpolation (with `m = 0`). -/
example : ε1 ^ 2 * (1 - |(0 : ℝ)|) ^ 4 ≤ 139392 * (Fintype.card (Fin 1) : ℝ) ^ 3 *
    (chTorusEnergy ε1 u1 γ1 * torusHMinusOneNorm u1) ^ 2 :=
  chTorus_energy_length_interpolation_mean (by norm_num [ε1]) (by norm_num) u1 γ1 u1_continuous
    γ1_continuous u1_grad u1_mean (by norm_num; exact u1_energy)

/-- Non-vacuity of the general-mean coarsening theorem: the witness held fixed in time, observed
over the shortest admissible time window. -/
example :
    let κ : ℝ := ε1 * (1 - |(0 : ℝ)|) ^ 2 / (374 * (Fintype.card (Fin 1) : ℝ) ^ 2)
    let T : ℝ := 128 * torusHMinusOneNorm u1 ^ 3 / (3 * κ)
    3 * κ ^ 4 * T / 128 ≤ (∫ _t in (0 : ℝ)..T, chTorusEnergy ε1 u1 γ1 ^ 2) ^ 3 := by
  intro κ T
  have hκ : 0 < κ := by simp only [κ, ε1]; norm_num
  have hT : 0 ≤ T := by
    have := Real.sqrt_nonneg (∑' k : Fin 1 → ℤ, ‖mFourierCoeff (fun y => (u1 y : ℂ)) k‖ ^ 2 /
      (4 * π ^ 2 * ∑ j, ((k j : ℝ)) ^ 2))
    simp only [T, torusHMinusOneNorm]; positivity
  exact chTorus_coarsening_mean (by norm_num [ε1]) (by norm_num) hT (fun _ => u1) (fun _ => γ1)
    (fun _ => 0) (fun _ => 0) (fun _ _ => u1_continuous) (fun _ _ => γ1_continuous)
    (fun _ _ => u1_grad) (fun _ _ => u1_mean) continuous_const (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (fun _ _ => by norm_num) (by norm_num; exact u1_energy)
    (by
      show 128 * torusHMinusOneNorm u1 ^ 3 ≤ 3 * κ * T
      rw [show 3 * κ * T = 128 * torusHMinusOneNorm u1 ^ 3 by simp only [T]; field_simp])

/-! ### A witness with nonzero mean: `u₂ = u₁ + η`, `η = 10⁻⁴` -/

/-- The shift, which is the mean of `u₂`. -/
def η2 : ℝ := 1 / 10000

/-- The shifted witness; its gradient is still `γ₁`. -/
def u2 (y : UnitAddTorus (Fin 1)) : ℝ := u1 y + η2

theorem u2_continuous : Continuous u2 := u1_continuous.add continuous_const

theorem u2_grad (x v : Fin 1 → ℝ) :
    HasDerivAt (fun s : ℝ => u2 (torusProj (x + s • v))) (∑ j, γ1 (torusProj x) j * v j) 0 :=
  (u1_grad x v).add_const η2

theorem u2_mean : ∫ y, u2 y = η2 := by
  have h := integral_add (u1_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const (μ := (volume : Measure (UnitAddTorus (Fin 1)))) η2)
  simp only [u2]
  rw [h, u1_mean]
  simp

private theorem u1_abs_le (y : UnitAddTorus (Fin 1)) : |u1 y| ≤ 1 := by
  have hcs : |cs (y 0)| ≤ 1 := by
    have := cs_sq_add_sn_sq (y 0)
    exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (sn (y 0))])
  exact (kP12_bound hcs).1

/-- The shift costs at most `(2B + B²)/2` with `B = 2η + η²` in energy. -/
theorem u2_energy : chTorusEnergy ε1 u2 γ1 ≤ (1 - |η2|) ^ 3 / 208 := by
  set B : ℝ := 2 * η2 + η2 ^ 2 with hB
  have hpt : ∀ y : UnitAddTorus (Fin 1),
      ε1 ^ 2 / 2 * ∑ j, γ1 y j ^ 2 + (1 - u2 y ^ 2) ^ 2 / 2 ≤
        (ε1 ^ 2 / 2 * ∑ j, γ1 y j ^ 2 + (1 - u1 y ^ 2) ^ 2 / 2) + (2 * B + B ^ 2) / 2 := by
    intro y
    have h1 := u1_abs_le y
    have hz2 : u1 y ^ 2 ≤ 1 := by nlinarith [sq_abs (u1 y), abs_nonneg (u1 y)]
    have hzl : -1 ≤ u1 y := by linarith [neg_abs_le (u1 y)]
    have hzu : u1 y ≤ 1 := by linarith [le_abs_self (u1 y)]
    set A := 1 - u1 y ^ 2 with hA
    have hA0 : 0 ≤ A := by linarith
    have hA1 : A ≤ 1 := by nlinarith [sq_nonneg (u1 y)]
    have hη : η2 = 1 / 10000 := rfl
    have hC : 1 - u2 y ^ 2 = A - 2 * η2 * u1 y - η2 ^ 2 := by simp only [u2, hA]; ring
    have hCabs : |1 - u2 y ^ 2| ≤ A + B := by
      rw [hC, abs_le]; constructor <;> nlinarith
    have hsq : (1 - u2 y ^ 2) ^ 2 ≤ (A + B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hCabs 2
    have hB0 : 0 ≤ B := by rw [hB, hη]; norm_num
    nlinarith
  have hcont : ∀ f : UnitAddTorus (Fin 1) → ℝ, Continuous f →
      Continuous (fun y => ε1 ^ 2 / 2 * ∑ j, γ1 y j ^ 2 + (1 - f y ^ 2) ^ 2 / 2) := by
    intro f hf
    have hγj : ∀ j, Continuous fun y => γ1 y j := fun j => (continuous_apply j).comp γ1_continuous
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ => (hγj j).pow 2)).add
      (((continuous_const.sub (hf.pow 2)).pow 2).div_const 2)
  have hI : ∀ {g : UnitAddTorus (Fin 1) → ℝ}, Continuous g → Integrable g :=
    fun hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (hI (hcont u2 u2_continuous))
    ((hI (hcont u1 u1_continuous)).add (integrable_const ((2 * B + B ^ 2) / 2))) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (hI (hcont u1 u1_continuous)) (integrable_const _)] at hmono
  have hE1 := u1_energy_le
  have hconst : ∫ _y : UnitAddTorus (Fin 1), (2 * B + B ^ 2) / 2 = (2 * B + B ^ 2) / 2 := by simp
  rw [hconst] at hmono
  have hE2 : chTorusEnergy ε1 u2 γ1 ≤ ε1 ^ 2 / 2 * 1077400 + 1 / 250 + (2 * B + B ^ 2) / 2 := by
    unfold chTorusEnergy at hE1 ⊢
    linarith
  calc chTorusEnergy ε1 u2 γ1 ≤ ε1 ^ 2 / 2 * 1077400 + 1 / 250 + (2 * B + B ^ 2) / 2 := hE2
    _ ≤ (1 - |η2|) ^ 3 / 208 := by
        rw [hB]; simp only [ε1, η2]; norm_num

/-- Non-vacuity of the general-mean interpolation with the nonzero mean `m = 10⁻⁴`. -/
example : ε1 ^ 2 * (1 - |η2|) ^ 4 ≤ 139392 * (Fintype.card (Fin 1) : ℝ) ^ 3 *
    (chTorusEnergy ε1 u2 γ1 * torusHMinusOneNorm u2) ^ 2 :=
  chTorus_energy_length_interpolation_mean (by norm_num [ε1]) (by norm_num [η2]) u2 γ1
    u2_continuous γ1_continuous u2_grad u2_mean u2_energy

/-- Non-vacuity of the general-mean coarsening theorem with the nonzero mean `m = 10⁻⁴`: the
shifted witness held fixed in time over the shortest admissible window. -/
example :
    let κ : ℝ := ε1 * (1 - |η2|) ^ 2 / (374 * (Fintype.card (Fin 1) : ℝ) ^ 2)
    let T : ℝ := 128 * torusHMinusOneNorm u2 ^ 3 / (3 * κ)
    3 * κ ^ 4 * T / 128 ≤ (∫ _t in (0 : ℝ)..T, chTorusEnergy ε1 u2 γ1 ^ 2) ^ 3 := by
  intro κ T
  have hκ : 0 < κ := by simp only [κ, ε1, η2]; norm_num
  have hT : 0 ≤ T := by
    have := Real.sqrt_nonneg (∑' k : Fin 1 → ℤ, ‖mFourierCoeff (fun y => (u2 y : ℂ)) k‖ ^ 2 /
      (4 * π ^ 2 * ∑ j, ((k j : ℝ)) ^ 2))
    simp only [T, torusHMinusOneNorm]; positivity
  exact chTorus_coarsening_mean (by norm_num [ε1]) (by norm_num [η2]) hT (fun _ => u2)
    (fun _ => γ1) (fun _ => 0) (fun _ => 0) (fun _ _ => u2_continuous) (fun _ _ => γ1_continuous)
    (fun _ _ => u2_grad) (fun _ _ => u2_mean) continuous_const (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (fun _ _ => by norm_num) u2_energy
    (by
      show 128 * torusHMinusOneNorm u2 ^ 3 ≤ 3 * κ * T
      rw [show 3 * κ * T = 128 * torusHMinusOneNorm u2 ^ 3 by simp only [T]; field_simp])

end CoelestisTest.Microstructure.KohnOttoTorusGeneralMean
