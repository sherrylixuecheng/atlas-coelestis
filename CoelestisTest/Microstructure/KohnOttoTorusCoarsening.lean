import Coelestis.Microstructure.KohnOttoTorusCoarsening

/-!
# Tests for MK-15 · Kohn–Otto coarsening on the `d`-torus

Known answers: the energy of the zero field is `1/2` and its `Ḣ⁻¹` norm is `0`.
Non-vacuity: a smooth mean-zero one-dimensional profile `u = P^[8](cos 2πx)` with
`P z = (3z - z³)/2` and interface width `ε = 10⁻⁴` satisfies every hypothesis of the
interpolation theorem, including `E ≤ 1/48` (bounded with a Wallis product). The same profile,
held fixed in time, satisfies every hypothesis of the coarsening theorem. The witness
(`u0`, `γ0`, `ε0` and its properties) is public so that later MK-15 tests can reuse it.
-/

set_option autoImplicit false

open MeasureTheory UnitAddTorus Set Real
open Coelestis.Microstructure

noncomputable section

namespace CoelestisTest.Microstructure.KohnOttoTorusCoarsening

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Known answer: the zero field has energy `1/2` (the double well at `u = 0`). -/
example (ε : ℝ) : chTorusEnergy (d := Fin 2) ε (fun _ => 0) (fun _ _ => 0) = 1 / 2 := by
  simp [chTorusEnergy]

/-- Known answer: the zero field has zero `Ḣ⁻¹` norm. -/
example : torusHMinusOneNorm (d := Fin 2) (fun _ => 0) = 0 := by
  simp [torusHMinusOneNorm, mFourierCoeff]

/-- One step of the sharpening map. -/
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
def u0 (y : UnitAddTorus (Fin 1)) : ℝ := kP^[8] (cs (y 0))
def γ0 (y : UnitAddTorus (Fin 1)) (_j : Fin 1) : ℝ :=
  kD 8 (cs (y 0)) * (-(2 * π) * sn (y 0))
def ε0 : ℝ := 1 / 10000

theorem u0_continuous : Continuous u0 :=
  (kP_iter_continuous 8).comp (cs_continuous.comp (continuous_apply 0))

theorem γ0_continuous : Continuous γ0 := by
  refine continuous_pi fun _ => ?_
  exact ((kD_continuous 8).comp (cs_continuous.comp (continuous_apply 0))).mul
    (continuous_const.mul (sn_continuous.comp (continuous_apply 0)))

theorem u0_grad (x v : Fin 1 → ℝ) :
    HasDerivAt (fun s : ℝ => u0 (torusProj (x + s • v))) (∑ j, γ0 (torusProj x) j * v j) 0 := by
  have hfun : (fun s : ℝ => u0 (torusProj (x + s • v))) =
      fun s => kP^[8] (Real.cos (2 * π * (x 0 + s * v 0))) := by
    funext s
    change kP^[8] (cs ((x 0 + s * v 0 : ℝ) : UnitAddCircle)) = _
    rw [cs_coe]
  rw [hfun]
  have hin : HasDerivAt (fun s : ℝ => 2 * π * (x 0 + s * v 0)) (2 * π * v 0) 0 := by
    have := (((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).const_add (x 0)).const_mul (2 * π)
    simpa using this
  have hcos := (Real.hasDerivAt_cos _).comp (0:ℝ) hin
  have h := (kP_iter_hasDerivAt 8 _).comp (0:ℝ) hcos
  refine h.congr_deriv ?_
  simp [γ0, torusProj, cs_coe, sn_coe]
  ring

theorem u0_mean : ∫ y, u0 y = 0 := by
  set c : UnitAddTorus (Fin 1) := fun _ => ((1 / 2 : ℝ) : UnitAddCircle)
  have hshift : ∀ y, u0 (y + c) = -u0 y := by
    intro y; simp only [u0, Pi.add_apply, c, cs_half, kP_iter_odd]
  have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin 1)))) u0 c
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
private def pot (z : ℝ) : ℝ := ((z ^ 2) ^ (2 ^ 8)) ^ 2 / 2

private theorem pot_eq (z : ℝ) : pot z = z ^ (2 * 512) / 2 := by
  rw [pot, ← pow_mul, ← pow_mul]
  norm_num

private theorem pot_continuous : Continuous pot := by
  unfold pot; fun_prop

private theorem wallis_512 :
    ∫ s in (0 : ℝ)..1, pot (Real.sin (2 * π * s)) ≤ 1 / 64 := by
  have h := sin_pow_avg 512
  have hw := wallis_sq_le 512
  simp only [pot_eq]
  rw [intervalIntegral.integral_div, h]
  have h0 : 0 ≤ ∏ i ∈ Finset.range 512, (2 * (i : ℝ) + 1) / (2 * i + 2) :=
    Finset.prod_nonneg fun i _ => by positivity
  generalize (∏ i ∈ Finset.range 512, (2 * (i : ℝ) + 1) / (2 * i + 2)) = W at h0 hw ⊢
  norm_num at hw ⊢
  nlinarith

theorem u0_energy : chTorusEnergy ε0 u0 γ0 ≤ 1 / 48 := by
  have hpt : ∀ y : UnitAddTorus (Fin 1), ε0 ^ 2 / 2 * ∑ j, γ0 y j ^ 2 + (1 - u0 y ^ 2) ^ 2 / 2 ≤
      ε0 ^ 2 / 2 * 42048 + pot (sn (y 0)) := by
    intro y
    have hcs : |cs (y 0)| ≤ 1 := by
      have := cs_sq_add_sn_sq (y 0)
      exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (sn (y 0))])
    obtain ⟨h1, h2, h3⟩ := kP_iter_bound 8 hcs
    have hsn : sn (y 0) ^ 2 ≤ 1 := by nlinarith [cs_sq_add_sn_sq (y 0), sq_nonneg (cs (y 0))]
    have hg : ∑ j, γ0 y j ^ 2 ≤ 42048 := by
      simp only [Fin.sum_univ_one, γ0]
      have hD : kD 8 (cs (y 0)) ^ 2 ≤ ((3 / 2 : ℝ) ^ 8) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h4 : (2 * π) ^ 2 * sn (y 0) ^ 2 ≤ 64 := by
        have hpi : (2 * π) ^ 2 ≤ 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        nlinarith [sq_nonneg (sn (y 0))]
      have e : (kD 8 (cs (y 0)) * (-(2 * π) * sn (y 0))) ^ 2 =
          kD 8 (cs (y 0)) ^ 2 * ((2 * π) ^ 2 * sn (y 0) ^ 2) := by ring
      rw [e]
      calc kD 8 (cs (y 0)) ^ 2 * ((2 * π) ^ 2 * sn (y 0) ^ 2)
          ≤ ((3 / 2 : ℝ) ^ 8) ^ 2 * 64 :=
            mul_le_mul hD h4 (by positivity) (by positivity)
        _ ≤ 42048 := by norm_num
    have hpot : (1 - u0 y ^ 2) ^ 2 / 2 ≤ pot (sn (y 0)) := by
      have hsn' : 1 - cs (y 0) ^ 2 = sn (y 0) ^ 2 := by linarith [cs_sq_add_sn_sq (y 0)]
      rw [hsn'] at h2
      have h0 : 0 ≤ 1 - u0 y ^ 2 := by
        simp only [u0]; nlinarith [sq_abs (kP^[8] (cs (y 0))), abs_nonneg (kP^[8] (cs (y 0)))]
      have := pow_le_pow_left₀ h0 h2 2
      rw [pot]
      exact div_le_div_of_nonneg_right this (by norm_num)
    have hε : 0 ≤ ε0 ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hg hε
    linarith
  have hpc : Continuous (fun y : UnitAddTorus (Fin 1) => pot (sn (y 0))) :=
    pot_continuous.comp (sn_continuous.comp (continuous_apply 0))
  have hint1 : Integrable (fun y : UnitAddTorus (Fin 1) => pot (sn (y 0))) :=
    hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint : Integrable (fun y : UnitAddTorus (Fin 1) => ε0 ^ 2 / 2 * 42048 + pot (sn (y 0))) :=
    (continuous_const.add hpc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdens : Integrable (fun y : UnitAddTorus (Fin 1) =>
      ε0 ^ 2 / 2 * ∑ j, γ0 y j ^ 2 + (1 - u0 y ^ 2) ^ 2 / 2) := by
    have : Continuous (fun y : UnitAddTorus (Fin 1) =>
        ε0 ^ 2 / 2 * ∑ j, γ0 y j ^ 2 + (1 - u0 y ^ 2) ^ 2 / 2) := by
      have hγj : ∀ j, Continuous fun y => γ0 y j := fun j => (continuous_apply j).comp γ0_continuous
      exact (continuous_const.mul (continuous_finsetSum _ fun j _ => (hγj j).pow 2)).add
        (((continuous_const.sub (u0_continuous.pow 2)).pow 2).div_const 2)
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsin := circle_integral pot pot_continuous
  have hw := wallis_512
  have hconst : ∫ _y : UnitAddTorus (Fin 1), ε0 ^ 2 / 2 * 42048 = ε0 ^ 2 / 2 * 42048 := by simp
  calc chTorusEnergy ε0 u0 γ0
      ≤ ∫ y : UnitAddTorus (Fin 1), (ε0 ^ 2 / 2 * 42048 + pot (sn (y 0))) :=
        integral_mono hdens hint hpt
    _ = ε0 ^ 2 / 2 * 42048 + ∫ s in (0 : ℝ)..1, pot (Real.sin (2 * π * s)) := by
        rw [integral_add (integrable_const _) hint1, hconst, hsin]
    _ ≤ 1 / 48 := by
        simp only [ε0]; norm_num; linarith

/-- Non-vacuity: all hypotheses of the interpolation theorem hold for the witness, and the
theorem then gives a positive lower bound on its `Ḣ⁻¹` norm. -/
example : ε0 ^ 2 ≤ 6936 * (Fintype.card (Fin 1) : ℝ) ^ 3 *
    (chTorusEnergy ε0 u0 γ0 * torusHMinusOneNorm u0) ^ 2 :=
  chTorus_energy_length_interpolation (by norm_num [ε0]) u0 γ0 u0_continuous γ0_continuous
    u0_grad u0_mean u0_energy

/-- Non-vacuity of the coarsening theorem: the witness held fixed in time, observed over the
shortest admissible time window. -/
example :
    let κ : ℝ := ε0 / (84 * (Fintype.card (Fin 1) : ℝ) ^ 2)
    let T : ℝ := 128 * torusHMinusOneNorm u0 ^ 3 / (3 * κ)
    3 * κ ^ 4 * T / 128 ≤ (∫ _t in (0 : ℝ)..T, chTorusEnergy ε0 u0 γ0 ^ 2) ^ 3 := by
  intro κ T
  have hκ : 0 < κ := by simp only [κ, ε0]; norm_num
  have hT : 0 ≤ T := by
    have := Real.sqrt_nonneg (∑' k : Fin 1 → ℤ, ‖mFourierCoeff (fun y => (u0 y : ℂ)) k‖ ^ 2 /
      (4 * π ^ 2 * ∑ j, ((k j : ℝ)) ^ 2))
    simp only [T, torusHMinusOneNorm]; positivity
  exact chTorus_coarsening (by norm_num [ε0]) hT (fun _ => u0) (fun _ => γ0) (fun _ => 0)
    (fun _ => 0) (fun _ _ => u0_continuous) (fun _ _ => γ0_continuous) (fun _ _ => u0_grad)
    (fun _ _ => u0_mean) continuous_const (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (fun _ _ => by norm_num) u0_energy
    (by
      show 128 * torusHMinusOneNorm u0 ^ 3 ≤ 3 * κ * T
      rw [show 3 * κ * T = 128 * torusHMinusOneNorm u0 ^ 3 by simp only [T]; field_simp])

end CoelestisTest.Microstructure.KohnOttoTorusCoarsening
