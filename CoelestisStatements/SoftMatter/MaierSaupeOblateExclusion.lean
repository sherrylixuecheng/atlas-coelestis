import CoelestisStatements.SoftMatter.MaierSaupeContinuumCoexistence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# PS-14 · Oblate exclusion in the signed uniaxial field problem

Integration of the derivative of u P₂(u)^(n+1) gives a recurrence for
the angular moments. The mean is zero and every higher odd moment is
strictly positive. In the integrated exponential series, the even terms
agree at opposite fields, while the odd terms favor the prolate field.
Thus at fixed field magnitude the prolate free energy is strictly lower.
At the existing continuum coexistence coupling the scalar minimizers
remain global over all real fields. The full biaxial tensor problem is
outside this result.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open Filter MeasureTheory Set

/-- Uniform polar-cosine moment of the angular quadrupole. -/
noncomputable def maierSaupePolarMoment (n : ℕ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, ((3 * u ^ 2 - 1) / 2) ^ n / 2

private noncomputable def polarP₂ (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- The integrated derivative of u P₂^(n+1) gives the moment recurrence. -/
theorem maierSaupe_polar_moment_recurrence (n : ℕ) :
    (2 * ((n : ℝ) + 1) + 1) * maierSaupePolarMoment (n + 1) +
      ((n : ℝ) + 1) * maierSaupePolarMoment n = 1 := by
  let A : ℝ := 2 * ((n : ℝ) + 1) + 1
  let B : ℝ := (n : ℝ) + 1
  let F := fun u : ℝ => u / 2 * polarP₂ u ^ (n + 1)
  have hc (j : ℕ) : Continuous (fun u => polarP₂ u ^ j / 2) := by
    unfold polarP₂
    fun_prop
  have hF (u : ℝ) : HasDerivAt F
      (A * (polarP₂ u ^ (n + 1) / 2) + B * (polarP₂ u ^ n / 2)) u := by
    have hp : HasDerivAt polarP₂ (3 * u) u := by
      unfold polarP₂
      exact ((((hasDerivAt_id u).pow 2).const_mul 3).sub_const 1 |>.div_const 2).congr_deriv
        (by dsimp; ring)
    apply (((hasDerivAt_id u).div_const 2).mul (hp.pow (n + 1))).congr_deriv
    simp only [id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    dsimp only [A, B]
    rw [pow_succ]
    simp only [polarP₂, Pi.mul_apply, Pi.pow_apply]
    ring
  have hA := (hc (n + 1)).const_mul A
  have hB := (hc n).const_mul B
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((hA.add hB).intervalIntegrable (-1) 1)
  rw [intervalIntegral.integral_add (hA.intervalIntegrable (-1) 1) (hB.intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hpos : polarP₂ 1 = 1 := by norm_num [polarP₂]
  have hneg : polarP₂ (-1) = 1 := by norm_num [polarP₂]
  have hend : F 1 - F (-1) = 1 := by norm_num [F, hpos, hneg]
  simpa only [A, B, maierSaupePolarMoment, polarP₂, hend] using h

private theorem maierSaupe_polar_first_moment : maierSaupePolarMoment 1 = 0 := by
  simpa [maierSaupePolarMoment] using maierSaupe_isotropic_moments.1

/-- All odd moments are nonnegative. From the third moment onward they are positive. -/
theorem maierSaupe_polar_odd_moment (m : ℕ) :
    0 ≤ maierSaupePolarMoment (2 * m + 1) ∧
      (0 < m → 0 < maierSaupePolarMoment (2 * m + 1)) := by
  induction m with
  | zero => simp [maierSaupe_polar_first_moment]
  | succ m ih =>
    let p : ℝ := (2 * m + 1 : ℕ)
    let O := maierSaupePolarMoment (2 * m + 1)
    let E := maierSaupePolarMoment (2 * m + 1 + 1)
    let N := maierSaupePolarMoment (2 * m + 1 + 1 + 1)
    have hA := maierSaupe_polar_moment_recurrence (2 * m + 1)
    have hB := maierSaupe_polar_moment_recurrence (2 * m + 1 + 1)
    push_cast at hB
    change (2 * (p + 1) + 1) * E + (p + 1) * O = 1 at hA
    have hB' : (2 * (p + 2) + 1) * N + (p + 2) * E = 1 := by
      convert hB using 1 <;> dsimp [p, N, E] <;> push_cast <;> ring
    have hp : 0 < p := by dsimp [p]; positivity
    have hEO : (2 * (p + 1) + 1) * E ≤ 1 := by
      linarith only [hA, mul_nonneg (show 0 ≤ p + 1 by positivity) ih.1]
    have hE : (p + 2) * E < 1 := by
      by_cases hE : 0 ≤ E
      · rcases eq_or_lt_of_le hE with hzero | hpos
        · rw [← hzero, mul_zero]
          norm_num
        · exact (mul_lt_mul_of_pos_right (by linarith : p + 2 < 2 * (p + 1) + 1) hpos).trans_le hEO
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hE)).trans_lt (by norm_num)
    have hN : 0 < N := by
      have hprod : 0 < (2 * (p + 2) + 1) * N := by linarith only [hB', hE]
      by_contra! hn
      exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
    have he : 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 := by omega
    rw [he]
    exact ⟨hN.le, fun _ => hN⟩

private theorem maierSaupe_angular_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / n.factorial * maierSaupePolarMoment n) (maierSaupeAngularZ x) := by
  have hExp (t : ℝ) : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  let F := fun (n : ℕ) (u : ℝ) => (x * polarP₂ u) ^ n / n.factorial / 2
  let B := fun n : ℕ => |x| ^ n / n.factorial / 2
  have hB := (hExp |x|).div_const (2 : ℝ)
  have hF : HasSum (fun n : ℕ => ∫ u in (-1 : ℝ)..1, F n u) (maierSaupeAngularZ x) := by
    change HasSum (fun n : ℕ => ∫ u in (-1 : ℝ)..1, F n u)
      (∫ u in (-1 : ℝ)..1, Real.exp (x * polarP₂ u) / 2)
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => B n)
    · intro n
      have hc : Continuous (F n) := by unfold F polarP₂; fun_prop
      exact hc.aestronglyMeasurable
    · intro n
      filter_upwards with u hu
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have huSq : u ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u + 1 by linarith [hu.1])]
      have hp : |polarP₂ u| ≤ 1 := by
        unfold polarP₂
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg u], by linarith⟩
      have hxu : |x * polarP₂ u| ≤ |x| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg x)
      dsimp only [F, B]
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)),
        abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxu n) (by positivity))
        (by norm_num)
    · exact Eventually.of_forall fun _ _ => hB.summable
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun u _ => (hExp (x * polarP₂ u)).div_const (2 : ℝ)
  have he (n : ℕ) : (∫ u in (-1 : ℝ)..1, F n u) =
      x ^ n / n.factorial * maierSaupePolarMoment n := by
    have hpt (u : ℝ) : F n u = (x ^ n / n.factorial) * (polarP₂ u ^ n / 2) := by
      dsimp only [F]
      rw [mul_pow]
      ring
    simp_rw [hpt]
    simp only [intervalIntegral.integral_const_mul, maierSaupePolarMoment, polarP₂]
  simpa only [he] using hF

/-- With positive field magnitude, the prolate partition function strictly exceeds the oblate one. -/
theorem maierSaupe_angularZ_neg_lt (x : ℝ) (hx : 0 < x) :
    maierSaupeAngularZ (-x) < maierSaupeAngularZ x := by
  let a := fun (s : ℝ) (n : ℕ) => s ^ n / n.factorial * maierSaupePolarMoment n
  have hSum (s : ℝ) : HasSum (a s) (maierSaupeAngularZ s) := maierSaupe_angular_exp_hasSum s
  have hle (n : ℕ) : a (-x) n ≤ a x n := by
    rcases Nat.even_or_odd n with hn | hn
    · dsimp only [a]
      rw [hn.neg_pow] <;> exact le_rfl
    · obtain ⟨m, hm⟩ := hn
      have hM : 0 ≤ maierSaupePolarMoment n := by
        rw [hm]
        exact (maierSaupe_polar_odd_moment m).1
      dsimp only [a]
      rw [(show Odd n from ⟨m, hm⟩).neg_pow]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (neg_le_self (pow_nonneg hx.le _)) (by positivity)) hM
  have hs : a (-x) 3 < a x 3 := by
    have hM : 0 < maierSaupePolarMoment 3 := (maierSaupe_polar_odd_moment 1).2 (by decide)
    have hx3 : 0 < x ^ 3 := pow_pos hx _
    dsimp only [a]
    rw [(by decide : Odd (3 : ℕ)).neg_pow]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
      (by linarith only [hx3]) (by positivity)) hM
  rw [← (hSum (-x)).tsum_eq, ← (hSum x).tsum_eq]
  exact Summable.tsum_lt_tsum hle hs (hSum (-x)).summable (hSum x).summable

private theorem maierSaupe_angularZ_pos_of_field (x : ℝ) : 0 < maierSaupeAngularZ x := by
  let f := fun u : ℝ => Real.exp (x * polarP₂ u) / 2
  have hf : Continuous f := by unfold f polarP₂; fun_prop
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hf.continuousOn
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (intervalIntegrable_const (μ := volume) (c := f u)) (hf.intervalIntegrable (-1) 1) (fun v hv => hu hv)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  exact lt_of_lt_of_le (by dsimp [f]; positivity) h

/-- Every negative field has strictly higher free energy than its positive reflection. -/
theorem maierSaupe_oblate_field_energy_gt (b x : ℝ) (hx : x < 0) :
    b * (-x) ^ 2 - Real.log (maierSaupeAngularZ (-x)) <
      b * x ^ 2 - Real.log (maierSaupeAngularZ x) := by
  have h := maierSaupe_angularZ_neg_lt (-x) (neg_pos.mpr hx)
  rw [neg_neg] at h
  rw [neg_sq]
  exact sub_lt_sub_left (Real.log_lt_log (maierSaupe_angularZ_pos_of_field x) h) _

/-- Coexistence is global over signed uniaxial fields, and no negative field minimizes there. -/
theorem maierSaupe_signed_uniaxial_coexistence :
    let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
      (∀ x, 0 ≤ F b x) ∧ (∀ x < 0, 0 < F b x) := by
  obtain ⟨b, y, hb, hy, hzero, hyZero, hF, _, _⟩ := maierSaupe_continuum_prolate_coexistence
  have hneg (x : ℝ) (hx : x < 0) :
      0 < b * x ^ 2 - Real.log (maierSaupeAngularZ x) :=
    (hF (-x) (neg_nonneg.mpr hx.le)).trans_lt (maierSaupe_oblate_field_energy_gt b x hx)
  refine ⟨b, y, hb, hy, hzero, hyZero, fun x => ?_, hneg⟩
  exact (le_or_gt 0 x).elim (hF x) (fun hx => (hneg x hx).le)

end Coelestis.SoftMatter
