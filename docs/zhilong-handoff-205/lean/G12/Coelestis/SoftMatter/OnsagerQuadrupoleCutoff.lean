import Coelestis.SoftMatter.OnsagerQuadrupoleSubspinodal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# PS-47 · The equal-energy trial on `[0, 1/2]` is a cutoff artefact

Theory: one-parameter quadrupolar family `1 + t P₂` with orientation entropy `S(t)` and
interaction gain `α t²`; the density is nonnegative for `-1 ≤ t ≤ 2`.

Result: if an amplitude `t ∈ (0, 1/2]` has the same free energy as the isotropic state at coupling
`α`, that is `S(t) = α t²`, then the admissible amplitude `1` has strictly negative free-energy
difference, `S(1) - α < 0`. So no ordered trial of amplitude at most `1/2` can be tied with the
isotropic state and be a minimizer over the admissible range.

Proof idea: `(1+s) log(1+s) ≥ s + s²/2 - s³/6 + s⁴/18` on `[-1/2, 1/2]` gives
`S(t)/t² ≥ 1/10 - t/105 + t²/210 ≥ 27/280`, while `S(1) = log 2 - 1 + 2√3 π/27 < 27/280`.
Catalogue id: PS-47. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- Quartic lower bound for the relative-entropy integrand on `[-1/2, 1/2]`. -/
theorem onsager_scalar_entropy_quartic_lower (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 18 ≤ (1 + s) * Real.log (1 + s) := by
  let F := fun x : ℝ =>
    (1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 18)
  let G := fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2 - (2 / 9) * x ^ 3
  let H := fun x : ℝ => (1 + x)⁻¹ - 1 + x - (2 / 3) * x ^ 2
  have hF (x : ℝ) (hx : 0 < 1 + x) : HasDerivAt F (G x) x := by
    have hLin := (hasDerivAt_id' x).const_add (1 : ℝ)
    have hE := (Real.hasDerivAt_mul_log hx.ne').comp x hLin
    have hX := hasDerivAt_id' x
    exact (hE.sub (((hX.add ((hX.pow 2).div_const 2)).sub ((hX.pow 3).div_const 6)).add
      ((hX.pow 4).div_const 18))).congr_deriv (by dsimp [G]; ring)
  have hG (x : ℝ) (hx : 0 < 1 + x) : HasDerivAt G (H x) x := by
    have hLin := (hasDerivAt_id' x).const_add (1 : ℝ)
    have hLog := (Real.hasDerivAt_log hx.ne').comp x hLin
    have hX := hasDerivAt_id' x
    exact (((hLog.sub hX).add ((hX.pow 2).div_const 2)).sub
      ((hX.pow 3).const_mul (2 / 9))).congr_deriv (by dsimp [H]; ring)
  have hConv : ConvexOn ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := G) (f'' := H) (convex_Icc _ _)
    · apply Continuous.continuousOn
      unfold F
      exact (Real.continuous_mul_log.comp
        (by fun_prop : Continuous (fun x : ℝ => 1 + x))).sub (by fun_prop)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF x (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hG x (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hPos : 0 < 1 + x := by linarith [hx.1]
      have hEq : H x = x ^ 2 * (1 - 2 * x) / (3 * (1 + x)) := by
        unfold H
        field_simp [hPos.ne'] <;> ring
      rw [hEq]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hx.2])) (by linarith)
  have hZero : F 0 = 0 := by norm_num [F]
  have hDerivZero : HasDerivAt F 0 0 := by simpa [G] using hF 0 (by norm_num)
  have hAtZero : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hNonneg : 0 ≤ F s := by
    rcases lt_trichotomy 0 s with h | h | h
    · have hSlope := hConv.le_slope_of_hasDerivAt hAtZero hs h hDerivZero
      simp only [slope_def_field, hZero, sub_zero] at hSlope
      linarith [(le_div_iff₀ h).mp hSlope]
    · rw [← h, hZero]
    · have hSlope := hConv.slope_le_of_hasDerivAt hs hAtZero h hDerivZero
      rw [slope_def_field, hZero] at hSlope
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hSlope]
  exact sub_nonneg.mp hNonneg

/-- Fourth isotropic moment of the quadrupole, `⟨P₂⁴⟩ = 3/35`. -/
theorem onsager_quadrupole_fourth_moment :
    (∫ x in (-1 : ℝ)..1, onsagerTrialQuadrupole x ^ 4 / 2) = 3 / 35 := by
  have hCont : Continuous (fun x : ℝ => onsagerTrialQuadrupole x ^ 4 / 2) := by
    unfold onsagerTrialQuadrupole
    fun_prop
  have hDeriv : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => 9 * y ^ 9 / 32 - 27 * y ^ 7 / 56 + 27 * y ^ 5 / 80 - y ^ 3 / 8 + y / 32)
      (onsagerTrialQuadrupole x ^ 4 / 2) x := by
    intro x
    have hX := hasDerivAt_id' x
    refine (((((((hX.fun_pow 9).const_mul 9).div_const 32).fun_sub
      (((hX.fun_pow 7).const_mul 27).div_const 56)).fun_add
      (((hX.fun_pow 5).const_mul 27).div_const 80)).fun_sub
      ((hX.fun_pow 3).div_const 8)).fun_add (hX.div_const 32)).congr_deriv ?_
    unfold onsagerTrialQuadrupole
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDeriv x)
    (hCont.intervalIntegrable _ _)]
  norm_num

/-- Entropy lower bound with a positive quartic term. -/
theorem onsager_quadrupole_entropy_quartic_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    t ^ 2 / 10 - t ^ 3 / 105 + t ^ 4 / 210 ≤ onsagerQuadrupoleEntropy t := by
  let P := onsagerTrialQuadrupole
  have hP : Continuous P := by unfold P onsagerTrialQuadrupole; fun_prop
  let F := fun x : ℝ => (1 + t * P x) * Real.log (1 + t * P x) / 2
  let A := fun x : ℝ => t * (P x / 2)
  let B := fun x : ℝ => (t ^ 2 / 2) * (P x ^ 2 / 2)
  let C := fun x : ℝ => (t ^ 3 / 6) * (P x ^ 3 / 2)
  let D := fun x : ℝ => (t ^ 4 / 18) * (P x ^ 4 / 2)
  have hF : Continuous F := by
    unfold F
    exact (Real.continuous_mul_log.comp
      (by fun_prop : Continuous (fun x : ℝ => 1 + t * P x))).div_const 2
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hLe : ∀ x ∈ Icc (-1 : ℝ) 1, A x + B x - C x + D x ≤ F x := by
    intro x hx
    have hxSq : x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)]
    have hP₀ : -1 ≤ P x := by unfold P onsagerTrialQuadrupole; nlinarith [sq_nonneg x]
    have hP₁ : P x ≤ 1 := by unfold P onsagerTrialQuadrupole; linarith
    have hTP : t * P x ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [mul_le_mul_of_nonneg_left hP₀ ht.1, ht.2],
        by linarith [mul_le_mul_of_nonneg_left hP₁ ht.1, ht.2]⟩
    have hScalar := onsager_scalar_entropy_quartic_lower (t * P x) hTP
    dsimp [F, A, B, C, D]
    nlinarith only [hScalar]
  have hm := maierSaupe_isotropic_moments
  change (∫ x in (-1 : ℝ)..1, P x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 2 / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 3 / 2) = 2 / 35 at hm
  have hm₄ : (∫ x in (-1 : ℝ)..1, P x ^ 4 / 2) = 3 / 35 := onsager_quadrupole_fourth_moment
  calc
    _ = ∫ x in (-1 : ℝ)..1, A x + B x - C x + D x := by
      rw [intervalIntegral.integral_add
          (((hA.fun_add hB).fun_sub hC).intervalIntegrable _ _) (hD.intervalIntegrable _ _),
        intervalIntegral.integral_sub ((hA.fun_add hB).intervalIntegrable _ _)
          (hC.intervalIntegrable _ _),
        intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
      unfold A B C D
      simp only [intervalIntegral.integral_const_mul, hm.1, hm.2.1, hm.2.2, hm₄]
      ring
    _ ≤ ∫ x in (-1 : ℝ)..1, F x :=
      intervalIntegral.integral_mono_on (by norm_num)
        ((((hA.fun_add hB).fun_sub hC).fun_add hD).intervalIntegrable _ _)
        (hF.intervalIntegrable _ _) hLe

private noncomputable def fullQuadrupolePrimitive (x : ℝ) : ℝ :=
  ((x + x ^ 3) / 2 * Real.log ((1 + 3 * x ^ 2) / 2) - x ^ 3 / 3 - 2 / 3 * x +
    2 * Real.sqrt 3 / 9 * Real.arctan (Real.sqrt 3 * x)) / 2

private theorem fullQuadrupolePrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt fullQuadrupolePrimitive
      ((1 + 1 * onsagerTrialQuadrupole x) * Real.log (1 + 1 * onsagerTrialQuadrupole x) / 2) x := by
  have hX := hasDerivAt_id' x
  have hPos : 0 < 1 + 3 * x ^ 2 := by positivity
  have hArg : (1 + 3 * x ^ 2) / 2 ≠ 0 := by positivity
  have hRoot : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hInner : HasDerivAt (fun y : ℝ => (1 + 3 * y ^ 2) / 2) (3 * x) x :=
    ((((hX.fun_pow 2).const_mul 3).const_add 1).div_const 2).congr_deriv (by norm_num; ring)
  have hPoly : HasDerivAt (fun y : ℝ => (y + y ^ 3) / 2) ((1 + 3 * x ^ 2) / 2) x :=
    ((hX.fun_add (hX.fun_pow 3)).div_const 2).congr_deriv (by norm_num)
  have hCube : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x :=
    ((hX.fun_pow 3).div_const 3).congr_deriv (by norm_num)
  have hLinear : HasDerivAt (fun y : ℝ => 2 / 3 * y) (2 / 3) x :=
    (hX.const_mul (2 / 3)).congr_deriv (by norm_num)
  have hArctan : HasDerivAt
      (fun y : ℝ => 2 * Real.sqrt 3 / 9 * Real.arctan (Real.sqrt 3 * y))
      ((2 / 3) / (1 + 3 * x ^ 2)) x := by
    refine (((Real.hasDerivAt_arctan (Real.sqrt 3 * x)).comp x
      (hX.const_mul (Real.sqrt 3))).const_mul (2 * Real.sqrt 3 / 9)).congr_deriv ?_
    rw [mul_pow, hRoot]
    calc 2 * Real.sqrt 3 / 9 * (1 / (1 + 3 * x ^ 2) * (Real.sqrt 3 * 1))
        = Real.sqrt 3 ^ 2 * (2 / 9) / (1 + 3 * x ^ 2) := by ring
      _ = (2 / 3) / (1 + 3 * x ^ 2) := by rw [hRoot]; norm_num
  have hWeight : 1 + 1 * onsagerTrialQuadrupole x = (1 + 3 * x ^ 2) / 2 := by
    unfold onsagerTrialQuadrupole
    ring
  rw [hWeight]
  refine (((((hPoly.fun_mul (hInner.log hArg)).fun_sub hCube).fun_sub hLinear).fun_add
    hArctan).div_const 2).congr_deriv ?_
  have hNe : (1 + 3 * x ^ 2) ≠ 0 := hPos.ne'
  field_simp <;> ring

/-- Closed form at amplitude one: `S(1) = log 2 - 1 + 2√3 π/27`. -/
theorem onsager_quadrupole_entropy_one :
    onsagerQuadrupoleEntropy 1 = Real.log 2 - 1 + 2 * Real.sqrt 3 * Real.pi / 27 := by
  have hWeight : ∀ x : ℝ, 1 + 1 * onsagerTrialQuadrupole x = (1 + 3 * x ^ 2) / 2 := fun x => by
    unfold onsagerTrialQuadrupole
    ring
  have hCont : Continuous (fun x : ℝ => (1 + 1 * onsagerTrialQuadrupole x) *
      Real.log (1 + 1 * onsagerTrialQuadrupole x) / 2) := by
    have hQ : Continuous onsagerTrialQuadrupole := by unfold onsagerTrialQuadrupole; fun_prop
    exact (Real.continuous_mul_log.comp
      (by fun_prop : Continuous (fun x : ℝ => 1 + 1 * onsagerTrialQuadrupole x))).div_const 2
  unfold onsagerQuadrupoleEntropy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => fullQuadrupolePrimitive_hasDerivAt x) (hCont.intervalIntegrable _ _)]
  unfold fullQuadrupolePrimitive
  rw [show Real.sqrt 3 * -1 = -Real.sqrt 3 by ring, mul_one (Real.sqrt 3), Real.arctan_neg,
    Real.arctan_sqrt_three, show ((1 : ℝ) + 3 * 1 ^ 2) / 2 = 2 by norm_num,
    show ((1 : ℝ) + 3 * (-1) ^ 2) / 2 = 2 by norm_num]
  ring

/-- Numerical upper bound `S(1) < 27/280`. -/
theorem onsager_quadrupole_entropy_one_lt : onsagerQuadrupoleEntropy 1 < 27 / 280 := by
  rw [onsager_quadrupole_entropy_one]
  have hLog := Real.log_two_lt_d9
  have hπ := Real.pi_lt_d4
  have hRoot : Real.sqrt 3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hProd : Real.sqrt 3 * Real.pi < 1.7321 * 3.1416 :=
    mul_lt_mul'' hRoot hπ (Real.sqrt_nonneg _) Real.pi_pos.le
  norm_num at hLog hProd ⊢
  linarith

/-- **Cutoff artefact.** A tie with the isotropic state at an amplitude in `(0, 1/2]` implies that
amplitude `1` has strictly lower free energy than both. -/
theorem onsager_quadrupole_tie_not_minimal {α t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hTie : onsagerQuadrupoleEntropy t - α * t ^ 2 = 0) :
    onsagerQuadrupoleEntropy 1 - α * 1 ^ 2 < 0 := by
  have hLower := onsager_quadrupole_entropy_quartic_lower t ⟨ht.le, ht'⟩
  have hSq : 0 < t ^ 2 := pow_pos ht 2
  have hRatio : 1 / 10 - t / 105 + t ^ 2 / 210 ≤ α := by
    have h : (1 / 10 - t / 105 + t ^ 2 / 210) * t ^ 2 ≤ α * t ^ 2 := by
      calc (1 / 10 - t / 105 + t ^ 2 / 210) * t ^ 2
          = t ^ 2 / 10 - t ^ 3 / 105 + t ^ 4 / 210 := by ring
        _ ≤ onsagerQuadrupoleEntropy t := hLower
        _ = α * t ^ 2 := by linarith
    exact le_of_mul_le_mul_right h hSq
  have hPoly : (27 / 280 : ℝ) ≤ 1 / 10 - t / 105 + t ^ 2 / 210 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - t) (by linarith : (0 : ℝ) ≤ 3 / 2 - t)]
  have hOne := onsager_quadrupole_entropy_one_lt
  linarith

end Coelestis.SoftMatter
