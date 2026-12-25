import Coelestis.SoftMatter.OnsagerSphericalQuadrupoleGain
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# PS-13 · A quadrupolar trial below its isotropic quadratic threshold

The dimensionless free-energy difference in the one-parameter density
1+t P₂ is its entropy minus the quadrupolar interaction gain αt²,
where α is cπL²D/160 for the prescribed hard-rod kernel. The positive
third isotropic moment of P₂ enters entropy with a negative coefficient.
An explicit upper bound on the fourth-order remainder gives a winning
positive trial at α=199/2000, below the quadrupolar quadratic threshold
1/10. Minimization of the entropy-to-amplitude ratio over amplitudes in
[0, 1/2] gives one coupling at which the isotropic state and an ordered trial
have equal free energy at fixed concentration. This is not two-phase
coexistence: no pressure or chemical-potential balance is shown, and 1/2 is a
cutoff (larger admissible amplitudes do better). Catalogue id: PS-47 (parent
PS-13). Global minimization over arbitrary orientation densities is separate.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- Orientation entropy of a single quadrupolar trial relative to isotropy. -/
noncomputable def onsagerQuadrupoleEntropy (t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    (1 + t * onsagerTrialQuadrupole x) * Real.log (1 + t * onsagerTrialQuadrupole x) / 2

/-- Pair excluded volume of the quadrupolar family for hard rods of length L and diameter D. -/
noncomputable def onsagerQuadrupolePairAt (L D t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 + t * onsagerTrialQuadrupole x) / 2 *
    (∫ θ in (0 : ℝ)..Real.pi, (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
      (1 + t * ((∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
        (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi))))

/-- Cubic upper entropy bound with a uniform quartic remainder. -/
theorem onsager_scalar_entropy_upper (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 + s) * Real.log (1 + s) ≤ s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 6 := by
  let D := Icc (-1 / 2 : ℝ) (1 / 2)
  let f := fun x : ℝ =>
    x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 6 - (1 + x) * Real.log (1 + x)
  let f' := fun x : ℝ => 1 + x - x ^ 2 / 2 + (2 / 3) * x ^ 3 - (Real.log (1 + x) + 1)
  let f'' := fun x : ℝ => 1 - x + 2 * x ^ 2 - (1 + x)⁻¹
  have hLin (x : ℝ) : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
    (hasDerivAt_id' x).const_add 1
  have hF (x : ℝ) (hx : 0 < 1 + x) : HasDerivAt f (f' x) x := by
    have hX := hasDerivAt_id' x
    have hP := (((hX.add ((hX.pow 2).div_const 2)).sub ((hX.pow 3).div_const 6)).add
      ((hX.pow 4).div_const 6))
    have hE := (Real.hasDerivAt_mul_log hx.ne').comp x (hLin x)
    exact (hP.sub hE).congr_deriv (by dsimp [f']; ring)
  have hF' (x : ℝ) (hx : 0 < 1 + x) : HasDerivAt f' (f'' x) x := by
    have hX := hasDerivAt_id' x
    have hP := (((hLin x).sub ((hX.pow 2).div_const 2)).add ((hX.pow 3).const_mul (2 / 3)))
    have hE := ((Real.hasDerivAt_log hx.ne').comp x (hLin x)).add_const 1
    exact (hP.sub hE).congr_deriv (by dsimp [f'']; ring)
  have hConv : ConvexOn ℝ D f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc _ _)
    · apply Continuous.continuousOn
      unfold f
      exact (by fun_prop : Continuous (fun x : ℝ => x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 6)).sub
        ((Real.continuous_mul_log.comp (by fun_prop : Continuous (fun x : ℝ => 1 + x))))
    · intro x hx
      rw [show interior D = Ioo (-1 / 2 : ℝ) (1 / 2) by exact interior_Icc] at hx
      exact (hF x (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [show interior D = Ioo (-1 / 2 : ℝ) (1 / 2) by exact interior_Icc] at hx
      exact (hF' x (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [show interior D = Ioo (-1 / 2 : ℝ) (1 / 2) by exact interior_Icc] at hx
      have hPos : 0 < 1 + x := by linarith [hx.1]
      have hEq : f'' x = x ^ 2 * (1 + 2 * x) / (1 + x) := by
        dsimp [f'']
        field_simp [hPos.ne'] <;> ring
      rw [hEq]
      exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hx.1])) hPos.le
  have hZero : f 0 = 0 := by norm_num [f]
  have hDerivZero : HasDerivAt f 0 0 := by simpa [f'] using hF 0 (by norm_num)
  have hAtZero : (0 : ℝ) ∈ D := by norm_num [D]
  have hNonneg : 0 ≤ f s := by
    rcases lt_trichotomy 0 s with h | h | h
    · have hSlope := hConv.le_slope_of_hasDerivAt hAtZero hs h hDerivZero
      simp only [slope_def_field, hZero, sub_zero] at hSlope
      exact (div_nonneg_iff.mp hSlope).elim And.left (fun hn => (not_le_of_gt h hn.2).elim)
    · rw [← h, hZero]
    · have hSlope := hConv.slope_le_of_hasDerivAt hs hAtZero h hDerivZero
      rw [slope_def_field, hZero] at hSlope
      have hPos : 0 < (0 : ℝ) - s := sub_pos.mpr h
      linarith [(div_le_iff₀ hPos).mp hSlope]
  exact sub_nonneg.mp hNonneg

/-- The integrated cubic term uses the exact third quadrupolar moment. -/
theorem onsager_quadrupole_entropy_upper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    onsagerQuadrupoleEntropy t ≤ t ^ 2 / 10 - t ^ 3 / 105 + t ^ 4 / 30 := by
  let P := onsagerTrialQuadrupole
  have hp : Continuous P := by unfold P onsagerTrialQuadrupole; fun_prop
  let F := fun x : ℝ => (1 + t * P x) * Real.log (1 + t * P x) / 2
  let A := fun x : ℝ => t * (P x / 2)
  let B := fun x : ℝ => (t ^ 2 / 2 + t ^ 4 / 6) * (P x ^ 2 / 2)
  let C := fun x : ℝ => (t ^ 3 / 6) * (P x ^ 3 / 2)
  have hF : Continuous F := by unfold F; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hLe : ∀ x ∈ Icc (-1 : ℝ) 1, F x ≤ A x + B x - C x := by
    intro x hx
    have hxSq : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)]
    have hP₀ : -1 ≤ P x := by unfold P onsagerTrialQuadrupole; nlinarith [sq_nonneg x]
    have hP₁ : P x ≤ 1 := by unfold P onsagerTrialQuadrupole; linarith
    have hTP : t * P x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hP₀ ht.1, ht.2],
        by linarith [mul_le_mul_of_nonneg_left hP₁ ht.1, ht.2]⟩
    have hSquared : P x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP₁) (by linarith : 0 ≤ 1 + P x)]
    have hFourth : P x ^ 4 ≤ P x ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hSquared (sq_nonneg (P x))]
    have hScalar := onsager_scalar_entropy_upper (t * P x) hTP
    dsimp [F, A, B, C]
    nlinarith only [hScalar, mul_le_mul_of_nonneg_left hFourth (pow_nonneg ht.1 4)]
  have hm := maierSaupe_isotropic_moments
  change (∫ x in (-1 : ℝ)..1, P x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 2 / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 3 / 2) = 2 / 35 at hm
  calc
    _ ≤ ∫ x in (-1 : ℝ)..1, A x + B x - C x :=
      intervalIntegral.integral_mono_on (by norm_num) (hF.intervalIntegrable _ _)
        (((hA.add hB).sub hC).intervalIntegrable _ _) hLe
    _ = _ := by
      rw [intervalIntegral.integral_sub ((hA.fun_add hB).intervalIntegrable _ _)
        (hC.intervalIntegrable _ _), intervalIntegral.integral_add
          (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
      unfold A B C
      simp only [intervalIntegral.integral_const_mul, hm.1, hm.2.1, hm.2.2]
      ring

/-- A positive quadrupolar trial wins strictly below the isotropic quadratic threshold. -/
theorem onsager_quadrupole_subspinodal :
    (199 / 2000 : ℝ) < 1 / 10 ∧
      onsagerQuadrupoleEntropy (1 / 10) - (199 / 2000) * (1 / 10) ^ 2 < 0 := by
  refine ⟨by norm_num, ?_⟩
  have h := onsager_quadrupole_entropy_upper (1 / 10) (by norm_num)
  linarith

/-- The hard-rod quadratic gain is exact throughout the quadrupolar family. -/
theorem onsager_quadrupole_pair_at (L D t : ℝ) :
    onsagerQuadrupolePairAt L D t =
      Real.pi * L ^ 2 * D / 2 - (Real.pi * L ^ 2 * D / 80) * t ^ 2 := by
  let P := onsagerTrialQuadrupole
  let C := Real.pi * L ^ 2 * D / 2
  let B := Real.pi * L ^ 2 * D / 16
  let K := fun θ : ℝ => (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2)
  let F := fun θ : ℝ => K θ * P (Real.cos θ)
  have hP : Continuous P := by unfold P onsagerTrialQuadrupole; fun_prop
  have hK : Continuous K := by unfold K; fun_prop
  have hF : Continuous F := by unfold F; fun_prop
  have hInner (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      (∫ θ in (0 : ℝ)..Real.pi, K θ *
        (1 + t * ((∫ φ in (0 : ℝ)..(2 * Real.pi), P
          (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi)))) =
        C - B * t * P x := by
    have hSq : 0 ≤ 1 - x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)]
    have hUnit : x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 = 1 := by
      rw [Real.sq_sqrt hSq]
      ring
    calc
      _ = ∫ θ in (0 : ℝ)..Real.pi, K θ + (t * P x) * F θ := by
        apply intervalIntegral.integral_congr
        intro θ _
        change K θ * (1 + t * ((∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
          (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi))) = _
        rw [onsager_quadrupole_azimuth_average x _ θ hUnit]
        unfold F P
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hK.intervalIntegrable _ _)
          ((hF.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
        have hFInt : (∫ θ in (0 : ℝ)..Real.pi, F θ) = -B :=
          by simpa only [F, K, P, onsagerTrialQuadrupole, B, neg_div] using onsager_quadrupole_excluded_volume L D
        have hKInt : (∫ θ in (0 : ℝ)..Real.pi, K θ) = C :=
          onsager_isotropic_excluded_volume L D
        rw [hFInt, hKInt]
        ring
  have hm := maierSaupe_isotropic_moments
  change (∫ x in (-1 : ℝ)..1, P x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 2 / 2) = 1 / 5 ∧ _ at hm
  let U := fun x => ((C - B) * t) * (P x / 2)
  let V := fun x => (B * t ^ 2) * (P x ^ 2 / 2)
  have hU : Continuous U := by unfold U; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  calc
    _ = ∫ x in (-1 : ℝ)..1, C / 2 + U x - V x := by
      unfold onsagerQuadrupolePairAt
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      change (1 + t * P x) / 2 * (∫ θ in (0 : ℝ)..Real.pi, K θ *
        (1 + t * ((∫ φ in (0 : ℝ)..(2 * Real.pi), P
          (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi)))) = _
      rw [hInner x hx]
      unfold U V
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (((continuous_const (y := C / 2)).fun_add hU).intervalIntegrable _ _)
        (hV.intervalIntegrable _ _),
        intervalIntegral.integral_add intervalIntegrable_const (hU.intervalIntegrable _ _)]
      unfold U V
      simp only [intervalIntegral.integral_const_mul, hm.1, hm.2.1,
        intervalIntegral.integral_const, smul_eq_mul]
      unfold C B
      ring

/-- The explicit subthreshold trial lowers the actual hard-rod free energy. -/
theorem onsager_hard_rod_subspinodal (c L D : ℝ) (hC : c * (Real.pi * L ^ 2 * D) = 398 / 25) :
    c * (Real.pi * L ^ 2 * D) < 16 ∧
      onsagerQuadrupoleEntropy (1 / 10) + c / 2 * onsagerQuadrupolePairAt L D (1 / 10) <
        c / 2 * onsagerQuadrupolePairAt L D 0 := by
  refine ⟨by rw [hC]; norm_num, ?_⟩
  rw [onsager_quadrupole_pair_at, onsager_quadrupole_pair_at]
  have hEnergy :
      c / 2 * (Real.pi * L ^ 2 * D / 80 * (1 / 10 : ℝ) ^ 2) =
        (199 / 2000 : ℝ) * (1 / 10 : ℝ) ^ 2 := by
    calc
      _ = (c * (Real.pi * L ^ 2 * D)) / 160 * (1 / 10 : ℝ) ^ 2 := by ring
      _ = _ := by rw [hC]; norm_num

  rw [mul_sub, mul_sub, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, mul_zero, sub_zero, hEnergy]
  linarith only [onsager_quadrupole_subspinodal.2]

/-- The cubic entropy polynomial is a lower bound on the same regular interval. -/
theorem onsager_scalar_entropy_lower (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    s + s ^ 2 / 2 - s ^ 3 / 6 ≤ (1 + s) * Real.log (1 + s) := by
  let F := fun x : ℝ => (1 + x) * Real.log (1 + x) - (x + x ^ 2 / 2 - x ^ 3 / 6)
  let G := fun x : ℝ => Real.log (1 + x) - x + x ^ 2 / 2
  let H := fun x : ℝ => (1 + x)⁻¹ - 1 + x
  have hF (x : ℝ) (hx : 0 < 1 + x) : HasDerivAt F (G x) x := by
    have hLin := (hasDerivAt_id' x).const_add (1 : ℝ)
    have hE := (Real.hasDerivAt_mul_log hx.ne').comp x hLin
    have hX := hasDerivAt_id' x
    exact (hE.sub ((hX.add ((hX.pow 2).div_const 2)).sub ((hX.pow 3).div_const 6))).congr_deriv
      (by dsimp [G]; ring)
  have hG (x : ℝ) (hx : 0 < 1 + x) : HasDerivAt G (H x) x := by
    have hLin := (hasDerivAt_id' x).const_add (1 : ℝ)
    have hLog := (Real.hasDerivAt_log hx.ne').comp x hLin
    have hX := hasDerivAt_id' x
    exact ((hLog.sub hX).add ((hX.pow 2).div_const 2)).congr_deriv (by dsimp [H]; ring)
  have hConv : ConvexOn ℝ (Icc (-1 / 2 : ℝ) (1 / 2)) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := G) (f'' := H) (convex_Icc _ _)
    · apply Continuous.continuousOn
      unfold F
      exact ((Real.continuous_mul_log.comp (by fun_prop : Continuous (fun x : ℝ => 1 + x)))).sub (by fun_prop)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hF x (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hG x (by linarith [hx.1])).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hPos : 0 < 1 + x := by linarith [hx.1]
      rw [show H x = x ^ 2 / (1 + x) by unfold H; field_simp [hPos.ne'] <;> ring]
      positivity
  have hZero : F 0 = 0 := by norm_num [F]
  have hDerivZero : HasDerivAt F 0 0 := by simpa [G] using hF 0 (by norm_num)
  have hAtZero : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  apply sub_nonneg.mp
  change 0 ≤ F s
  rcases lt_trichotomy 0 s with h | h | h
  · have hSlope := hConv.le_slope_of_hasDerivAt hAtZero hs h hDerivZero
    simp only [slope_def_field, hZero, sub_zero] at hSlope
    linarith [(le_div_iff₀ h).mp hSlope]
  · rw [← h, hZero]
  · have hSlope := hConv.slope_le_of_hasDerivAt hs hAtZero h hDerivZero
    rw [slope_def_field, hZero] at hSlope
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hSlope]

/-- A matching lower estimate controls the entropy-to-amplitude ratio near isotropy. -/
theorem onsager_quadrupole_entropy_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    t ^ 2 / 10 - t ^ 3 / 105 ≤ onsagerQuadrupoleEntropy t := by
  let P := onsagerTrialQuadrupole
  have hp : Continuous P := by unfold P onsagerTrialQuadrupole; fun_prop
  let F := fun x : ℝ => (1 + t * P x) * Real.log (1 + t * P x) / 2
  let A := fun x : ℝ => t * (P x / 2)
  let B := fun x : ℝ => (t ^ 2 / 2) * (P x ^ 2 / 2)
  let C := fun x : ℝ => (t ^ 3 / 6) * (P x ^ 3 / 2)
  have hF : Continuous F := by unfold F; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hLe : ∀ x ∈ Icc (-1 : ℝ) 1, A x + B x - C x ≤ F x := by
    intro x hx
    have hxSq : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)]
    have hP₀ : -1 ≤ P x := by unfold P onsagerTrialQuadrupole; nlinarith [sq_nonneg x]
    have hP₁ : P x ≤ 1 := by unfold P onsagerTrialQuadrupole; linarith
    have hTP : t * P x ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hP₀ ht.1, ht.2],
        by linarith [mul_le_mul_of_nonneg_left hP₁ ht.1, ht.2]⟩
    have hScalar := onsager_scalar_entropy_lower (t * P x) hTP
    dsimp [F, A, B, C]
    nlinarith only [hScalar]
  have hm := maierSaupe_isotropic_moments
  change (∫ x in (-1 : ℝ)..1, P x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 2 / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, P x ^ 3 / 2) = 2 / 35 at hm
  calc
    _ = ∫ x in (-1 : ℝ)..1, A x + B x - C x := by
      rw [intervalIntegral.integral_sub ((hA.fun_add hB).intervalIntegrable _ _)
        (hC.intervalIntegrable _ _), intervalIntegral.integral_add
          (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
      unfold A B C
      simp only [intervalIntegral.integral_const_mul, hm.1, hm.2.1, hm.2.2]
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num)
      (((hA.add hB).sub hC).intervalIntegrable _ _) (hF.intervalIntegrable _ _) hLe

/-- At one coupling below `1/10`, the isotropic state and an ordered trial of amplitude in
`[1/100, 1/2]` have equal free energy and both minimize over amplitudes in `[0, 1/2]`. The name
is historical: this is not two-phase coexistence. -/
theorem onsager_quadrupole_coexistence :
    ∃ α t : ℝ, 0 < α ∧ α < 1 / 10 ∧ t ∈ Icc (1 / 100) (1 / 2) ∧
      onsagerQuadrupoleEntropy t - α * t ^ 2 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ onsagerQuadrupoleEntropy s - α * s ^ 2) ∧
      (∀ s ∈ Ioo (0 : ℝ) (1 / 100), 0 < onsagerQuadrupoleEntropy s - α * s ^ 2) := by
  let R := fun s : ℝ => onsagerQuadrupoleEntropy s / s ^ 2
  let S := Icc (1 / 100 : ℝ) (1 / 2)
  have hEntropy : Continuous onsagerQuadrupoleEntropy := by
    unfold onsagerQuadrupoleEntropy
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry onsagerTrialQuadrupole
    fun_prop
  have hRatio : ContinuousOn R S := hEntropy.continuousOn.div
    ((continuous_id.pow 2).continuousOn) (fun s hs =>
      pow_ne_zero 2 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 100) hs.1).ne')
  have hWitness : (1 / 10 : ℝ) ∈ S := by norm_num [S]
  obtain ⟨t, ht, hMin⟩ := isCompact_Icc.exists_isMinOn ⟨1 / 10, hWitness⟩ hRatio
  have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by
    have h := ht.1
    change (1 / 100 : ℝ) ≤ t at h
    linarith, ht.2⟩
  have htPos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 100) ht.1
  have hα : R t < 199 / 2000 := (hMin hWitness).trans_lt <|
    (div_lt_iff₀ (by norm_num)).mpr (sub_neg.mp onsager_quadrupole_subspinodal.2)
  have hLower (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (hsp : 0 < s) :
      1 / 10 - s / 105 ≤ R s := by
    apply (le_div_iff₀ (pow_pos hsp 2)).mpr
    convert onsager_quadrupole_entropy_lower s hs using 1 <;> ring
  have hGap (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (1 / 100)) :
      0 < onsagerQuadrupoleEntropy s - R t * s ^ 2 := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ (pow_pos hs.1 2)).mp
    have hLarge : (199 / 2000 : ℝ) < 1 / 10 - s / 105 := by linarith [hs.2]
    exact hα.trans (hLarge.trans_le (hLower s ⟨hs.1.le, by linarith [hs.2]⟩ hs.1))
  refine ⟨R t, t, ?_, hα.trans (by norm_num), ht, ?_, ?_, hGap⟩
  · have h := hLower t ht' htPos
    linarith [ht'.2]
  · unfold R
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 htPos.ne'), sub_self]
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · simp [onsagerQuadrupoleEntropy]
    · by_cases h : s < 1 / 100
      · exact (hGap s ⟨hsp, h⟩).le
      · exact sub_nonneg.mpr ((le_div_iff₀ (pow_pos hsp 2)).mp (hMin ⟨le_of_not_gt h, hs.2⟩))

end Coelestis.SoftMatter
