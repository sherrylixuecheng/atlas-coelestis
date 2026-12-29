import Coelestis.GeneralRelativity.KruskalSzekeres
import Coelestis.GeneralRelativity.KillingOrbits
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# GR-22 · The normalized Schwarzschild Killing generator on the future Kruskal horizon

For positive Schwarzschild mass, the exterior time-translation field extends as
`K = (X,T,0,0)/(4M)` in the actual Kruskal metric. The exterior chart map fixes this
normalization, and the coordinate Killing equation holds on the regular chart domain.

On the right future sheet `T = X > 0`, the field is nonzero, null and normal to the sheet.
The lowered covariant-acceleration relation gives `∇_K K = (1/(4M)) K` there. The theorem
concerns this local horizon sheet away from the angular axis.

Catalogue id: GR-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Real Set

namespace Coelestis.GeneralRelativity

/-- The Schwarzschild time-translation field in Kruskal coordinates. -/
noncomputable def schwarzschildKruskalTimeKilling (M : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 1 / (4 * M), y 0 / (4 * M), 0, 0]

private theorem kruskal_scaled_sinh_derivative (A d x : ℝ) :
    HasDerivAt (fun t : ℝ => A * sinh (t / d)) (A * cosh (x / d) / d) x := by
  have hScale : HasDerivAt (fun t : ℝ => t / d) (1 / d) x := by
    simpa using (hasDerivAt_id' x).div_const d
  have hOuter : HasDerivAt sinh (cosh (x / d)) (x / d) := Real.hasDerivAt_sinh _
  have h := (hOuter.comp x hScale).const_mul A
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_assoc] using h

private theorem kruskal_scaled_cosh_derivative (A d x : ℝ) :
    HasDerivAt (fun t : ℝ => A * cosh (t / d)) (A * sinh (x / d) / d) x := by
  have hScale : HasDerivAt (fun t : ℝ => t / d) (1 / d) x := by
    simpa using (hasDerivAt_id' x).div_const d
  have hOuter : HasDerivAt cosh (sinh (x / d)) (x / d) := Real.hasDerivAt_cosh _
  have h := (hOuter.comp x hScale).const_mul A
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, mul_assoc] using h

/-- The actual exterior chart map sends the Schwarzschild time-coordinate vector to the
normalized Kruskal boost. -/
theorem schwarzschild_time_translation_kruskal_exterior {M : ℝ} (hM : 0 < M)
    {y : Fin 4 → ℝ} (hy : y ∈ Lightlike.schU M) :
    kruskalExt M y ∈ kruskalRight ∧
    HasDerivAt (fun t : ℝ => kruskalExt M ![t, y 1, y 2, y 3])
      (schwarzschildKruskalTimeKilling M (kruskalExt M y)) (y 0) := by
  refine ⟨(kruskalExt_bijOn hM).1 hy, ?_⟩
  apply hasDerivAt_pi.mpr
  intro j
  let A := √(y 1 / (2 * M) - 1) * Real.exp (y 1 / (4 * M))
  fin_cases j
  · exact kruskal_scaled_sinh_derivative A (4 * M) (y 0)
  · exact kruskal_scaled_cosh_derivative A (4 * M) (y 0)
  · exact hasDerivAt_const (y 0) (y 2)
  · exact hasDerivAt_const (y 0) (y 3)

private theorem kruskal_time_killing_component_derivative (M : ℝ) (y z : Fin 4 → ℝ)
    (j : Fin 4) :
    fderiv ℝ (fun x => schwarzschildKruskalTimeKilling M x j) y z =
      schwarzschildKruskalTimeKilling M z j := by
  have hCoord (k : Fin 4) :
      fderiv ℝ (fun x : Fin 4 → ℝ => x k / (4 * M)) y z = z k / (4 * M) := by
    have h := Lightlike.hasFDerivAt_coord k ((hasDerivAt_id' (y k)).div_const (4 * M))
    rw [h.fderiv]
    simp [div_eq_mul_inv, mul_comm]
  fin_cases j <;> simp [schwarzschildKruskalTimeKilling, hCoord]

set_option maxHeartbeats 500000 in
private theorem kruskal_metric_derivative_along_time_killing {M : ℝ} (hM : 0 < M)
    {y : Fin 4 → ℝ} (hy : y ∈ kruskalDomain) (i j : Fin 4) :
    fderiv ℝ (fun z => kruskalMetric M z i j) y (schwarzschildKruskalTimeKilling M y) = 0 := by
  let K := schwarzschildKruskalTimeKilling M y
  let line (s : ℝ) := y + s • K
  let w := y 1 ^ 2 - y 0 ^ 2
  have hLine : HasDerivAt line K 0 := by
    simpa only [id_eq, one_smul] using
      HasDerivAt.const_add y ((hasDerivAt_id (0 : ℝ)).smul_const K)
  have hLineZero : line 0 = y := by simp [line]
  have hLineCoord (k : Fin 4) : HasDerivAt (fun s => line s k) (K k) 0 :=
    hasDerivAt_pi.mp hLine k
  have hW : HasDerivAt (fun s => line s 1 ^ 2 - line s 0 ^ 2) 0 0 := by
    refine (((hLineCoord 1).pow 2).sub ((hLineCoord 0).pow 2)).congr_deriv ?_
    simp [hLineZero, K, schwarzschildKruskalTimeKilling]
    <;> ring
  have hw : -1 < w := kruskalDomain_w hy
  have hRadius : HasDerivAt (fun s => kruskalR M (line s 1 ^ 2 - line s 0 ^ 2)) 0 0 := by
    have hR := (kruskalR_hasDerivAt hM hw).comp_of_eq 0 hW (by simp [hLineZero, w])
    simpa only [Function.comp_def, mul_zero] using hR
  have hRadiusPos : 0 < kruskalR M w := (kruskalR_spec hM hw).1
  have hFdiff : DifferentiableAt ℝ (kruskalF M) (kruskalR M w) := by
    unfold kruskalF
    have hQuotient : DifferentiableAt ℝ (fun r : ℝ => 32 * M ^ 3 / r) (kruskalR M w) :=
      (differentiableAt_const (c := 32 * M ^ 3)).div differentiableAt_id hRadiusPos.ne'
    have hExp : DifferentiableAt ℝ (fun r : ℝ => Real.exp (-r / (2 * M))) (kruskalR M w) :=
      (differentiableAt_id.neg.div_const (2 * M)).exp
    exact hQuotient.mul hExp
  have hFline : HasDerivAt
      (fun s => kruskalF M (kruskalR M (line s 1 ^ 2 - line s 0 ^ 2))) 0 0 := by
    have hF := hFdiff.hasDerivAt.comp_of_eq 0 hRadius (by simp [hLineZero, w])
    simpa only [Function.comp_def, mul_zero] using hF
  have hSin : HasDerivAt (fun s => Real.sin (line s 2)) 0 0 := by
    have hK2 : K 2 = 0 := rfl
    have hConst : (fun s : ℝ => Real.sin (line s 2)) = fun _ => Real.sin (y 2) := by
      funext s
      change Real.sin (y 2 + s * K 2) = Real.sin (y 2)
      rw [hK2, mul_zero, add_zero]
    rw [hConst]
    exact hasDerivAt_const 0 (Real.sin (y 2))
  have hMetricLine : HasDerivAt (fun s => kruskalMetric M (line s) i j) 0 0 := by
    by_cases hij : i = j
    · subst j
      fin_cases i
      · change HasDerivAt (-(fun s : ℝ =>
            kruskalF M (kruskalR M (line s 1 ^ 2 - line s 0 ^ 2)))) 0 0
        simpa only [neg_zero] using hFline.neg
      · simpa [kruskalMetric, kruskalD] using hFline
      · change HasDerivAt ((fun s : ℝ => kruskalR M (line s 1 ^ 2 - line s 0 ^ 2)) ^ 2) 0 0
        simpa only [mul_zero] using hRadius.pow 2
      · change HasDerivAt ((fun s : ℝ => kruskalR M (line s 1 ^ 2 - line s 0 ^ 2)) ^ 2 *
            (fun s : ℝ => sin (line s 2)) ^ 2) 0 0
        simpa only [mul_zero, zero_mul, add_zero] using (hRadius.pow 2).mul (hSin.pow 2)
    · simpa [kruskalMetric, hij] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hDiff := Lightlike.differentiableAt_of_contDiffOn
    ((isCoordMetric_kruskal hM).smooth i j) kruskalDomain_open hy
  have hMetricChain : HasDerivAt (fun s => kruskalMetric M (line s) i j)
      (fderiv ℝ (fun z => kruskalMetric M z i j) y K) 0 :=
    hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hLineZero.symm
  exact hMetricChain.deriv.symm.trans hMetricLine.deriv

/-- The normalized boost satisfies the coordinate Killing equation of the actual Kruskal metric. -/
theorem schwarzschild_kruskal_time_killing {M : ℝ} (hM : 0 < M) {y : Fin 4 → ℝ}
    (hy : y ∈ kruskalDomain) :
    IsCoordKillingAt (kruskalMetric M) (schwarzschildKruskalTimeKilling M) y := by
  intro j k
  rw [kruskal_metric_derivative_along_time_killing hM hy, zero_add]
  simp only [kruskal_time_killing_component_derivative]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, kruskalMetric, kruskalD, Matrix.diagonal_apply,
      schwarzschildKruskalTimeKilling, Pi.single_apply] <;> ring

/-- On the right future sheet, the actual normalized Killing field is a nonzero null normal
with nonaffinity `1/(4M)`. The final statement is the lowered form of its covariant
acceleration equation. -/
theorem schwarzschild_kruskal_future_horizon_nonaffinity {M : ℝ} (hM : 0 < M)
    {y : Fin 4 → ℝ} (hy : y ∈ kruskalDomain) (hSheet : y 0 = y 1) (hFuture : 0 < y 0) :
    let K := schwarzschildKruskalTimeKilling M y
    kruskalR M (y 1 ^ 2 - y 0 ^ 2) = 2 * M ∧ K ≠ 0 ∧ K 0 = K 1 ∧
    (∀ z : Fin 4 → ℝ, z 0 = z 1 →
      ∑ i, ∑ j, kruskalMetric M y i j * K i * z j = 0) ∧
    IsLoweredGeodesicAt (kruskalMetric M) y K
      (fun i => fderiv ℝ (fun x => schwarzschildKruskalTimeKilling M x i) y K -
        (1 / (4 * M)) * K i) := by
  intro K
  have hK01 : K 0 = K 1 := by
    simp [K, schwarzschildKruskalTimeKilling, hSheet]
  have hK2 : K 2 = 0 := rfl
  have hK3 : K 3 = 0 := rfl
  have hRadius : kruskalR M (y 1 ^ 2 - y 0 ^ 2) = 2 * M := by
    rw [hSheet, sub_self, ← kruskalH_two_M hM]
    exact kruskalR_kruskalH hM (by positivity)
  have hNonzero : K ≠ 0 := by
    intro hZero
    have h := congrFun hZero (0 : Fin 4)
    have hFutureX : 0 < y 1 := hSheet ▸ hFuture
    have hKPos : 0 < K 0 := div_pos hFutureX (by positivity)
    exact hKPos.ne' h
  have hNormal (z : Fin 4 → ℝ) (hz : z 0 = z 1) :
      ∑ i, ∑ j, kruskalMetric M y i j * K i * z j = 0 := by
    simp [Fin.sum_univ_four, kruskalMetric, Matrix.diagonal_apply, kruskalD,
      hK01, hK2, hK3, hz] <;> ring
  refine ⟨hRadius, hNonzero, hK01, hNormal, ?_⟩
  let acceleration (i : Fin 4) :=
    fderiv ℝ (fun x => schwarzschildKruskalTimeKilling M x i) y K - (1 / (4 * M)) * K i
  have hAcceleration : acceleration = 0 := by
    funext i
    simp only [acceleration, kruskal_time_killing_component_derivative]
    fin_cases i <;>
      simp [K, schwarzschildKruskalTimeKilling, hSheet, div_eq_mul_inv] <;> ring
  have hOff (j k : Fin 4) (hjk : j ≠ k) :
      fderiv ℝ (fun z => kruskalMetric M z j k) y = 0 := by
    simp [kruskalMetric, hjk]
  have hOpp : fderiv ℝ (fun z => kruskalMetric M z 0 0) y =
      -fderiv ℝ (fun z => kruskalMetric M z 1 1) y := by
    change fderiv ℝ (-(fun z : Fin 4 → ℝ =>
      kruskalF M (kruskalR M (z 1 ^ 2 - z 0 ^ 2)))) y =
      -fderiv ℝ (fun z : Fin 4 → ℝ => kruskalF M (kruskalR M (z 1 ^ 2 - z 0 ^ 2))) y
    rw [fderiv_neg]
  change IsLoweredGeodesicAt (kruskalMetric M) y K acceleration
  rw [hAcceleration]
  intro i
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [metricChristoffelLower_contract]
  have hAlong (j : Fin 4) :
      fderiv ℝ (fun z => kruskalMetric M z i j) y K = 0 :=
    kruskal_metric_derivative_along_time_killing hM hy i j
  simp [hAlong, Fin.sum_univ_four, hOff, hOpp, hK01, hK2, hK3] <;> ring

end Coelestis.GeneralRelativity
