import Coelestis.Elasticity.DislocationPileUpExtentLimit

/-!
# EA-13 · Hall–Petch asymptotic at actual discrete threshold extents

For the single-slip ordered pile-up with N=n+1 mobile dislocations and a
pinned leader, positive pair coefficient A, and a prescribed positive
critical leading stress τ★, set the applied drive to τ★/(N+1). The
pinned-leader force theorem counts all N+1 dislocations and gives the
critical leading stress exactly. Let d_N be the actual distance from the
pin to the last mobile dislocation at this threshold. Then d_N tends to
infinity and τ_N √d_N tends to √(2Aτ★).

Rescaling positions by τ_N/A gives the unit-coefficient equilibrium.
Its sharp extent-per-mobile-count limit supplies the dimensional Hall–Petch
coefficient. The result concerns resolved shear along the actual discrete
threshold sequence. The leading-stress criterion is a model assumption.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The applied drive giving critical leading stress for n+1 mobile sites
and one pinned leader. -/
noncomputable def discretePileUpThresholdDrive (τstar : ℝ) (n : ℕ) : ℝ :=
  τstar / ((n : ℝ) + 1 + 1)

private lemma threshold_drive_pos (τstar : ℝ) (hτstar : 0 < τstar) (n : ℕ) :
    0 < discretePileUpThresholdDrive τstar n := by
  unfold discretePileUpThresholdDrive
  positivity

private lemma pileUp_unit_rescaling {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (i : Fin (n + 2)) :
    discretePileUpDrive (fun j => (τ / A) * (x j - x 0)) 1 1 i =
      discretePileUpDrive x A τ i / τ := by
  let y (j : Fin (n + 2)) := (τ / A) * (x j - x 0)
  have hdiff (j : Fin (n + 2)) : y i - y j = (τ / A) * (x i - x j) := by unfold y; ring
  have hterm (j : Fin (n + 2)) : 1 / (y i - y j) = (A / (x i - x j)) / τ := by
    rw [hdiff]
    by_cases h : x i = x j
    · simp [h]
    · field_simp [hA.ne', hτ.ne', sub_ne_zero.mpr h]
  change discretePileUpDrive y 1 1 i = _
  unfold discretePileUpDrive
  simp_rw [hterm]
  rw [← Finset.sum_div, sub_div, div_self hτ.ne']

/-- The single-slip Hall–Petch asymptotic along the actual finite threshold
equilibria. -/
theorem discretePileUp_hallPetch_threshold_limit (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τstar : ℝ) (hA : 0 < A) (hτstar : 0 < τstar)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 →
      discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) i = 0) :
    (∀ n, discretePileUpDrive (x n) A (discretePileUpThresholdDrive τstar n) 0 = τstar) ∧
      Tendsto (fun n => discretePileUpExtent (x n)) atTop atTop ∧
      Tendsto (fun n => discretePileUpThresholdDrive τstar n * √(discretePileUpExtent (x n)))
        atTop (𝓝 (√(2 * A * τstar))) := by
  let N (n : ℕ) : ℝ := (n : ℝ) + 1
  let τ (n : ℕ) := discretePileUpThresholdDrive τstar n
  let d (n : ℕ) := discretePileUpExtent (x n)
  let y (n : ℕ) (i : Fin (n + 2)) := (τ n / A) * (x n i - x n 0)
  have hNpos (n : ℕ) : 0 < N n := by unfold N; positivity
  have hN1 (n : ℕ) : 0 < N n + 1 := by positivity [hNpos n]
  have hτpos (n : ℕ) : 0 < τ n := threshold_drive_pos τstar hτstar n
  have hτformula (n : ℕ) : τ n = τstar / (N n + 1) := rfl
  have htip (n : ℕ) : discretePileUpDrive (x n) A (τ n) 0 = τstar := by
    rw [discretePileUp_leaderStress (x n) A (τ n) (hx n) hA (hbal n)]
    rw [show (((n + 1 + 1 : ℕ) : ℝ)) = N n + 1 by simp [N], hτformula]
    field_simp [(hN1 n).ne']
  have hy (n : ℕ) : StrictMono (y n) := fun _ _ hij =>
    mul_lt_mul_of_pos_left (sub_lt_sub_right (hx n hij) _) (div_pos (hτpos n) hA)
  have hybal (n : ℕ) (i : Fin (n + 2)) (hi : i ≠ 0) :
      discretePileUpDrive (y n) 1 1 i = 0 := by
    unfold y
    rw [pileUp_unit_rescaling (x n) A (τ n) hA (hτpos n), hbal n i hi, zero_div]
  have hyextent (n : ℕ) : discretePileUpExtent (y n) = (τ n / A) * d n := by
    simp only [discretePileUpExtent, y, d]
    ring
  have hy_limit : Tendsto (fun n => discretePileUpExtent (y n) / N n) atTop (𝓝 (2 : ℝ)) := by
    simpa only [mul_one, div_one] using
      (discretePileUp_extent_count_tendsto y 1 1 one_pos one_pos hy hybal).1
  have hd_limit : Tendsto (fun n => d n / (N n * (N n + 1))) atTop (𝓝 (2 * A / τstar)) := by
    have h := hy_limit.const_mul (A / τstar)
    rw [show A / τstar * 2 = 2 * A / τstar by ring] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change A / τstar * (discretePileUpExtent (y n) / N n) = d n / (N n * (N n + 1))
    rw [hyextent, hτformula]
    field_simp [hA.ne', hτstar.ne', (hNpos n).ne', (hN1 n).ne']
  have hNlimit : Tendsto N atTop atTop := by
    unfold N
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hN1limit : Tendsto (fun n => N n + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ hNlimit
  have hdTop : Tendsto d atTop atTop := by
    have hcoeff : 0 < A / τstar := div_pos hA hτstar
    have hlt : A / τstar < 2 * A / τstar := by
      have he : 2 * A / τstar = 2 * (A / τstar) := by ring
      rw [he]
      linarith only [hcoeff]
    have hbig := hd_limit.eventually (Ioi_mem_nhds hlt)
    refine tendsto_atTop_mono' atTop ?_ (hNlimit.const_mul_atTop hcoeff)
    filter_upwards [hbig] with n hn
    have hn' : A / τstar < d n / (N n * (N n + 1)) := hn
    have hden : 0 < N n * (N n + 1) := mul_pos (hNpos n) (hN1 n)
    have hscale : A / τstar * N n ≤ A / τstar * N n * (N n + 1) :=
      le_mul_of_one_le_right (mul_nonneg hcoeff.le (hNpos n).le) (by linarith only [hNpos n])
    calc
      _ ≤ _ := hscale
      _ = A / τstar * (N n * (N n + 1)) := by rw [mul_assoc]
      _ ≤ _ := ((lt_div_iff₀ hden).mp hn').le
  have hratio : Tendsto (fun n => N n / (N n + 1)) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp hN1limit).const_sub 1
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change 1 - (N n + 1)⁻¹ = N n / (N n + 1)
    field_simp [(hN1 n).ne']
    ring
  have hsq : Tendsto (fun n => τ n ^ 2 * d n) atTop (𝓝 (2 * A * τstar)) := by
    have h := (hratio.const_mul (τstar ^ 2)).mul hd_limit
    have hconst : τstar ^ 2 * 1 * (2 * A / τstar) = 2 * A * τstar := by
      field_simp [hτstar.ne']
    rw [hconst] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change τstar ^ 2 * (N n / (N n + 1)) * (d n / (N n * (N n + 1))) = τ n ^ 2 * d n
    rw [hτformula]
    field_simp [(hNpos n).ne', (hN1 n).ne']
  refine ⟨htip, hdTop, ?_⟩
  have h := (Real.continuous_sqrt.tendsto _).comp hsq
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change √(τ n ^ 2 * d n) = τ n * √(d n)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hτpos n).le]

end Coelestis.Elasticity
