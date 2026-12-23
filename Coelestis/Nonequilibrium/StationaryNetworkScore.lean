import Mathlib

/-!
# NE-43 · Finite-time uncertainty from stationary jump moment equations (part of NE-16)

For one orientation per edge, a and b are the two stationary fluxes.
The compensated signed count Z for weights z has jumps ±z and its
conditional drift is subtracted continuously. Its conditional first
moment m at each vertex satisfies the weak forward equation below.
At z = (a-b)/(a+b), stationarity kills its source. The derivative of
the weighted energy is the negative sum of squared edge differences.
Its initial value is zero, so its monotonicity forces m = 0 at every
time. The entropy inequality is obtained separately for each edge.
-/

set_option autoImplicit false
open Set
namespace Coelestis.Nonequilibrium

noncomputable def networkScore (a b : ℝ) : ℝ := (a-b)/(a+b)

/-- The source from forward and backward jumps is the stationary flux. -/
theorem network_score_source {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    networkScore a b * (a+b) = a-b := by
  unfold networkScore
  exact div_mul_cancel₀ (a - b) (add_pos ha hb).ne'

/-- The quadratic variation per time of the compensated score is bounded
by half the stationary entropy production rate. -/
theorem network_score_information {E : Type*} [Fintype E] (a b : E → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) :
    2 * (∑ e, (networkScore (a e) (b e))^2 * (a e+b e)) ≤
      ∑ e, (a e-b e) * Real.log (a e/b e) := by
  -- Scalar form in the score s ∈ (-1, 1): 2 s² ≤ s · log((1+s)/(1-s)).
  have hScalar : ∀ s : ℝ, -1 < s → s < 1 →
      2 * s ^ 2 ≤ s * Real.log ((1 + s) / (1 - s)) := by
    intro s hLower hUpper
    rcases le_or_gt 0 s with hNonneg | hNeg
    · have hSeries := Real.sum_range_le_log_div hNonneg hUpper 1
      norm_num at hSeries
      nlinarith [mul_le_mul_of_nonneg_left hSeries hNonneg]
    · have hSeries := Real.sum_range_le_log_div (neg_nonneg.mpr hNeg.le)
        (by linarith) 1
      norm_num at hSeries
      have hFlip : Real.log ((1 + -s) / (1 + s)) =
          -Real.log ((1 + s) / (1 - s)) := by
        rw [← Real.log_inv, inv_div]
        congr 1
      rw [hFlip] at hSeries
      nlinarith [mul_le_mul_of_nonneg_left hSeries (neg_nonneg.mpr hNeg.le)]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hA : 0 < a e := ha e
  have hB : 0 < b e := hb e
  have hTotal : 0 < a e + b e := add_pos hA hB
  have hFlux : networkScore (a e) (b e) * (a e + b e) = a e - b e :=
    network_score_source hA hB
  have hUpper : networkScore (a e) (b e) < 1 :=
    lt_of_mul_lt_mul_right (by rw [hFlux]; linarith) hTotal.le
  have hLower : -1 < networkScore (a e) (b e) :=
    lt_of_mul_lt_mul_right (by rw [hFlux]; linarith) hTotal.le
  have hRatio : (1 + networkScore (a e) (b e)) / (1 - networkScore (a e) (b e)) =
      a e / b e := by
    rw [div_eq_div_iff (sub_pos.mpr hUpper).ne' hB.ne']
    linear_combination hFlux
  have hEdge := hScalar _ hLower hUpper
  rw [hRatio] at hEdge
  calc
    2 * (networkScore (a e) (b e) ^ 2 * (a e + b e))
        = (2 * networkScore (a e) (b e) ^ 2) * (a e + b e) := by ring
    _ ≤ (networkScore (a e) (b e) * Real.log (a e / b e)) * (a e + b e) :=
        mul_le_mul_of_nonneg_right hEdge hTotal.le
    _ = (networkScore (a e) (b e) * (a e + b e)) * Real.log (a e / b e) := by ring
    _ = (a e - b e) * Real.log (a e / b e) := by rw [hFlux]

/-- Stationarity is in weak form. The input evolution holds for each
fixed test u. It is evaluated with u=m(t) only after differentiation. -/
theorem network_score_conditional_zero {V E : Type*} [Fintype V] [Fintype E]
    (src dst : E → V) (a b : E → ℝ) (π : V → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) (hp : ∀ i, 0 < π i)
    (hstat : ∀ u : V → ℝ, (∑ e, (a e-b e)*(u (dst e)-u (src e))) = 0)
    (m dm : ℝ → V → ℝ) (h0 : ∀ i, m 0 i = 0)
    (hc : ∀ i, ContinuousOn (fun t => m t i) (Ici 0))
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => m s i) (dm t i) t)
    (he : ∀ t, 0 < t → ∀ u : V → ℝ,
      (∑ i, π i * dm t i * u i) = ∑ e,
        (a e * m t (src e) - b e * m t (dst e) +
          networkScore (a e) (b e) * (a e+b e)) * (u (dst e)-u (src e)))
    (T : ℝ) (hT : 0 < T) : ∀ i, m T i = 0 := by
  classical
  -- Weighted energy of the conditional score and its time derivative.
  let W : ℝ → ℝ := fun t => ∑ k, π k * m t k ^ 2
  let rate : ℝ → ℝ := fun t => ∑ k, π k * (2 * m t k * dm t k)
  have hW : ∀ t, 0 < t → HasDerivAt W (rate t) t := by
    intro t ht
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hSq := ((hd t ht k).mul (hd t ht k)).const_mul (π k)
    convert hSq using 1
    · funext s
      simp only [Pi.mul_apply]
      ring
    · ring
  have hRateNonpos : ∀ t, 0 < t → rate t ≤ 0 := by
    intro t ht
    have hTest := he t ht (m t)
    have hSquares : ∑ e, (a e - b e) * (m t (dst e) ^ 2 - m t (src e) ^ 2) = 0 :=
      hstat fun k => m t k ^ 2
    have hLinear : ∑ e, (a e - b e) * (m t (dst e) - m t (src e)) = 0 := hstat (m t)
    have hRate : rate t = 2 * ∑ k, π k * dm t k * m t k := by
      simp only [rate, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hRate, hTest, Finset.mul_sum]
    have hSplit : ∀ e, 2 * ((a e * m t (src e) - b e * m t (dst e) +
        networkScore (a e) (b e) * (a e + b e)) * (m t (dst e) - m t (src e))) =
        (a e - b e) * (m t (dst e) ^ 2 - m t (src e) ^ 2) +
          2 * ((a e - b e) * (m t (dst e) - m t (src e))) -
          (a e + b e) * (m t (dst e) - m t (src e)) ^ 2 := by
      intro e
      rw [network_score_source (ha e) (hb e)]
      ring
    rw [Finset.sum_congr rfl fun e _ => hSplit e, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hSquares, ← Finset.mul_sum, hLinear]
    have hDiss : 0 ≤ ∑ e, (a e + b e) * (m t (dst e) - m t (src e)) ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (add_pos (ha e) (hb e)).le (sq_nonneg _)
    linarith
  -- Mean value theorem on [0, T].
  have hWcont : ContinuousOn W (Icc 0 T) :=
    continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul (((hc k).mono Icc_subset_Ici_self).pow 2)
  obtain ⟨ξ, hξ, hSlope⟩ :=
    exists_hasDerivAt_eq_slope W rate hT hWcont fun t ht => hW t ht.1
  have hW0 : W 0 = 0 := by simp [W, h0]
  rw [hW0, sub_zero, sub_zero, eq_div_iff hT.ne'] at hSlope
  have hTerm : ∀ k, 0 ≤ π k * m T k ^ 2 := fun k => mul_nonneg (hp k).le (sq_nonneg _)
  have hWle : W T ≤ 0 := by
    rw [← hSlope]
    exact mul_nonpos_of_nonpos_of_nonneg (hRateNonpos ξ hξ.1) hT.le
  have hWT : W T = 0 := le_antisymm hWle (Finset.sum_nonneg fun k _ => hTerm k)
  intro i
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hTerm k).mp hWT i
    (Finset.mem_univ i)
  have hSq : m T i ^ 2 = 0 := (mul_eq_zero.mp hZero).resolve_left (hp i).ne'
  exact pow_eq_zero_iff two_ne_zero |>.mp hSq

end Coelestis.Nonequilibrium
