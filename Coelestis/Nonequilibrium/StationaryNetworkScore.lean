import Mathlib

/-!
# NE-16 · Finite-time uncertainty from stationary jump moment equations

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
  rw [networkScore, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (add_pos ha hb).ne', mul_one]

/-- The quadratic variation per time of the compensated score is bounded
by half the stationary entropy production rate. -/
theorem network_score_information {E : Type*} [Fintype E] (a b : E → ℝ)
    (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 < b e) :
    2 * (∑ e, (networkScore (a e) (b e))^2 * (a e+b e)) ≤
      ∑ e, (a e-b e) * Real.log (a e/b e) := by
  have ordered {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
      2 * (networkScore p q)^2 * (p + q) ≤ (p - q) * Real.log (p/q) := by
    have hSum : 0 < p + q := add_pos (hq.trans_le hqp) hq
    have hNonneg : 0 ≤ networkScore p q := div_nonneg (sub_nonneg.mpr hqp) hSum.le
    have hLt : networkScore p q < 1 := (div_lt_one hSum).2 (by linarith only [hq])
    have hRatio : (1 + networkScore p q) / (1 - networkScore p q) = p/q := by
      unfold networkScore
      field_simp [hq.ne', hSum.ne']
      ring
    have hLog : 2 * networkScore p q ≤ Real.log (p/q) := by
      have hSeries := Real.sum_range_le_log_div hNonneg hLt 1
      rw [hRatio] at hSeries
      norm_num at hSeries
      linarith only [hSeries]
    calc
      2 * (networkScore p q)^2 * (p + q) = (p - q) * (2 * networkScore p q) := by
        rw [pow_two, mul_assoc, mul_assoc, network_score_source (hq.trans_le hqp) hq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog (sub_nonneg.mpr hqp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  let p := a e
  let q := b e
  have hp : 0 < p := ha e
  have hq : 0 < q := hb e
  change 2 * ((networkScore p q)^2 * (p + q)) ≤ (p - q) * Real.log (p/q)
  rcases le_total q p with hqp | hpq
  · simpa only [mul_assoc] using ordered hq hqp
  · have hScore : networkScore q p = -networkScore p q := by
      rw [networkScore, networkScore, add_comm q p, ← neg_div, neg_sub]
    have hEntropy : (q - p) * Real.log (q/p) = (p - q) * Real.log (p/q) := by
      rw [Real.log_div hq.ne' hp.ne', Real.log_div hp.ne' hq.ne']
      ring
    simpa only [hScore, neg_sq, add_comm q p, hEntropy, mul_assoc] using ordered hp hpq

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
  let energy (t : ℝ) := ∑ i, π i * m t i ^ 2
  let dissipation (t : ℝ) := ∑ e, (a e + b e) * (m t (dst e) - m t (src e))^2
  have hContinuous : ContinuousOn energy (Ici 0) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((hc i).pow 2)
  have hHomogeneous (t : ℝ) (ht : 0 < t) (u : V → ℝ) :
      (∑ i, π i * dm t i * u i) = ∑ e,
        (a e * m t (src e) - b e * m t (dst e)) * (u (dst e) - u (src e)) := by
    have hForward := he t ht u
    simp only [network_score_source (ha _) (hb _), add_mul, Finset.sum_add_distrib] at hForward
    simpa only [hstat u, add_zero] using hForward
  have hDerivative (t : ℝ) (ht : 0 < t) : HasDerivAt energy (-dissipation t) t := by
    have hChain : HasDerivAt energy (2 * ∑ i, π i * dm t i * m t i) t := by
      rw [Finset.mul_sum]
      apply HasDerivAt.fun_sum
      intro i _
      apply (((hd t ht i).pow 2).const_mul (π i)).congr_deriv
      norm_num
      ring
    apply hChain.congr_deriv
    rw [hHomogeneous t ht (m t), Finset.mul_sum]
    -- The difference between energy change and negative dissipation is a stationary flux.
    apply sub_eq_zero.mp
    unfold dissipation
    rw [sub_neg_eq_add, ← Finset.sum_add_distrib, ← hstat (fun i => m t i ^ 2)]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hAntitone : AntitoneOn energy (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hContinuous
      (f' := fun t => -dissipation t)
    · intro t ht
      rw [interior_Ici] at ht
      exact (hDerivative t ht).hasDerivWithinAt
    · intro t _
      exact neg_nonpos.mpr (Finset.sum_nonneg fun e _ =>
        mul_nonneg (add_pos (ha e) (hb e)).le (sq_nonneg _))
  have hTerm (i : V) : 0 ≤ π i * m T i ^ 2 := mul_nonneg (hp i).le (sq_nonneg _)
  have hInitial : energy 0 = 0 := by simp [energy, h0]
  have hEnergyZero : energy T = 0 :=
    le_antisymm ((hAntitone self_mem_Ici hT.le hT.le).trans_eq hInitial)
      (Finset.sum_nonneg fun i _ => hTerm i)
  intro i
  have hEntry := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hTerm i)).1 hEnergyZero
    i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hEntry).resolve_left (hp i).ne')

end Coelestis.Nonequilibrium
