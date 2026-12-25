import Coelestis.RateTheory.InstantonBounceExistence
import Coelestis.RateTheory.InstantonRingPolymer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The bounce, its ring-polymer discretisation, its zero mode and its uniqueness (RT-13)

Theory. The semiclassical instanton rate rests on three facts about the Euclidean bounce
beyond its existence: the discretised (ring-polymer) action of the sampled bounce converges to
the continuum action; the bounce comes in a one-parameter family of time translates with the
same action (the zero mode of the fluctuation operator); and up to that translation the bounce
is unique.

Setting and assumptions (explicit hypotheses): one degree of freedom, mass `m > 0`, a `C¹`
potential `V` with simple turning points `a < b` at energy `E` (`V(a) = V(b) = E`, `V > E` on
`(a, b)`, `V'(a) > 0 > V'(b)`), the bounce in the sense of `IsBounce`.

Contents.
* `sampledPath`: the ring of `N + 1` beads `x_k = q(k Δτ)`, `Δτ = L/(N + 1)`.
* `ringPolymerAction_tendsto` (Riemann sums): for a path `q`, continuous with its velocity on
  `[0, L]`, differentiable inside, with `q(L) = q(0)`, the ring-polymer action of the samples
  with the potential `V − E` tends to `∫_0^L (m q̇²/2 + V(q) − E)` as `N → ∞`. The kinetic
  finite differences are handled by the mean value theorem and uniform continuity of `q̇`.
  `bounce_ringPolymerAction_tendsto`: for a bounce the limit is `2 ∫_a^b √(2m(V − E))`.
* Zero mode. `ringPolymerAction_shift`: the ring-polymer action is invariant under the cyclic
  bead shift (an exact `N`-point symmetry orbit). `euclideanAction_time_shift`: the continuum
  action over a period is invariant under every time translation of a periodic path.
  `bounce_translates_action`: every translate of the periodically continued bounce has action
  `2 ∫_a^b √(2m(V − E))`. `bounce_velocity_jacobi`: for `V` twice differentiable the velocity
  `y = q̇` solves the Jacobi (linearised) equation `m ÿ = V''(q) y`, and
  `bounce_velocity_ne_zero`: it is not identically zero — it is the zero mode.
* Uniqueness. `bounce_time_function`: along any bounce `τ(q(t)) = t` on the way out and
  `τ(q(t)) = 2T − t` on the way back, with `τ(x) = ∫_a^x dx'/√(2(V − E)/m)`.
  `bounce_unique`: two bounces have the same half-period `T = τ(b)` and coincide (position and
  velocity) on `[0, 2T]`; every bounce starting elsewhere is a time translate.

How the prescription treats the zero mode: `ringPolymerImF_asymptotic` (finite `N`) assumes the
barrier Hessian `H` nondegenerate with one negative eigenvalue; the translation mode is then a
small nonzero eigenvalue included in `det H`. Replacing it by the collective-coordinate factor
`√(S₀/2πħ)·βħ` requires the continuum limit of `det H`, which is not proved here.

Not covered: convergence of the ring-polymer Hessian spectrum (the eigenvalue along the
translation direction tending to zero), approximate stationarity of the sampled bounce, the
continuum functional determinant, and the collective-coordinate treatment of the zero mode.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Coelestis.RateTheory

/-! ### Riemann sums: discretised action → continuum action -/

/-- The ring of `N + 1` beads sampled from `q` at the times `k L/(N + 1)`. -/
noncomputable def sampledPath (N : ℕ) (L : ℝ) (q : ℝ → ℝ) : Fin (N + 1) → ℝ :=
  fun k => q ((k : ℕ) * (L / (N + 1)))

theorem sampledPath_succ (N : ℕ) (L : ℝ) (q : ℝ → ℝ) (hPer : q L = q 0) (k : Fin (N + 1)) :
    sampledPath N L q (k + 1) = q (((k : ℕ) + 1) * (L / (N + 1))) := by
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  by_cases hk : k = Fin.last N
  · subst hk
    simp only [sampledPath, Fin.last_add_one, Fin.val_zero, Nat.cast_zero, zero_mul,
      Fin.val_last]
    rw [← hPer]
    congr 1
    field_simp
  · have hlt : k < Fin.last N := lt_of_le_of_ne (Fin.le_last k) hk
    simp only [sampledPath, Fin.val_add_one_of_lt hlt]
    push_cast
    ring_nf

/-- The ring-polymer action of the samples as a sum over `range (N + 1)`. -/
theorem ringPolymerAction_sampledPath (N : ℕ) (m L : ℝ) (U q : ℝ → ℝ) (hPer : q L = q 0) :
    ringPolymerAction (N + 1) m (L / (N + 1)) U (sampledPath N L q) =
      ∑ k ∈ Finset.range (N + 1),
        (m * (q (((k : ℝ) + 1) * (L / (N + 1))) - q ((k : ℝ) * (L / (N + 1)))) ^ 2 /
          (2 * (L / (N + 1))) + L / (N + 1) * U (q ((k : ℝ) * (L / (N + 1))))) := by
  unfold ringPolymerAction
  simp_rw [sampledPath_succ N L q hPer]
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    m * (q (((k : ℝ) + 1) * (L / (N + 1))) - q ((k : ℝ) * (L / (N + 1)))) ^ 2 /
      (2 * (L / (N + 1))) + L / (N + 1) * U (q ((k : ℝ) * (L / (N + 1)))))]
  rfl

/-- **Discretised action → continuum action.** For a closed path `q` (`q(L) = q(0)`) that is
continuous with its velocity `q'` on `[0, L]` and has derivative `q'` inside, the ring-polymer
action of `N + 1` samples with potential `V − E` tends to the Euclidean action as `N → ∞`. -/
theorem ringPolymerAction_tendsto (m E L : ℝ) (V q q' : ℝ → ℝ) (hL : 0 < L)
    (hVCont : Continuous V) (hqCont : ContinuousOn q (Icc 0 L))
    (hq'Cont : ContinuousOn q' (Icc 0 L)) (hqDeriv : ∀ τ ∈ Ioo 0 L, HasDerivAt q (q' τ) τ)
    (hPer : q L = q 0) :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) m (L / (N + 1)) (fun x => V x - E)
      (sampledPath N L q)) atTop (𝓝 (euclideanActionFrom m E V q 0 L)) := by
  set K : ℝ → ℝ := fun τ => m / 2 * q' τ ^ 2 with hK
  set W : ℝ → ℝ := fun τ => V (q τ) - E with hW
  have hKCont : ContinuousOn K (Icc 0 L) := continuousOn_const.mul (hq'Cont.pow 2)
  have hWCont : ContinuousOn W (Icc 0 L) :=
    (hVCont.comp_continuousOn hqCont).sub continuousOn_const
  have hGCont : ContinuousOn (fun τ => K τ + W τ) (Icc 0 L) := hKCont.add hWCont
  -- The action is the integral of `K + W`.
  have hAction : euclideanActionFrom m E V q 0 L = ∫ τ in (0 : ℝ)..L, (K τ + W τ) := by
    unfold euclideanActionFrom
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume L] with τ hne hτ
    rw [uIoc_of_le hL.le] at hτ
    have hτ' : τ ∈ Ioo 0 L := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
    simp only [hK, hW, (hqDeriv τ hτ').deriv]
  rw [hAction]
  have hKU := (isCompact_Icc.uniformContinuousOn_of_continuous hKCont)
  have hWU := (isCompact_Icc.uniformContinuousOn_of_continuous hWCont)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / (4 * L) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨δK, hδK, hKδ⟩ := Metric.uniformContinuousOn_iff.1 hKU ε' hε'pos
  obtain ⟨δW, hδW, hWδ⟩ := Metric.uniformContinuousOn_iff.1 hWU ε' hε'pos
  set δ : ℝ := min δK δW with hδ
  have hδpos : 0 < δ := lt_min hδK hδW
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  set Δ : ℝ := L / (N + 1) with hΔ
  have hΔpos : 0 < Δ := div_pos hL hNpos
  have hΔδ : Δ < δ := by
    rw [hΔ, div_lt_iff₀ hNpos]
    have h1 : L / δ < N + 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ hδpos] at h1
    linarith
  set t : ℕ → ℝ := fun k => (k : ℝ) * Δ with ht
  have htStep : ∀ k : ℕ, t (k + 1) - t k = Δ := fun k => by simp only [ht]; push_cast; ring
  have htMem : ∀ k : ℕ, k ≤ N + 1 → t k ∈ Icc 0 L := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    have hk' : (k : ℝ) ≤ N + 1 := by exact_mod_cast hk
    simp only [ht, hΔ]
    rw [mul_div_assoc']
    rw [div_le_iff₀ hNpos]
    nlinarith
  have htN : t (N + 1) = L := by simp only [ht, hΔ]; push_cast; field_simp
  have ht0 : t 0 = 0 := by simp [ht]
  have hSub : ∀ k : ℕ, k < N + 1 → Icc (t k) (t (k + 1)) ⊆ Icc 0 L := fun k hk =>
    Icc_subset_Icc (htMem k hk.le).1 (htMem (k + 1) hk).2
  have hIntPiece : ∀ k < N + 1, IntervalIntegrable (fun τ => K τ + W τ) volume (t k) (t (k + 1)) :=
    fun k hk => (hGCont.mono (by
      rw [uIcc_of_le (by linarith [htStep k])]; exact hSub k hk)).intervalIntegrable
  have hSplit := intervalIntegral.sum_integral_adjacent_intervals hIntPiece
  rw [ht0, htN] at hSplit
  rw [ringPolymerAction_sampledPath N m L (fun x => V x - E) q hPer, ← hSplit, Real.dist_eq,
    ← Finset.sum_sub_distrib]
  -- Each slice contributes at most `2 ε' Δ`.
  have hPiece : ∀ k ∈ Finset.range (N + 1),
      |(m * (q (((k : ℝ) + 1) * (L / (N + 1))) - q ((k : ℝ) * (L / (N + 1)))) ^ 2 /
          (2 * (L / (N + 1))) + L / (N + 1) * (V (q ((k : ℝ) * (L / (N + 1)))) - E)) -
        ∫ τ in t k..t (k + 1), (K τ + W τ)| ≤ 2 * ε' * Δ := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hlt : t k < t (k + 1) := by linarith [htStep k]
    obtain ⟨ξ, hξ, hSlope⟩ := exists_hasDerivAt_eq_slope q q' hlt
      ((hqCont.mono (hSub k hk')))
      (fun x hx => hqDeriv x ⟨(htMem k hk'.le).1.trans_lt hx.1,
        hx.2.trans_le (htMem (k + 1) hk').2⟩)
    have hξMem : ξ ∈ Icc 0 L := hSub k hk' (Ioo_subset_Icc_self hξ)
    have hTk : (k : ℝ) * (L / (N + 1)) = t k := rfl
    have hTk1 : ((k : ℝ) + 1) * (L / (N + 1)) = t (k + 1) := by simp only [ht]; push_cast; ring
    rw [htStep k] at hSlope
    have hTerm : m * (q (t (k + 1)) - q (t k)) ^ 2 / (2 * Δ) + Δ * (V (q (t k)) - E) =
        ∫ _ in t k..t (k + 1), (K ξ + W (t k)) := by
      rw [intervalIntegral.integral_const, htStep k, smul_eq_mul]
      have hdq : q (t (k + 1)) - q (t k) = q' ξ * Δ := by
        rw [hSlope]; field_simp
      rw [hdq]
      simp only [hK, hW]
      field_simp
    rw [hTk, hTk1, ← hΔ, hTerm, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hIntPiece k hk')]
    have hBound := intervalIntegral.norm_integral_le_of_norm_le_const (a := t k) (b := t (k + 1))
      (C := 2 * ε') (f := fun τ => K ξ + W (t k) - (K τ + W τ)) (fun s hs => by
        rw [uIoc_of_le hlt.le] at hs
        have hsMem : s ∈ Icc 0 L := hSub k hk' ⟨hs.1.le, hs.2⟩
        have hdξ : dist ξ s < δK := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hξ.1, hξ.2, hs.1, hs.2, htStep k, min_le_left δK δW]
        have hdt : dist (t k) s < δW := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2, htStep k, min_le_right δK δW]
        have h1 := hKδ ξ hξMem s hsMem hdξ
        have h2 := hWδ (t k) (htMem k hk'.le) s hsMem hdt
        rw [Real.dist_eq] at h1 h2
        rw [Real.norm_eq_abs]
        calc |K ξ + W (t k) - (K s + W s)| = |(K ξ - K s) + (W (t k) - W s)| := by ring_nf
          _ ≤ |K ξ - K s| + |W (t k) - W s| := abs_add_le _ _
          _ ≤ 2 * ε' := by linarith)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hlt), htStep k] at hBound
    exact hBound
  calc |∑ k ∈ Finset.range (N + 1), _| ≤ ∑ k ∈ Finset.range (N + 1), 2 * ε' * Δ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hPiece)
    _ = 2 * ε' * L := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hΔ]
        push_cast
        field_simp
    _ < ε := by
        rw [hε']
        field_simp
        nlinarith

/-- **The sampled bounce.** The ring-polymer action of `N + 1` beads sampled from a bounce of
period `2T` (step `Δτ = 2T/(N + 1)`, potential measured from `E`) tends to
`2 ∫_a^b √(2m(V − E))`, the bounce action. -/
theorem bounce_ringPolymerAction_tendsto (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) m (2 * T / (N + 1)) (fun x => V x - E)
      (sampledPath N (2 * T) q)) atTop (𝓝 (2 * wkbBarrierIntegral m E V a b)) := by
  rw [← bounce_action_of_isBounce m E a b T V q q' hm hT hVDiff hA hBounce]
  exact ringPolymerAction_tendsto m E (2 * T) V q q' (by linarith) hVDiff.continuous
    hBounce.2.1 hBounce.2.2.1 (fun τ hτ => (hBounce.1 τ hτ).1)
    (by rw [hBounce.2.2.2.2.2.2.1, hBounce.2.2.2.1])

/-! ### The zero mode -/

/-- **Exact discrete symmetry.** The ring-polymer action is invariant under the cyclic shift of
the bead labels, `x_k ↦ x_{k+j}`. -/
theorem ringPolymerAction_shift (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ) (q : Fin N → ℝ)
    (j : Fin N) :
    ringPolymerAction N m Δτ V (fun k => q (k + j)) = ringPolymerAction N m Δτ V q := by
  unfold ringPolymerAction
  exact Fintype.sum_equiv (Equiv.addRight j) _ _ (fun k => by simp [add_right_comm])

/-- **Continuum time-translation invariance.** For a path periodic with period `L`, the
Euclidean action over one period is unchanged by every time translation `τ ↦ τ + c`. -/
theorem euclideanAction_time_shift (m E L c : ℝ) (V p : ℝ → ℝ) (hPer : Function.Periodic p L) :
    euclideanActionFrom m E V (fun τ => p (τ + c)) 0 L = euclideanActionFrom m E V p 0 L := by
  unfold euclideanActionFrom
  set F : ℝ → ℝ := fun τ => m / 2 * deriv p τ ^ 2 + (V (p τ) - E) with hF
  have hShift : (fun τ => m / 2 * deriv (fun τ => p (τ + c)) τ ^ 2 + (V (p (τ + c)) - E)) =
      fun τ => F (τ + c) := by
    funext τ
    simp only [hF, deriv_comp_add_const]
  have hFPer : Function.Periodic F L := by
    intro τ
    have hd : deriv p (τ + L) = deriv p τ := by
      rw [← deriv_comp_add_const]
      congr 1
      funext x
      exact hPer x
    simp only [hF, hd, hPer τ]
  rw [hShift, intervalIntegral.integral_comp_add_right F c, zero_add]
  have h := hFPer.intervalIntegral_add_eq c 0
  rw [zero_add] at h
  rw [add_comm L c, h]

/-- The periodic continuation of a path given on `[0, L)`. -/
noncomputable def periodicContinuation (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) : ℝ → ℝ :=
  fun τ => q (toIcoMod hL 0 τ)

theorem periodicContinuation_periodic (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) :
    Function.Periodic (periodicContinuation L hL q) L := by
  intro τ
  simp only [periodicContinuation, toIcoMod_add_right]

theorem periodicContinuation_eq (L : ℝ) (hL : 0 < L) (q : ℝ → ℝ) (τ : ℝ) (hτ : τ ∈ Ico 0 L) :
    periodicContinuation L hL q τ = q τ := by
  simp only [periodicContinuation]
  rw [(toIcoMod_eq_self hL).2 (by simpa using hτ)]

/-- **The translation family of the bounce.** Every time translate of the periodically
continued bounce has, over one period, the bounce action `2 ∫_a^b √(2m(V − E))`. -/
theorem bounce_translates_action (m E a b T c : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hBounce : IsBounce m V a b T q q') :
    euclideanActionFrom m E V
      (fun τ => periodicContinuation (2 * T) (by linarith) q (τ + c)) 0 (2 * T) =
      2 * wkbBarrierIntegral m E V a b := by
  have h2T : (0 : ℝ) < 2 * T := by linarith
  rw [euclideanAction_time_shift m E (2 * T) c V _ (periodicContinuation_periodic _ _ q),
    ← bounce_action_of_isBounce m E a b T V q q' hm hT hVDiff hA hBounce]
  unfold euclideanActionFrom
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (2 * T)] with τ hne hτ
  rw [uIoc_of_le h2T.le] at hτ
  have hτ' : τ ∈ Ioo 0 (2 * T) := ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
  have hEv : periodicContinuation (2 * T) (by linarith) q =ᶠ[𝓝 τ] q :=
    Filter.eventually_of_mem (Ioo_mem_nhds hτ'.1 hτ'.2) fun σ hσ =>
      periodicContinuation_eq _ _ q σ (Ioo_subset_Ico_self hσ)
  rw [hEv.deriv_eq, periodicContinuation_eq _ _ q τ (Ioo_subset_Ico_self hτ')]

/-- **The velocity is a Jacobi field.** If `V'` is differentiable with derivative `V''`, the
velocity `y = q̇` of a bounce solves the linearised equation `m ÿ = V''(q) y`: `y` has
derivative `z = V'(q)/m`, and `z` has derivative `V''(q) y / m`. -/
theorem bounce_velocity_jacobi (m a b T : ℝ) (V V'' q q' : ℝ → ℝ)
    (hV2 : ∀ x, HasDerivAt (deriv V) (V'' x) x) (hBounce : IsBounce m V a b T q q') :
    ∀ τ ∈ Ioo 0 (2 * T), HasDerivAt q' (deriv V (q τ) / m) τ ∧
      HasDerivAt (fun σ => deriv V (q σ) / m) (V'' (q τ) * q' τ / m) τ := by
  intro τ hτ
  refine ⟨(hBounce.1 τ hτ).2, ?_⟩
  exact ((hV2 (q τ)).comp τ (hBounce.1 τ hτ).1).div_const m

/-- The zero mode is nontrivial: the bounce velocity does not vanish identically on `(0, T)`. -/
theorem bounce_velocity_ne_zero (m a b T : ℝ) (V q q' : ℝ → ℝ) (hab : a < b) (hT : 0 < T)
    (hBounce : IsBounce m V a b T q q') : ∃ τ ∈ Ioo 0 T, q' τ ≠ 0 := by
  obtain ⟨hDer, hqCont, -, hq0, -, hqT, -, -, -⟩ := hBounce
  obtain ⟨ξ, hξ, hSlope⟩ := exists_hasDerivAt_eq_slope q q' hT
    (hqCont.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun x hx => (hDer x ⟨hx.1, by linarith [hx.2]⟩).1)
  refine ⟨ξ, hξ, ?_⟩
  rw [hSlope, hq0, hqT, sub_zero]
  exact div_ne_zero (sub_ne_zero.2 hab.ne') hT.ne'

/-! ### Uniqueness -/

/-- Energy conservation along a bounce: `m q̇²/2 = V(q) − E` on `[0, 2T]`. -/
theorem isBounce_energy (m E a b T : ℝ) (V q q' : ℝ → ℝ)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hBounce : IsBounce m V a b T q q')
    (hm : 0 < m) :
    ∀ τ ∈ Icc 0 (2 * T), m / 2 * q' τ ^ 2 = V (q τ) - E := by
  obtain ⟨hDer, hqCont, hq'Cont, hq0, hq'0, -, -, -, -⟩ := hBounce
  set F : ℝ → ℝ := fun τ => m / 2 * (q' τ * q' τ) - V (q τ) with hF
  have hFCont : ContinuousOn F (Icc 0 (2 * T)) :=
    (continuousOn_const.mul (hq'Cont.mul hq'Cont)).sub (hVDiff.continuous.comp_continuousOn hqCont)
  have hFDeriv : ∀ τ ∈ Ioo 0 (2 * T), HasDerivAt F 0 τ := by
    intro τ hτ
    have hKin := (((hDer τ hτ).2).mul ((hDer τ hτ).2)).const_mul (m / 2)
    have hPot := (hVDiff (q τ)).hasDerivAt.comp τ (hDer τ hτ).1
    refine (hKin.sub hPot).congr_deriv ?_
    field_simp
    ring
  intro τ hτ
  have hConst : F τ = F 0 := by
    rcases eq_or_lt_of_le hτ.1 with hEq | hLt
    · rw [hEq]
    · obtain ⟨c, _, hSlope⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) hLt
        (hFCont.mono (Icc_subset_Icc le_rfl hτ.2))
        (fun x hx => hFDeriv x ⟨hx.1, hx.2.trans_le hτ.2⟩)
      have h0 : (F τ - F 0) / (τ - 0) = 0 := hSlope.symm
      rcases div_eq_zero_iff.1 h0 with h | h
      · linarith
      · exact absurd h (sub_ne_zero.2 hLt.ne')
  simp only [hF, hq'0, hq0, hA] at hConst
  linear_combination hConst

/-- A function with zero derivative inside `[s, u]` and continuous on it is constant there. -/
theorem eq_of_hasDerivAt_zero (f : ℝ → ℝ) (s u : ℝ) (hCont : ContinuousOn f (Icc s u))
    (hDeriv : ∀ x ∈ Ioo s u, HasDerivAt f 0 x) : ∀ x ∈ Icc s u, f x = f s := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hEq | hLt
  · rw [hEq]
  · obtain ⟨c, _, hSlope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hLt
      (hCont.mono (Icc_subset_Icc le_rfl hx.2))
      (fun y hy => hDeriv y ⟨hy.1, hy.2.trans_le hx.2⟩)
    have h0 : (f x - f s) / (x - s) = 0 := hSlope.symm
    rcases div_eq_zero_iff.1 h0 with h | h
    · linarith
    · exact absurd h (sub_ne_zero.2 hLt.ne')

/-- A solution of `m q̈ = V'(q)` cannot rest on an open time interval at a point where
`V' ≠ 0`. -/
theorem no_rest_interval (m c s u : ℝ) (V q q' : ℝ → ℝ) (hm : m ≠ 0) (hSlope : deriv V c ≠ 0)
    (hlt : s < u)
    (hDer : ∀ τ ∈ Ioo s u, HasDerivAt q (q' τ) τ ∧ HasDerivAt q' (deriv V (q τ) / m) τ)
    (hConst : ∀ τ ∈ Ioo s u, q τ = c) : False := by
  have hq'0 : ∀ σ ∈ Ioo s u, q' σ = 0 := by
    intro σ hσ
    have h2 : HasDerivAt q 0 σ :=
      (hasDerivAt_const σ c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hσ.1 hσ.2) hConst)
    exact (hDer σ hσ).1.unique h2
  set τ : ℝ := (s + u) / 2
  have hτ : τ ∈ Ioo s u := ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩
  have h3 : HasDerivAt q' 0 τ :=
    (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) hq'0)
  have h4 := (hDer τ hτ).2.unique h3
  rw [hConst τ hτ] at h4
  rcases div_eq_zero_iff.1 h4 with h | h
  · exact hSlope h
  · exact hm h

/-- Along a bounce the path is monotone on each half and stays strictly inside `(a, b)` at
interior times. -/
theorem isBounce_mem (m a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hT : 0 < T)
    (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) (hBounce : IsBounce m V a b T q q') :
    (∀ t ∈ Icc 0 (2 * T), q t ∈ Icc a b) ∧ (∀ t ∈ Ioo 0 T, q t ∈ Ioo a b) ∧
      (∀ t ∈ Ioo T (2 * T), q t ∈ Ioo a b) := by
  obtain ⟨hDer, hqCont, -, hq0, -, hqT, hq2T, hOut, hBack⟩ := hBounce
  have hMono : MonotoneOn q (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (hqCont.mono (Icc_subset_Icc le_rfl (by linarith))) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hDer x ⟨hx.1, by linarith [hx.2]⟩).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hDer x ⟨hx.1, by linarith [hx.2]⟩).1.deriv]
      exact hOut x (Ioo_subset_Icc_self hx)
  have hAnti : AntitoneOn q (Icc T (2 * T)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc T (2 * T))
      (hqCont.mono (Icc_subset_Icc hT.le le_rfl)) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hDer x ⟨by linarith [hx.1], hx.2⟩).1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hDer x ⟨by linarith [hx.1], hx.2⟩).1.deriv]
      exact hBack x (Ioo_subset_Icc_self hx)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTl : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hTr : T ∈ Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  have h2T : 2 * T ∈ Icc T (2 * T) := ⟨by linarith, le_rfl⟩
  have hmne : m ≠ 0 := hm.ne'
  have hDerSub : ∀ s u, 0 ≤ s → u ≤ 2 * T → ∀ τ ∈ Ioo s u,
      HasDerivAt q (q' τ) τ ∧ HasDerivAt q' (deriv V (q τ) / m) τ := fun s u hs hu τ hτ =>
    hDer τ ⟨hs.trans_lt hτ.1, hτ.2.trans_le hu⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total t T with htT | htT
    · have htm : t ∈ Icc 0 T := ⟨ht.1, htT⟩
      have h1 := hMono h0 htm ht.1
      have h2 := hMono htm hTl htT
      rw [hq0] at h1; rw [hqT] at h2
      exact ⟨h1, h2⟩
    · have htm : t ∈ Icc T (2 * T) := ⟨htT, ht.2⟩
      have h1 := hAnti htm h2T ht.2
      have h2 := hAnti hTr htm htT
      rw [hq2T] at h1; rw [hqT] at h2
      exact ⟨h1, h2⟩
  · have htm : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have h1 := hMono h0 htm ht.1.le
    have h2 := hMono htm hTl ht.2.le
    rw [hq0] at h1; rw [hqT] at h2
    refine ⟨lt_of_le_of_ne h1 fun hEq => ?_, lt_of_le_of_ne h2 fun hEq => ?_⟩
    · refine no_rest_interval m a 0 t V q q' hmne hSlopeA.ne' ht.1
        (hDerSub 0 t le_rfl (by linarith [ht.2])) fun σ hσ => ?_
      have hσm : σ ∈ Icc 0 T := ⟨hσ.1.le, by linarith [hσ.2, ht.2]⟩
      have := hMono h0 hσm hσ.1.le
      have := hMono hσm htm hσ.2.le
      rw [hq0] at *
      linarith
    · refine no_rest_interval m b t T V q q' hmne hSlopeB.ne ht.2
        (hDerSub t T ht.1.le (by linarith)) fun σ hσ => ?_
      have hσm : σ ∈ Icc 0 T := ⟨by linarith [hσ.1, ht.1], hσ.2.le⟩
      have := hMono htm hσm hσ.1.le
      have := hMono hσm hTl hσ.2.le
      rw [hqT] at *
      linarith
  · have htm : t ∈ Icc T (2 * T) := Ioo_subset_Icc_self ht
    have h1 := hAnti htm h2T ht.2.le
    have h2 := hAnti hTr htm ht.1.le
    rw [hq2T] at h1; rw [hqT] at h2
    refine ⟨lt_of_le_of_ne h1 fun hEq => ?_, lt_of_le_of_ne h2 fun hEq => ?_⟩
    · refine no_rest_interval m a t (2 * T) V q q' hmne hSlopeA.ne' ht.2
        (hDerSub t (2 * T) (by linarith [ht.1]) le_rfl) fun σ hσ => ?_
      have hσm : σ ∈ Icc T (2 * T) := ⟨by linarith [hσ.1, ht.1], hσ.2.le⟩
      have := hAnti htm hσm hσ.1.le
      have := hAnti hσm h2T hσ.2.le
      rw [hq2T] at *
      linarith
    · refine no_rest_interval m b T t V q q' hmne hSlopeB.ne ht.1
        (hDerSub T t hT.le ht.2.le) fun σ hσ => ?_
      have hσm : σ ∈ Icc T (2 * T) := ⟨hσ.1.le, by linarith [hσ.2, ht.2]⟩
      have := hAnti hσm htm hσ.2.le
      have := hAnti hTr hσm hσ.1.le
      rw [hqT] at *
      linarith

/-- The time function `τ(x) = ∫_a^x dx'/√(2(V − E)/m)`. -/
noncomputable def bounceTimeFunction (m E : ℝ) (V : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ y in a..x, (Real.sqrt (2 * (V y - E) / m))⁻¹

/-- Properties of the time function: `τ(a) = 0`, continuous and strictly increasing on
`[a, b]`, derivative `1/√(2(V − E)/m)` inside. -/
theorem bounceTimeFunction_props (m E a b : ℝ) (V : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0) :
    bounceTimeFunction m E V a a = 0 ∧ ContinuousOn (bounceTimeFunction m E V a) (Icc a b) ∧
      StrictMonoOn (bounceTimeFunction m E V a) (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt (bounceTimeFunction m E V a)
        (Real.sqrt (2 * (V x - E) / m))⁻¹ x := by
  have hVCont : Continuous V := hVDiff.continuous
  obtain ⟨k, hk, hLower⟩ := barrier_lower_bound V E a b hab hVDiff hA hB hInside hSlopeA hSlopeB
  set s : ℝ → ℝ := fun x => Real.sqrt (2 * (V x - E) / m) with hs
  set g : ℝ → ℝ := fun x => (s x)⁻¹ with hg
  have hsCont : Continuous s := by simp only [hs]; fun_prop
  have hsPos : ∀ x ∈ Ioo a b, 0 < s x := fun x hx =>
    Real.sqrt_pos.2 (div_pos (by linarith [hInside x hx]) hm)
  have hgInt : IntervalIntegrable g volume a b :=
    intervalIntegrable_inv_speed m E a b k V hm hab hk hVCont hB hLower
  have hgMeas : Measurable g := hsCont.measurable.inv
  have hgPos : ∀ x ∈ Ioo a b, 0 < g x := fun x hx => inv_pos.2 (hsPos x hx)
  have hSub : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable g volume x y :=
    fun x hx y hy => hgInt.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  have hτf : bounceTimeFunction m E V a = fun x => ∫ y in a..x, g y := rfl
  rw [hτf]
  refine ⟨intervalIntegral.integral_same, ?_, ?_, ?_⟩
  · have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).1 hgInt |>.mono_set
        (by rw [uIcc_of_le hab.le]))
    rwa [uIcc_of_le hab.le] at h
  · intro x hx y hy hxy
    have hDiff : (∫ z in a..y, g z) - ∫ z in a..x, g z = ∫ z in x..y, g z :=
      intervalIntegral.integral_interval_sub_left (hSub a ⟨le_rfl, hab.le⟩ y hy)
        (hSub a ⟨le_rfl, hab.le⟩ x hx)
    have hPos : 0 < ∫ z in x..y, g z :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hSub x hx y hy)
        (fun z hz => hgPos z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩) hxy
    show (∫ z in a..x, g z) < ∫ z in a..y, g z
    linarith
  · intro x hx
    have hgCont : ContinuousAt g x := (hsCont.continuousAt).inv₀ (hsPos x hx).ne'
    exact intervalIntegral.integral_hasDerivAt_right (hSub a ⟨le_rfl, hab.le⟩ x
      (Ioo_subset_Icc_self hx)) hgMeas.stronglyMeasurable.stronglyMeasurableAtFilter hgCont

/-- **The bounce runs on the time function.** Along any bounce, `τ(q(t)) = t` on the way out
and `τ(q(t)) = 2T − t` on the way back. -/
theorem bounce_time_function (m E a b T : ℝ) (V q q' : ℝ → ℝ) (hm : 0 < m) (hab : a < b)
    (hT : 0 < T) (hVDiff : Differentiable ℝ V) (hA : V a = E) (hB : V b = E)
    (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a) (hSlopeB : deriv V b < 0)
    (hBounce : IsBounce m V a b T q q') :
    (∀ t ∈ Icc 0 T, bounceTimeFunction m E V a (q t) = t) ∧
      (∀ t ∈ Icc T (2 * T), bounceTimeFunction m E V a (q t) = 2 * T - t) := by
  obtain ⟨hτa, hτCont, -, hτDeriv⟩ :=
    bounceTimeFunction_props m E a b V hm hab hVDiff hA hB hInside hSlopeA hSlopeB
  obtain ⟨hMemAll, hMemOut, hMemBack⟩ := isBounce_mem m a b T V q q' hm hT hSlopeA hSlopeB hBounce
  have hEn := isBounce_energy m E a b T V q q' hVDiff hA hBounce hm
  obtain ⟨hDer, hqCont, -, hq0, -, -, hq2T, hOut, hBack⟩ := hBounce
  set τf := bounceTimeFunction m E V a with hτfdef
  have hsPos : ∀ x ∈ Ioo a b, 0 < Real.sqrt (2 * (V x - E) / m) := fun x hx =>
    Real.sqrt_pos.2 (div_pos (by linarith [hInside x hx]) hm)
  have hSpeed : ∀ t ∈ Icc 0 (2 * T), q' t ^ 2 = 2 * (V (q t) - E) / m := fun t ht => by
    rw [← hEn t ht]; field_simp
  have hCompCont : ∀ s u, 0 ≤ s → u ≤ 2 * T →
      ContinuousOn (fun t => τf (q t)) (Icc s u) := fun s u hs hu =>
    hτCont.comp (hqCont.mono (Icc_subset_Icc hs hu))
      (fun t ht => hMemAll t ⟨hs.trans ht.1, ht.2.trans hu⟩)
  constructor
  · have hψ := eq_of_hasDerivAt_zero (fun t => τf (q t) - t) 0 T
      ((hCompCont 0 T le_rfl (by linarith)).sub continuousOn_id) (fun t ht => by
        have hIn := hMemOut t ht
        have htm : t ∈ Ioo 0 (2 * T) := ⟨ht.1, by linarith [ht.2]⟩
        have hD := ((hτDeriv (q t) hIn).comp t (hDer t htm).1).sub (hasDerivAt_id t)
        refine hD.congr_deriv ?_
        have hv : q' t = Real.sqrt (2 * (V (q t) - E) / m) := by
          rw [← hSpeed t (Ioo_subset_Icc_self htm), Real.sqrt_sq (hOut t (Ioo_subset_Icc_self ht))]
        rw [hv, inv_mul_cancel₀ (hsPos (q t) hIn).ne']
        simp)
    intro t ht
    have h := hψ t ht
    simp only [hq0, hτa, sub_zero] at h
    linarith
  · have hψ := eq_of_hasDerivAt_zero (fun t => τf (q t) + t) T (2 * T)
      ((hCompCont T (2 * T) hT.le le_rfl).add continuousOn_id) (fun t ht => by
        have hIn := hMemBack t ht
        have htm : t ∈ Ioo 0 (2 * T) := ⟨by linarith [ht.1], ht.2⟩
        have hD := ((hτDeriv (q t) hIn).comp t (hDer t htm).1).add (hasDerivAt_id t)
        refine hD.congr_deriv ?_
        have hv : q' t = -Real.sqrt (2 * (V (q t) - E) / m) := by
          rw [← hSpeed t (Ioo_subset_Icc_self htm), Real.sqrt_sq_eq_abs,
            abs_of_nonpos (hBack t (Ioo_subset_Icc_self ht)), neg_neg]
        rw [hv, mul_neg, inv_mul_cancel₀ (hsPos (q t) hIn).ne']
        simp)
    have hEnd := hψ (2 * T) ⟨by linarith, le_rfl⟩
    simp only [hq2T] at hEnd
    rw [hτa] at hEnd
    intro t ht
    have h := hψ t ht
    linarith

/-- **Uniqueness of the bounce.** Two bounces between the same simple turning points have the
same half-period, `T = ∫_a^b dx/√(2(V − E)/m)`, and coincide in position and velocity on
`[0, 2T]`. A bounce leaving `a` at another time `τ₀` is the time translate by `τ₀`. -/
theorem bounce_unique (m E a b T₁ T₂ : ℝ) (V q₁ q₁' q₂ q₂' : ℝ → ℝ) (hm : 0 < m)
    (hab : a < b) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hVDiff : Differentiable ℝ V) (hA : V a = E)
    (hB : V b = E) (hInside : ∀ x ∈ Ioo a b, E < V x) (hSlopeA : 0 < deriv V a)
    (hSlopeB : deriv V b < 0) (hBounce₁ : IsBounce m V a b T₁ q₁ q₁')
    (hBounce₂ : IsBounce m V a b T₂ q₂ q₂') :
    T₁ = bounceTimeFunction m E V a b ∧ T₁ = T₂ ∧
      ∀ τ ∈ Icc 0 (2 * T₁), q₁ τ = q₂ τ ∧ q₁' τ = q₂' τ := by
  obtain ⟨-, -, hτMono, -⟩ :=
    bounceTimeFunction_props m E a b V hm hab hVDiff hA hB hInside hSlopeA hSlopeB
  obtain ⟨hOut₁, hBack₁⟩ :=
    bounce_time_function m E a b T₁ V q₁ q₁' hm hab hT₁ hVDiff hA hB hInside hSlopeA hSlopeB
      hBounce₁
  obtain ⟨hOut₂, hBack₂⟩ :=
    bounce_time_function m E a b T₂ V q₂ q₂' hm hab hT₂ hVDiff hA hB hInside hSlopeA hSlopeB
      hBounce₂
  have hMem₁ := (isBounce_mem m a b T₁ V q₁ q₁' hm hT₁ hSlopeA hSlopeB hBounce₁).1
  have hMem₂ := (isBounce_mem m a b T₂ V q₂ q₂' hm hT₂ hSlopeA hSlopeB hBounce₂).1
  have hEn₁ := isBounce_energy m E a b T₁ V q₁ q₁' hVDiff hA hBounce₁ hm
  have hEn₂ := isBounce_energy m E a b T₂ V q₂ q₂' hVDiff hA hBounce₂ hm
  have hqT₁ : q₁ T₁ = b := hBounce₁.2.2.2.2.2.1
  have hqT₂ : q₂ T₂ = b := hBounce₂.2.2.2.2.2.1
  have hT₁eq : T₁ = bounceTimeFunction m E V a b := by
    have h := hOut₁ T₁ ⟨hT₁.le, le_rfl⟩; rw [hqT₁] at h; exact h.symm
  have hT₂eq : T₂ = bounceTimeFunction m E V a b := by
    have h := hOut₂ T₂ ⟨hT₂.le, le_rfl⟩; rw [hqT₂] at h; exact h.symm
  have hTT : T₁ = T₂ := hT₁eq.trans hT₂eq.symm
  refine ⟨hT₁eq, hTT, fun τ hτ => ?_⟩
  have hτ₂ : τ ∈ Icc 0 (2 * T₂) := by rw [← hTT]; exact hτ
  have hPos : q₁ τ = q₂ τ := by
    refine hτMono.injOn (hMem₁ τ hτ) (hMem₂ τ hτ₂) ?_
    rcases le_total τ T₁ with hle | hle
    · rw [hOut₁ τ ⟨hτ.1, hle⟩, hOut₂ τ ⟨hτ.1, hTT ▸ hle⟩]
    · rw [hBack₁ τ ⟨hle, hτ.2⟩, hBack₂ τ ⟨hTT ▸ hle, hτ₂.2⟩, hTT]
  refine ⟨hPos, ?_⟩
  have hSq : q₁' τ ^ 2 = q₂' τ ^ 2 := by
    have h1 := hEn₁ τ hτ
    have h2 := hEn₂ τ hτ₂
    rw [hPos] at h1
    have : m / 2 * q₁' τ ^ 2 = m / 2 * q₂' τ ^ 2 := by rw [h1, h2]
    have hm2 : m / 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hm2 this
  rcases le_total τ T₁ with hle | hle
  · have h1 := hBounce₁.2.2.2.2.2.2.2.1 τ ⟨hτ.1, hle⟩
    have h2 := hBounce₂.2.2.2.2.2.2.2.1 τ ⟨hτ.1, hTT ▸ hle⟩
    rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, hSq]
  · have h1 := hBounce₁.2.2.2.2.2.2.2.2 τ ⟨hle, hτ.2⟩
    have h2 := hBounce₂.2.2.2.2.2.2.2.2 τ ⟨hTT ▸ hle, hτ₂.2⟩
    have e1 : q₁' τ = -Real.sqrt (q₁' τ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos h1, neg_neg]
    have e2 : q₂' τ = -Real.sqrt (q₂' τ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos h2, neg_neg]
    rw [e1, e2, hSq]

end Coelestis.RateTheory
