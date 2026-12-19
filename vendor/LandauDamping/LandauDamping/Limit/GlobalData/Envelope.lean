import LandauDamping.Limit.GlobalData.Modulus

/-!
# P22 Layer D — the Gevrey envelope consequences at an **arbitrary** Sobolev order

`Limit/GlobalData/Modulus.lean` (P22 Layer C, item C1) proves that a Gevrey envelope at **any**
positive radius `λ'` beats the Sobolev–Gevrey weight at **every** weight radius `μ`, because the
weight's Gevrey exponent is `P.s` while the envelope's is `P.sstar` and `LDParameters.hs` makes the
first strictly smaller. That statement is pinned to the **energy** Sobolev order `P.sigma + 1`,
which is the only order Layer C consumes.

Layer D consumes three further orders and cannot use it as landed:

* `GlobalData09.forcingPre`'s `hfinD` slot is at the **dissipation** order `σ + s/2 + 1`
  (`Limit.forcingPre_of_solution`), one half-power of `s` above the energy order;
* the commutator pairing's absolute convergence (`Limit.habs_of_solution`) pairs the energy carrier
  against itself and against the streaming symbol, producing the orders `σ + 2` and `2σ + 3` at the
  doubled radius `2λ(t)`;
* `prop:P07-bg-quantified`'s `Θ⁰`-budget (`Limit.thetaZeroSq_of_gevBound`) is at order `σ + 2`, on
  the velocity fibre `k = 0`.

## What is proved here, and why it is a reduction rather than a re-derivation

`exists_sobolevGevreyWeight_gevBound_exp_le_order` is Layer C's workhorse with the Sobolev order a
free real parameter. It is **derived** from the pinned form rather than re-proved: writing
`Ψ_{r,μ,s} = ⟨k,η⟩^{r−σ−1}·Ψ_{σ+1,μ,s}` (`Limit.sobolevGevreyWeight_order_shift`) and
`p := max (r − σ − 1) 0 ≥ 0`, the surplus polynomial factor obeys `⟨k,η⟩^{r−σ−1} ≤ ⟨k,η⟩^{p}`
(the bracket is `≥ 1`) and is absorbed into a **quarter** of the envelope's radius by
`Analysis.rpow_mul_exp_neg_rpow_le`, leaving `e^{−(λ'/4)⟨k,η⟩^{s_*}}` as the margin instead of the
pinned form's `e^{−(λ'/2)⟨k,η⟩^{s_*}}`. No case split on the sign of `r − σ − 1` is needed and no
step of Layer C's proof is repeated.

The order being free is what makes `Limit.weightedCoeffSq_ne_top_of_gevBound_order` usable at the
dissipation order; at `r = P.sigma + 1` it is Layer C's `Limit.weightedCoeffSq_ne_top_of_gevBound`
with a weaker margin and the same conclusion.

## Interval and regime

Every `d`, every real Sobolev order `r` (**no sign condition** — the reduction never needs one),
every weight radius `μ ≥ 0`, every envelope radius `λ' > 0`, every real `G` and every coefficient
field. No time, no multi-index, no solution.

## Source

No source label: these are the order-parametric forms of `Limit/GlobalData/Modulus.lean`'s own
helpers, which carry none either. The mathematics they serve is
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (`eq:P08-main`'s dissipation carrier) and
`IntakeTex/P07_background_pedantic.tex` (`eq:P07-Theta0`).

## Main declarations

* `exists_sobolevGevreyWeight_gevBound_exp_le_order` -- the pointwise workhorse at a free order.
* `exists_sq_sobolevGevreyWeight_gevBound_exp_le_order` -- its squared form.
* `weightedCoeffSq_ne_top_of_gevBound_order` -- item C1 at a free order.
* `lintegral_ofReal_exp_neg_jbr_rpow_ne_top` -- the fibre-only companion of
  `Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The pointwise workhorse, at a free Sobolev order -/

/-- **The Sobolev–Gevrey weight at an arbitrary order is beaten by a Gevrey envelope**, with a
stretched-exponential margin:

    Ψ_{r,μ,s}(k,η)·‖c(k,η)‖ ≤ K·e^{−(λ'/4)⟨k,η⟩^{s_*}} ,

for **any** real `r`, **any** `μ ≥ 0` and **any** `λ' > 0`, with `K` bound outside `c`, `k` and `η`.

This is `Limit.exists_sobolevGevreyWeight_gevBound_exp_le` (item C1's workhorse, pinned at the
energy order `σ + 1`) with the order freed. The reduction is the order shift
`Ψ_{r,μ,s} = ⟨k,η⟩^{r−σ−1}Ψ_{σ+1,μ,s}` followed by `⟨k,η⟩^{r−σ−1} ≤ ⟨k,η⟩^{p}` at
`p = max (r−σ−1) 0` (legitimate because `⟨k,η⟩ ≥ 1`, `Limit.one_le_mixedBracket`), and then the
polynomial absorption `Analysis.rpow_mul_exp_neg_rpow_le` against a quarter of the envelope's
radius. **The margin is `λ'/4`, not the pinned form's `λ'/2`** — that quarter is what pays for the
surplus polynomial order, and no consumer in Layer D needs more.

Interval and regime: every `d`, every real `r`, every `μ ≥ 0`, every `λ' > 0`, every real `G`,
every coefficient field.

Faithfulness: exact (helper; no source label). -/
theorem exists_sobolevGevreyWeight_gevBound_exp_le_order (P : LDParameters d) {r mu lam' : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') (G : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam' P.sstar G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        sobolevGevreyWeight r mu P.s k η * ‖c k η‖
          ≤ K * Real.exp (-(lam' / 4 * mixedBracket k η ^ P.sstar)) := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  obtain ⟨K, hK0, hK⟩ := exists_sobolevGevreyWeight_gevBound_exp_le P hmu hlam' G
  set p : ℝ := max (r - (P.sigma + 1)) 0 with hpdef
  have hp0 : (0 : ℝ) ≤ p := le_max_right _ _
  set A : ℝ := polyGevAbsorbConst p (lam' / 4) P.sstar with hAdef
  have hA0 : (0 : ℝ) ≤ A := polyGevAbsorbConst_nonneg hp0 (by linarith) hs0.le
  refine ⟨K * A, mul_nonneg hK0 hA0, fun c hc k η => ?_⟩
  set B : ℝ := mixedBracket k η ^ P.sstar with hBdef
  have hX1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
  have hXpos : (0 : ℝ) < mixedBracket k η := lt_of_lt_of_le zero_lt_one hX1
  -- the surplus polynomial factor, at a nonnegative exponent
  have hsurp : mixedBracket k η ^ (r - (P.sigma + 1)) ≤ mixedBracket k η ^ p :=
    Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
  have hsurp0 : (0 : ℝ) ≤ mixedBracket k η ^ (r - (P.sigma + 1)) :=
    Real.rpow_nonneg hXpos.le _
  have hpnn : (0 : ℝ) ≤ mixedBracket k η ^ p := Real.rpow_nonneg hXpos.le _
  -- the absorption of the surplus into a quarter of the envelope's radius
  have habs : mixedBracket k η ^ p * Real.exp (-(lam' / 4 * B)) ≤ A := by
    rw [hAdef, polyGevAbsorbConst, hBdef]
    exact Analysis.rpow_mul_exp_neg_rpow_le (p := p) (lam := lam' / 4) (s := P.sstar)
      (u := mixedBracket k η) hp0 (by linarith) hs0 hXpos.le
  have hbase := hK c hc k η
  have hbase0 : (0 : ℝ) ≤ sobolevGevreyWeight (P.sigma + 1) mu P.s k η * ‖c k η‖ :=
    mul_nonneg (sobolevGevreyWeight_pos _ _ _ k η).le (norm_nonneg _)
  have hid : Real.exp (-(lam' / 2 * B))
      = Real.exp (-(lam' / 4 * B)) * Real.exp (-(lam' / 4 * B)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- the order shift `Ψ_{r} = ⟨k,η⟩^{r−σ−1}·Ψ_{σ+1}`; only the polynomial factor moves
  have hshift : sobolevGevreyWeight r mu P.s k η
      = mixedBracket k η ^ (r - (P.sigma + 1)) * sobolevGevreyWeight (P.sigma + 1) mu P.s k η := by
    rw [sobolevGevreyWeight, sobolevGevreyWeight, ← mul_assoc,
      ← Real.rpow_add hXpos]
    ring_nf
  calc sobolevGevreyWeight r mu P.s k η * ‖c k η‖
      = mixedBracket k η ^ (r - (P.sigma + 1))
          * (sobolevGevreyWeight (P.sigma + 1) mu P.s k η * ‖c k η‖) := by
        rw [hshift]; ring
    _ ≤ mixedBracket k η ^ p * (K * Real.exp (-(lam' / 2 * B))) := by
        exact mul_le_mul hsurp hbase hbase0 hpnn
    _ = K * (mixedBracket k η ^ p * Real.exp (-(lam' / 4 * B))) * Real.exp (-(lam' / 4 * B)) := by
        rw [hid]; ring
    _ ≤ K * A * Real.exp (-(lam' / 4 * B)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left habs hK0) (Real.exp_pos _).le

/-- **The squared form of the order-free workhorse**, which is the shape every consumer reads: the
weighted coefficient square's integrand is `Ψ²‖·‖²`. Squaring and folding
`e^{−(λ'/4)B}·e^{−(λ'/4)B}` into `e^{−(λ'/2)B}`; the constant is the square of the previous one.

Faithfulness: exact (helper; no source label). -/
theorem exists_sq_sobolevGevreyWeight_gevBound_exp_le_order (P : LDParameters d) {r mu lam' : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') (G : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : MixedCoeffField d d, GevBound lam' P.sstar G c →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        sobolevGevreyWeight r mu P.s k η ^ 2 * ‖c k η‖ ^ 2
          ≤ K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.sstar)) := by
  obtain ⟨K, _hK0, hK⟩ := exists_sobolevGevreyWeight_gevBound_exp_le_order P (r := r) hmu hlam' G
  refine ⟨K ^ 2, sq_nonneg K, fun c hc k η => ?_⟩
  have h1 := hK c hc k η
  have hsq : (K * Real.exp (-(lam' / 4 * mixedBracket k η ^ P.sstar))) ^ 2
      = K ^ 2 * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.sstar)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [← mul_pow]
  calc (sobolevGevreyWeight r mu P.s k η * ‖c k η‖) ^ 2
      ≤ (K * Real.exp (-(lam' / 4 * mixedBracket k η ^ P.sstar))) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (sobolevGevreyWeight_pos _ _ _ k η).le (norm_nonneg _)) h1 2
    _ = _ := hsq

/-! ## Item C1 at a free Sobolev order -/

/-- **P22 item C1, with the Sobolev order freed** — a Gevrey envelope at any positive radius makes
the Sobolev–Gevrey coefficient square finite at **every** real order and every nonnegative weight
radius.

    𝓜_{Ψ_{r,μ,s}}(c) = ∑_k ∫ Ψ²‖c‖² dη ≠ ⊤   whenever  GevBound λ' s_* G c,  λ' > 0,  μ ≥ 0 .

At `r = P.sigma + 1` this is `Limit.weightedCoeffSq_ne_top_of_gevBound`. The orders Layer D needs
are `P.sigma + P.s / 2 + 1` (`GlobalData09.forcingPre`'s dissipation slot) and `P.sigma + 2`.

Interval and regime: every `d`, every real `r`, every `μ ≥ 0`, every `λ' > 0`, every real `G`,
every coefficient field — no time, no multi-index, no solution.

Faithfulness: exact. -/
theorem weightedCoeffSq_ne_top_of_gevBound_order (P : LDParameters d) {r mu lam' G : ℝ}
    (hmu : 0 ≤ mu) (hlam' : 0 < lam') {c : MixedCoeffField d d}
    (h : GevBound lam' P.sstar G c) :
    weightedCoeffSq (sobolevGevreyWeight r mu P.s) (mixedCoeffUncurry c) ≠ ⊤ := by
  have hs0 : (0 : ℝ) < P.sstar := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  obtain ⟨K, hK0, hK⟩ :=
    exists_sq_sobolevGevreyWeight_gevBound_exp_le_order P (r := r) hmu hlam' G
  rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le)]
  have hle : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight r mu P.s k η ^ 2
          * ‖mixedCoeffUncurry c (k, η)‖ ^ 2))
      ≤ ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (K * Real.exp (-(lam' / 2 * mixedBracket k η ^ P.sstar))) :=
    ENNReal.tsum_le_tsum fun k =>
      lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hK c h k η)
  exact ne_top_of_le_ne_top
    (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := K) hK0
      (by linarith) hs0) hle

/-! ## The fibre-only companion -/

/-- **A stretched-exponential majorant has finite mass on a single velocity fibre.**

    ∫ C·e^{−gap·⟨ξ⟩^{s}} dξ < ∞   for  C ≥ 0, gap > 0, s > 0 .

The `k`-free sibling of `Limit.tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top`, which the
`Θ⁰`-budget of `prop:P07-bg-quantified` reads (its integrals are over the velocity fibre alone).
`Limit.integrable_exp_neg_jbr_rpow` supplies the Bochner integrability and
`MeasureTheory.ofReal_integral_eq_lintegral_ofReal` crosses to `[0,∞]`.

Interval and regime: every `d`, every `C ≥ 0`, every `gap > 0`, every `s > 0`.

Faithfulness: exact (helper; no source label). -/
theorem lintegral_ofReal_exp_neg_jbr_rpow_ne_top {C gap s : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hs : 0 < s) :
    (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (C * Real.exp (-(gap * jbr ξ ^ s)))) ≠ ⊤ := by
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      C * Real.exp (-(gap * jbr ξ ^ s))) volume :=
    (integrable_exp_neg_jbr_rpow (d := d) hgap hs).const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ξ => mul_nonneg hC (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

end

end Limit

end LandauDamping
