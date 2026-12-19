import LandauDamping.Limit.EquilibriumBridge.Datum

/-!
# R3 items 3 and 5 -- the explicit constants, the threshold, and the pointwise decay

Four named constants, a threshold, and `ass:P10a-analytic` itself.

## `C_{f0}` is linear in `delta0`, which is why item 5 is one inequality

`bridgeC_f0 = C_sup(d,q,lam0,1,0) * e^{lam0} * delta0` -- the embedding constant of `lem:P11-sup`,
the weight-comparison factor `e^{lam0}` of `exp_jbr_weight_le`, and cleanLD's `delta0`, multiplied.
Because that is *linear* in `delta0`, `eq:P10a-star` (`C_W * C_{f0} < e * lam0^2 / 4`) is solved by
dividing rather than searched for: `bridgeDelta0` is the threshold over the linear coefficient, with
`8` in place of `4` so the resulting inequality is strict and `1 + |C_W|` in place of `C_W` so **no
sign hypothesis on `C_W` is needed** -- cleanLD assumes `C_w > 0` and `bridge_hstar` does not use
it.

`bridgeDelta0` depends on `(d, q, lam0, C_W)` only, a **sub-list** of `thm:MV`'s own
`(C_w, d, s, M0, m, lam0, lam1, lam2)` (`:117-118`).

## Why the gradient constant is bigger

`bridgeCgrad` carries the extra factor `card (multiIndexLeDeg d q)` because the shifted family's
`q`-many `PSI`-weighted moment norms are each bounded by cleanLD's **whole** order-`(q+1)` sum
(`analyticMomentSum_shift_le`), one summand at a time. The unshifted family needs no such factor
(`analyticMomentSum_le`: the order-`q` sum is a sub-sum of the order-`(q+1)` one), which is what
keeps `C_{f0}` -- and hence the threshold `delta0` -- free of `card`.

## Interval and regime

No time variable. `d < 2q`, moments to order `q + 1`, `0 <= lam0`; the decay bounds are global in
`eta` in `R^d` and hold at the rate `lam0` exactly, in both the `<eta>` and the `||eta||` spelling.

## Source

`ass:P10a-analytic` (the pointwise decay) and `eq:P10a-star` (the threshold), as quoted by
`Limit.EquilibriumClass`; `cleanLD.tex` `thm:MV`'s `delta0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

variable {d : ℕ}

/-! ## Items 3 and 5 — the constants, and the threshold

`C_{f⁰}` comes out **linear** in `δ₀`, which is what makes item 5 one scalar inequality rather
than a search. -/

/-- **`ass:P10a-analytic`'s amplitude, explicitly.** `C_{f⁰} = C_sup(d,q,λ₀,1,0)·e^{λ₀}·δ₀` —
the embedding constant of `lem:P11-sup`, the weight-comparison factor `e^{λ₀}`, and cleanLD's
`δ₀`, linearly. -/
noncomputable def bridgeC_f0 (d q : ℕ) (lam0 delta0 : ℝ) : ℝ :=
  Csup d q lam0 1 0 * (Real.exp lam0 * delta0)

/-- The same constant for the **first** velocity moments, which is what bounds `∇f̂⁰`. It differs
from `bridgeC_f0` by the cardinality of the order-`q` multi-index set, because each of the shifted
family's `q`-many moment norms is bounded by cleanLD's *whole* order-`(q+1)` sum. -/
noncomputable def bridgeCgrad (d q : ℕ) (lam0 delta0 : ℝ) : ℝ :=
  Csup d q lam0 1 0 * (((multiIndexLeDeg d q).card : ℝ) * (Real.exp lam0 * delta0))

/-- **P13's Gevrey budget `G₀`, explicitly.** `⟨ζ⟩‖∇f̂⁰‖` costs the factor `d` of the
Fréchet-from-coordinates bridge and one `1/(λ₀−λ₁)` from `sup_{t≥0} t·e^{-(λ₀-λ₁)t}`. -/
noncomputable def bridgeG0 (d q : ℕ) (lam0 lam1 delta0 : ℝ) : ℝ :=
  bridgeC_f0 d q lam0 delta0 + (d : ℝ) * bridgeCgrad d q lam0 delta0 / (lam0 - lam1)

/-- **Item 5 — the weak-coupling threshold.** `δ₀(C_W, d, q, λ₀)`, chosen so that item 3's
`C_{f⁰}(δ₀)` satisfies `eq:P10a-star`, `C_W·C_{f⁰} < e·λ₀²/4`. Because `C_{f⁰}` is linear in `δ₀`
this is the solution of one scalar inequality: divide the threshold by the linear coefficient, with
`8` rather than `4` and `1 + |C_W|` rather than `C_W` so that the resulting inequality is strict
and needs no sign hypothesis on `C_W`. -/
noncomputable def bridgeDelta0 (d q : ℕ) (lam0 C_W : ℝ) : ℝ :=
  Real.exp 1 * lam0 ^ 2 / (8 * (1 + |C_W|) * (Csup d q lam0 1 0 * Real.exp lam0))

theorem bridgeC_f0_nonneg (d q : ℕ) (hq : d < 2 * q) {lam0 delta0 : ℝ} (hdelta0 : 0 ≤ delta0) :
    0 ≤ bridgeC_f0 d q lam0 delta0 :=
  mul_nonneg (Csup_pos d q hq lam0 1 0).le (mul_nonneg (Real.exp_nonneg _) hdelta0)

theorem bridgeCgrad_nonneg (d q : ℕ) (hq : d < 2 * q) {lam0 delta0 : ℝ} (hdelta0 : 0 ≤ delta0) :
    0 ≤ bridgeCgrad d q lam0 delta0 :=
  mul_nonneg (Csup_pos d q hq lam0 1 0).le
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.exp_nonneg _) hdelta0))

theorem bridgeDelta0_pos (d q : ℕ) (hq : d < 2 * q) {lam0 : ℝ} (hlam0 : 0 < lam0) (C_W : ℝ) :
    0 < bridgeDelta0 d q lam0 C_W := by
  have hC : (0 : ℝ) < Csup d q lam0 1 0 := Csup_pos d q hq lam0 1 0
  refine div_pos (by positivity) ?_
  exact mul_pos (by positivity) (mul_pos hC (Real.exp_pos _))

/-- **Item 5's deliverable.** At `δ₀ ≤ bridgeDelta0` the threshold `eq:P10a-star` holds, for
**every** real `C_W` — no sign hypothesis, because the definition divides by `1 + |C_W|`. -/
theorem bridge_hstar (d q : ℕ) (hq : d < 2 * q) {lam0 delta0 C_W : ℝ} (hlam0 : 0 < lam0)
    (hdelta0 : 0 ≤ delta0) (hle : delta0 ≤ bridgeDelta0 d q lam0 C_W) :
    C_W * bridgeC_f0 d q lam0 delta0 < Real.exp 1 * lam0 ^ 2 / 4 := by
  have hK : (0 : ℝ) < Csup d q lam0 1 0 * Real.exp lam0 :=
    mul_pos (Csup_pos d q hq lam0 1 0) (Real.exp_pos _)
  have hCW : (0 : ℝ) < 1 + |C_W| := by positivity
  have hE : (0 : ℝ) < Real.exp 1 * lam0 ^ 2 := by positivity
  have hCf : bridgeC_f0 d q lam0 delta0 = (Csup d q lam0 1 0 * Real.exp lam0) * delta0 := by
    rw [bridgeC_f0]; ring
  have h1 : C_W * bridgeC_f0 d q lam0 delta0
      ≤ |C_W| * ((Csup d q lam0 1 0 * Real.exp lam0) * delta0) := by
    rw [hCf]
    have hprod : (0 : ℝ) ≤ (Csup d q lam0 1 0 * Real.exp lam0) * delta0 :=
      mul_nonneg hK.le hdelta0
    exact mul_le_mul_of_nonneg_right (le_abs_self C_W) hprod
  have h2 : |C_W| * ((Csup d q lam0 1 0 * Real.exp lam0) * delta0)
      ≤ |C_W| * ((Csup d q lam0 1 0 * Real.exp lam0) * bridgeDelta0 d q lam0 C_W) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left hle hK.le
  have h3 : |C_W| * ((Csup d q lam0 1 0 * Real.exp lam0) * bridgeDelta0 d q lam0 C_W)
      = |C_W| * (Real.exp 1 * lam0 ^ 2) / (8 * (1 + |C_W|)) := by
    have hCne : Csup d q lam0 1 0 ≠ 0 := (Csup_pos d q hq lam0 1 0).ne'
    rw [bridgeDelta0]
    field_simp
  have h4 : |C_W| * (Real.exp 1 * lam0 ^ 2) / (8 * (1 + |C_W|))
      < Real.exp 1 * lam0 ^ 2 / 4 := by
    have hden : (0 : ℝ) < 8 * (1 + |C_W|) := by positivity
    rw [div_lt_iff₀ hden]
    have hexpand : Real.exp 1 * lam0 ^ 2 / 4 * (8 * (1 + |C_W|))
        = 2 * (Real.exp 1 * lam0 ^ 2) + 2 * (|C_W| * (Real.exp 1 * lam0 ^ 2)) := by ring
    rw [hexpand]
    nlinarith [abs_nonneg C_W, hE]
  linarith [h1, h2, h3.le, h3.ge, h4]

/-! ## Item 3 — the pointwise decay of every low moment

Two applications of item 1: to `f0` itself, and to the shifted family `α ↦ f0 (α + β)` for
`|β| = 1`. -/

/-- The order-`q` `Ψ`-weighted moment sum of the shifted family is bounded by cleanLD's
order-`(q+1)` sum, term by term: every shifted index `α + β` has order `≤ q + 1`, so its norm is
one summand of the whole sum. -/
theorem analyticMomentSum_shift_le {q : ℕ} {lam0 delta0 : ℝ} (hlam0 : 0 ≤ lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    {β : Fin d → ℕ} (hβ : (∑ j, β j) ≤ 1) :
    analyticMomentSum q lam0 (fun α => f0 (α + β))
      ≤ ((multiIndexLeDeg d q).card : ℝ) * (Real.exp lam0 * delta0) := by
  have hterm : ∀ α ∈ multiIndexLeDeg d q,
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ * ‖f0 (α + β) 0 ξ‖) ^ 2)
        ≤ Real.exp lam0 * delta0 := by
    intro α hα
    have hsum : (∑ j, (α + β) j) = (∑ j, α j) + (∑ j, β j) := by
      simp only [Pi.add_apply]
      exact Finset.sum_add_distrib
    have hmem : α + β ∈ multiIndexLeDeg d (q + 1) := by
      refine mem_multiIndexLeDeg.mpr ?_
      have h1 := mem_multiIndexLeDeg.mp hα
      omega
    refine le_trans (sqrt_integral_analyticWeight_le hlam0 (D.hL2 (α + β) hmem)) ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg lam0)
    exact le_trans (sqrt_integral_le_physicalMomentSum (q + 1) lam0 f0 hmem) hmom
  calc analyticMomentSum q lam0 (fun α => f0 (α + β))
      ≤ ∑ _α ∈ multiIndexLeDeg d q, (Real.exp lam0 * delta0) :=
        Finset.sum_le_sum hterm
    _ = ((multiIndexLeDeg d q).card : ℝ) * (Real.exp lam0 * delta0) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The same bound for the unshifted family, and **without** the cardinality factor: here the
order-`q` sum is a sub-sum of cleanLD's order-`(q+1)` sum, so one factor `e^{λ₀}` is the whole
cost. This is what keeps `C_{f⁰}` — and hence the threshold `δ₀` — free of `card`. -/
theorem analyticMomentSum_le {q : ℕ} {lam0 delta0 : ℝ} (hlam0 : 0 ≤ lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0) :
    analyticMomentSum q lam0 f0 ≤ Real.exp lam0 * delta0 := by
  have hsub : multiIndexLeDeg d q ⊆ multiIndexLeDeg d (q + 1) := fun α hα =>
    mem_multiIndexLeDeg.mpr (le_trans (mem_multiIndexLeDeg.mp hα) (Nat.le_succ q))
  calc analyticMomentSum q lam0 f0
      ≤ ∑ α ∈ multiIndexLeDeg d q, Real.exp lam0 * Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (Real.exp (lam0 * ‖ξ‖) * ‖f0 α 0 ξ‖) ^ 2) :=
        Finset.sum_le_sum fun α hα => sqrt_integral_analyticWeight_le hlam0 (D.hL2 α (hsub hα))
    _ = Real.exp lam0 * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
          (Real.exp (lam0 * ‖ξ‖) * ‖f0 α 0 ξ‖) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ Real.exp lam0 * physicalMomentSum (q + 1) lam0 f0 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.sqrt_nonneg _
    _ ≤ Real.exp lam0 * delta0 := mul_le_mul_of_nonneg_left hmom (Real.exp_nonneg _)

/-- **Item 3, in the `⟨η⟩` spelling.** `‖f̂⁰(η)‖ ≤ C_{f⁰}·e^{-λ₀⟨η⟩}`, which is the form `hG0bd`
needs (there the decay must beat a `⟨ζ⟩` factor). -/
theorem norm_f0_zero_le_jbr {q : ℕ} (hq : d < 2 * q) {lam0 delta0 : ℝ} (hlam0 : 0 ≤ lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖f0 0 0 η‖ ≤ bridgeC_f0 d q lam0 delta0 * Real.exp (-(lam0 * jbr η)) := by
  have hC0 : (0 : ℝ) ≤ Csup d q lam0 1 0 := (Csup_pos d q hq lam0 1 0).le
  refine le_trans (norm_zeroMode_le_analyticMomentSum q hq hlam0 f0 D.hvelFamily
    (fun k => D.hreg 0 (by simp) k) (fun α hα => D.hL2analytic hlam0
      (mem_multiIndexLeDeg.mpr (le_trans (mem_multiIndexLeDeg.mp hα) (Nat.le_succ q)))) η) ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  rw [bridgeC_f0]
  exact mul_le_mul_of_nonneg_left (analyticMomentSum_le hlam0 D hmom) hC0

/-- **Item 3.** `‖f̂⁰(η)‖ ≤ C_{f⁰}·e^{-λ₀‖η‖}` — `ass:P10a-analytic` verbatim, at the rate `λ₀`
exactly and with `C_{f⁰} = bridgeC_f0` an explicit linear function of `δ₀`. -/
theorem norm_f0_zero_le {q : ℕ} (hq : d < 2 * q) {lam0 delta0 : ℝ} (hlam0 : 0 ≤ lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖f0 0 0 η‖ ≤ bridgeC_f0 d q lam0 delta0 * Real.exp (-(lam0 * ‖η‖)) := by
  have hd0 : (0 : ℝ) ≤ delta0 := le_trans (physicalMomentSum_nonneg _ _ _) hmom
  refine le_trans (norm_f0_zero_le_jbr hq hlam0 D hmom η) ?_
  exact mul_le_mul_of_nonneg_left (exp_neg_jbr_le_exp_neg_norm hlam0 η)
    (bridgeC_f0_nonneg d q hq hd0)

/-- **Item 3, first moments.** The same exponential decay for every `f0 β`, `|β| ≤ 1`, with the
constant `bridgeCgrad`. Via the shifted family — the step `hvel`'s second level exists for. -/
theorem norm_f0_shift_le_jbr {q : ℕ} (hq : d < 2 * q) {lam0 delta0 : ℝ} (hlam0 : 0 ≤ lam0)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (D : AnalyticMomentDatum q lam0 f0)
    (hmom : physicalMomentSum (q + 1) lam0 f0 ≤ delta0)
    {β : Fin d → ℕ} (hβ : (∑ j, β j) ≤ 1) (η : EuclideanSpace ℝ (Fin d)) :
    ‖f0 β 0 η‖ ≤ bridgeCgrad d q lam0 delta0 * Real.exp (-(lam0 * jbr η)) := by
  have hC0 : (0 : ℝ) ≤ Csup d q lam0 1 0 := (Csup_pos d q hq lam0 1 0).le
  have hL2' : ∀ α ∈ multiIndexLeDeg d q, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (0 : ℝ) lam0 1 (0 : LatticeVec d) ξ
        * ‖(fun α => f0 (α + β)) α 0 ξ‖) ^ 2) := by
    intro α hα
    have hsum : (∑ j, (α + β) j) = (∑ j, α j) + (∑ j, β j) := by
      simp only [Pi.add_apply]
      exact Finset.sum_add_distrib
    have hmem : α + β ∈ multiIndexLeDeg d (q + 1) := by
      refine mem_multiIndexLeDeg.mpr ?_
      have h1 := mem_multiIndexLeDeg.mp hα
      omega
    exact D.hL2analytic hlam0 hmem
  have hcore := norm_zeroMode_le_analyticMomentSum q hq hlam0 (fun α => f0 (α + β))
    (D.hvelShift β) (D.hregShift hβ) hL2' η
  have hlhs : ‖f0 β 0 η‖ ≤ Csup d q lam0 1 0 * analyticMomentSum q lam0 (fun α => f0 (α + β))
      * Real.exp (-(lam0 * jbr η)) := by simpa using hcore
  refine le_trans hlhs ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  rw [bridgeCgrad]
  exact mul_le_mul_of_nonneg_left (analyticMomentSum_shift_le hlam0 D hmom hβ) hC0

end Limit

end LandauDamping
