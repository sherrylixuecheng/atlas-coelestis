import LandauDamping.Limit.Existence.Rhs
import LandauDamping.Volterra.Resolvent.Scalars
import LandauDamping.Echo.ExponentAlgebra

/-!
# P20b Layer G1 — the analytic atoms of the Gevrey upgrade

Blueprint items 39–41: the three scalar/measure-theoretic facts Part B's envelope calculus spends,
and nothing else. No Landau-damping object of the existence construction appears in this file — its
declarations mention only `Real.exp`, `Real.rpow`, `CylinderFourier.latticeNorm`, `jbr` and
`CylinderFourier.mixedBracket`.

## The three atoms

* **Item 39, the Gaussian beats the Gevrey gain.** `e^{λu^s}·e^{−μu²} ≤ e^{Λ}·e^{−(μ/2)u²}` for
  `0 < s < 2`: *half* the Gaussian pays for the whole Gevrey factor and the other half survives.
  ⚠ This is **not** written from scratch: it is a short adapter over the landed
  `GevreyScalarInequalities.exp_gevrey_mul_exp_neg_le` (`Volterra/Resolvent/Scalars.lean:159`) at
  `x := u²`, `s := s/2`, `mu := μ/2`, whose constant `GevreyScalarInequalities.supGevrey` is the
  *sharp* supremum (`isGreatest_supGevrey`), attained at the blueprint's own
  `u_* = (λ s/(2μ))^{1/(2−s)}`. The retained half-Gaussian is what closes risk **R-B1** at item 49
  rather than merely mitigating it.
* **Item 40, the lattice sum.** `∑_k e^{−δ|k|^s} < ∞` for every `δ, s > 0`. Adapter over
  `Echo.summable_exp_neg_latMag_rpow` (`Echo/ExponentAlgebra.lean:557`), whose `latMag` *is*
  `CylinderFourier.latticeNorm` by definition. That lemma is gated at `s ≤ 1`; the blueprint's item
  is stated at every `s > 0`, and the gap is closed here by comparison at `min s 1` — legitimate
  because `latticeNorm k` is either `0` or `≥ 1`, never strictly between.
* **Item 41, the fibre integral.** `∫ ⟨η⟩^σ e^{−δ⟨η⟩^s} dη < ∞`. This one is genuinely new; its
  route is the landed `Gevrey.integrable_exp_neg_mul_jbr`'s — dominate by `C⟨η⟩^{−(d+1)}` using
  `Analysis.rpow_mul_exp_neg_rpow_le` and finish with Mathlib's
  `integrable_rpow_neg_one_add_norm_sq` — generalized from `s = 1` and no weight to every `s > 0`
  and every `σ ≥ 0`. ⚠ The blueprint's `Integrable.fintype_prod` sketch is **not** used: every
  landed use of that lemma in this repository is on the literal `Pi` type `X d`, not on
  `EuclideanSpace ℝ (Fin d)` (see `Base/.../SymbolBound.lean:47`'s own warning).

## Two things this file does *not* re-prove

`Limit.jbr_le_mixedBracket` (`Limit/FieldUniform.lean:108`) is landed and is used here rather than
restated; it was rediscovered exactly the way `run_acceleration.md` §2 says such things are
rediscovered, by a duplicate-name rejection. `Limit.mixedBracket_zero_mode`
(`Existence/Rhs.lean:77`) is landed too — the re-pricing record's claim that "that name does not
exist" is stale.

## Placement

Item 39 is written in namespace `GevreyScalarInequalities`, beside the lemma it adapts, for exactly
the reason `Volterra/Resolvent/Scalars.lean`'s own docstring gives: it carries no Landau-damping
content and is earmarked for promotion (`PROM-P20-gaussian-gevrey` item (1), whose absence claim
`_formalization/p20b_moment_hierarchy_and_gevrey.blueprint.md` §−2.4 corrects, and
`PROM-P10-scalars`). Writing it in the destination namespace makes the move textual. Items 40 and
41 mention `LatticeVec`/`jbr`/`mixedBracket` and sit in `Limit`.

## Interval and regime

Item 39: every `0 ≤ lam`, `0 < s < 2`, `0 < mu`, `0 ≤ u`. Item 40: every `d`, `0 < delta`,
`0 < s`. Item 41: every `d`, `0 < delta`, `0 < s`, `0 ≤ sigma`.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex` H34–H36 are what these atoms are
eventually spent on; the atoms themselves are analysis facts and carry no source label.
-/

open CylinderFourier Geometry MeasureTheory PeriodicBox

noncomputable section

/-! ## Item 39 — half the Gaussian pays for the Gevrey gain -/

namespace GevreyScalarInequalities

/-- **The Gaussian-versus-Gevrey constant** `Γ(λ, s, μ) = Λ(λ, μ/2, s/2)`, where `Λ` is the landed
sharp supremum `GevreyScalarInequalities.supGevrey`.

By `isGreatest_supGevrey` this is exactly `sup_{u ≥ 0} (λ u^s − (μ/2) u²)`, attained at
`u_* = (λ s / μ)^{1/(2−s)}` — the blueprint's maximizer at the halved Gaussian coefficient. Named
for all real arguments; it is a valid upper bound in the regime of
`exp_gevrey_mul_exp_neg_mul_sq_le`'s hypotheses. -/
def gevGaussSup (lam s mu : ℝ) : ℝ := supGevrey lam (mu / 2) (s / 2)

theorem gevGaussSup_def (lam s mu : ℝ) : gevGaussSup lam s mu = supGevrey lam (mu / 2) (s / 2) :=
  rfl

/-- `0 ≤ Γ(λ, s, μ)` for `0 ≤ lam`, `0 ≤ mu`, `0 ≤ s ≤ 2` — `supGevrey_nonneg` at the halved
arguments. -/
theorem gevGaussSup_nonneg {lam s mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs0 : 0 ≤ s)
    (hs2 : s ≤ 2) : 0 ≤ gevGaussSup lam s mu := by
  rw [gevGaussSup_def]
  exact supGevrey_nonneg hlam (by linarith) (by linarith) (by linarith)

/-- **Blueprint item 39.** For `0 ≤ λ`, `0 < s < 2`, `0 < μ` and `0 ≤ u`,

    e^{λ u^s} · e^{−μ u²} ≤ e^{Γ(λ,s,μ)} · e^{−(μ/2) u²} .

Half of the Gaussian pays for the Gevrey gain and **half survives** — which is the property item 48
and item 49 need, and which the blueprint's own statement (a bare constant on the right) does not
have.

The proof is `GevreyScalarInequalities.exp_gevrey_mul_exp_neg_le` at `x := u²`, `s := s/2`,
`mu := μ/2`, plus the `rpow` identity `(u²)^{s/2} = u^s`.

Faithfulness: exact in shape — the blueprint item drops the surviving half-Gaussian and states a
bare constant on the right; this keeps it. **Not simply "stronger" as a bound**, though: the
retained-decay shape and the constant are two different axes, and only the first is sharper here.
`Γ(λ,s,μ) = sup(λu^s − (μ/2)u²)` is the sup at the *halved* penalty `μ/2`, hence strictly larger
(weaker) than the blueprint's own `sup(λu^s − μu²)` at the full penalty `μ` — a smaller quadratic
penalty always admits a larger supremum. The two constants are not compared anywhere downstream (no
item cites the blueprint's literal constant), so this is immaterial, but it is not "exact" either;
see the module page. No source label. -/
theorem exp_gevrey_mul_exp_neg_mul_sq_le {lam s mu u : ℝ} (hlam : 0 ≤ lam) (hs0 : 0 < s)
    (hs2 : s < 2) (hmu : 0 < mu) (hu : 0 ≤ u) :
    Real.exp (lam * u ^ s) * Real.exp (-(mu * u ^ 2))
      ≤ Real.exp (gevGaussSup lam s mu) * Real.exp (-(mu / 2 * u ^ 2)) := by
  have hx : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have hpow : (u ^ 2 : ℝ) ^ (s / 2) = u ^ s := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu]
    congr 1
    push_cast
    ring
  have h := exp_gevrey_mul_exp_neg_le (c := lam) (mu := mu / 2) (s := s / 2) (x := u ^ 2)
    hlam (by linarith) (by linarith) (by linarith) hx
  rw [hpow] at h
  have hL : (-(2 * (mu / 2) * u ^ 2) : ℝ) = -(mu * u ^ 2) := by ring
  rw [hL] at h
  rw [gevGaussSup_def]
  exact h

/-- **Item 39, with the surviving half-Gaussian discarded** — the bare-constant form the blueprint
item states, obtained from `exp_gevrey_mul_exp_neg_mul_sq_le` by `e^{−(μ/2)u²} ≤ 1`. Used where the
remaining decay is not needed. -/
theorem exp_gevrey_mul_exp_neg_mul_sq_le_const {lam s mu u : ℝ} (hlam : 0 ≤ lam) (hs0 : 0 < s)
    (hs2 : s < 2) (hmu : 0 < mu) (hu : 0 ≤ u) :
    Real.exp (lam * u ^ s) * Real.exp (-(mu * u ^ 2)) ≤ Real.exp (gevGaussSup lam s mu) := by
  refine le_trans (exp_gevrey_mul_exp_neg_mul_sq_le hlam hs0 hs2 hmu hu) ?_
  have hle : Real.exp (-(mu / 2 * u ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : (0 : ℝ) ≤ mu / 2 * u ^ 2 := by positivity
    linarith
  calc Real.exp (gevGaussSup lam s mu) * Real.exp (-(mu / 2 * u ^ 2))
      ≤ Real.exp (gevGaussSup lam s mu) * 1 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (gevGaussSup lam s mu) := mul_one _

end GevreyScalarInequalities

namespace LandauDamping

namespace Limit

open GevreyScalarInequalities

variable {d : ℕ}

/-! ## Item 40 — the stretched-exponential lattice sum -/

/-- **Blueprint item 40.** `∑_{k ∈ ℤ^d} e^{−δ|k|^s} < ∞` for every `δ > 0` and every `s > 0`.

At `s ≤ 1` this is the landed `Echo.summable_exp_neg_latMag_rpow` verbatim (`Echo.latMag` *is*
`CylinderFourier.latticeNorm`). At `s > 1` it is that lemma at the exponent `s' = min s 1`,
compared termwise: `|k|` is either `0` (both sides `0` at any positive exponent) or `≥ 1`
(`Limit.one_le_latticeNorm`), where `σ ↦ x^σ` is monotone — so `|k|^{s'} ≤ |k|^s` for *every* `k`,
with no exceptional finite set to remove.

Faithfulness: exact (helper; no source label). -/
theorem summable_exp_neg_latticeNorm_rpow {delta s : ℝ} (hdelta : 0 < delta) (hs : 0 < s) :
    Summable (fun k : LatticeVec d => Real.exp (-(delta * latticeNorm k ^ s))) := by
  set s' : ℝ := min s 1 with hs'def
  have hs'0 : 0 < s' := lt_min hs zero_lt_one
  have hs'1 : s' ≤ 1 := min_le_right _ _
  have hs's : s' ≤ s := min_le_left _ _
  have hbase : Summable (fun k : LatticeVec d => Real.exp (-(delta * latticeNorm k ^ s'))) := by
    have h := Echo.summable_exp_neg_latMag_rpow (d := d) hdelta hs'0 hs'1
    refine h.congr fun k => ?_
    rw [Echo.latMag, neg_mul]
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hbase
  refine Real.exp_le_exp.mpr ?_
  have hcmp : latticeNorm k ^ s' ≤ latticeNorm k ^ s := by
    by_cases hk : k = 0
    · subst hk
      have hz : latticeNorm (0 : LatticeVec d) = 0 := by rw [latticeNorm_eq_zero]
      rw [hz, Real.zero_rpow (ne_of_gt hs'0), Real.zero_rpow (ne_of_gt hs)]
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_latticeNorm hk) hs's
  nlinarith [hcmp, hdelta]

/-! ## Item 41 — the stretched-exponential fibre integral -/

/-- Continuity of `η ↦ ⟨η⟩` on the velocity fibre; `jbr` is `√(1 + ‖·‖²)`. -/
theorem continuous_jbr_fibre :
    Continuous (fun η : EuclideanSpace ℝ (Fin d) => jbr η) := by
  simp only [jbr]
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- Continuity of `η ↦ ⟨η⟩^σ · e^{−δ⟨η⟩^s}` on the velocity fibre — the measurability side of
item 41's domination. -/
theorem continuous_rpow_mul_exp_neg_jbr_rpow (delta s sigma : ℝ) :
    Continuous (fun η : EuclideanSpace ℝ (Fin d) =>
      jbr η ^ sigma * Real.exp (-(delta * jbr η ^ s))) := by
  have hj : Continuous (fun η : EuclideanSpace ℝ (Fin d) => jbr η) := continuous_jbr_fibre
  have hne : ∀ η : EuclideanSpace ℝ (Fin d), jbr η ≠ 0 ∨ (0 : ℝ) ≤ sigma :=
    fun η => Or.inl (jbr_pos η).ne'
  have hne' : ∀ η : EuclideanSpace ℝ (Fin d), jbr η ≠ 0 ∨ (0 : ℝ) ≤ s :=
    fun η => Or.inl (jbr_pos η).ne'
  exact (hj.rpow_const hne).mul
    (Real.continuous_exp.comp ((continuous_const.mul (hj.rpow_const hne')).neg))

/-- **Blueprint item 41, the polynomially weighted form.**

    ∫_{ℝ^d} ⟨η⟩^σ · e^{−δ⟨η⟩^s} dη < ∞    for `0 < δ`, `0 < s`, `0 ≤ σ`.

The domination route of the landed `Gevrey.integrable_exp_neg_mul_jbr`, generalized: the landed
`Analysis.rpow_mul_exp_neg_rpow_le` at the exponent `p = σ + d + 1` gives
`⟨η⟩^{σ+d+1}·e^{−δ⟨η⟩^s} ≤ C`, i.e. `⟨η⟩^σ·e^{−δ⟨η⟩^s} ≤ C·⟨η⟩^{−(d+1)}`, and
`⟨η⟩^{−(d+1)} = (1+‖η‖²)^{−(d+1)/2}` is Mathlib's `integrable_rpow_neg_one_add_norm_sq` at
`finrank = d < d+1`.

⚠ Deliberately **not** the blueprint's `Integrable.fintype_prod` route: that lemma is used in this
repository only on the literal `Pi` type `X d`, never on `EuclideanSpace ℝ (Fin d)`.

Faithfulness: exact (helper; no source label). -/
theorem integrable_rpow_mul_exp_neg_jbr_rpow {delta s sigma : ℝ} (hdelta : 0 < delta)
    (hs : 0 < s) (hsigma : 0 ≤ sigma) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      jbr η ^ sigma * Real.exp (-(delta * jbr η ^ s))) volume := by
  set p : ℝ := sigma + ((d : ℝ) + 1) with hpdef
  have hp0 : (0 : ℝ) ≤ p := by positivity
  set C : ℝ := (p / s / delta) ^ (p / s) * Real.exp (-(p / s)) with hCdef
  have hnr : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)) < (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hdom : Integrable
      (fun η : EuclideanSpace ℝ (Fin d) => C * ((1 : ℝ) + ‖η‖ ^ 2) ^ (-((d : ℝ) + 1) / 2))
      volume := (integrable_rpow_neg_one_add_norm_sq hnr).const_mul C
  refine hdom.mono' (continuous_rpow_mul_exp_neg_jbr_rpow delta s sigma).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => ?_)
  have hjpos : (0 : ℝ) < jbr η := jbr_pos η
  have hjr : jbr η ^ (-((d : ℝ) + 1)) = ((1 : ℝ) + ‖η‖ ^ 2) ^ (-((d : ℝ) + 1) / 2) := by
    rw [jbr, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsharp := Analysis.rpow_mul_exp_neg_rpow_le (p := p) (lam := delta) (s := s) (u := jbr η)
    hp0 hdelta hs hjpos.le
  have hsplit : jbr η ^ sigma = jbr η ^ (-((d : ℝ) + 1)) * jbr η ^ p := by
    rw [← Real.rpow_add hjpos]
    congr 1
    rw [hpdef]
    ring
  have hnegpow : (0 : ℝ) < jbr η ^ (-((d : ℝ) + 1)) := Real.rpow_pos_of_pos hjpos _
  have hval : jbr η ^ sigma * Real.exp (-(delta * jbr η ^ s))
      ≤ C * jbr η ^ (-((d : ℝ) + 1)) := by
    rw [hsplit]
    calc jbr η ^ (-((d : ℝ) + 1)) * jbr η ^ p * Real.exp (-(delta * jbr η ^ s))
        = jbr η ^ (-((d : ℝ) + 1)) * (jbr η ^ p * Real.exp (-(delta * jbr η ^ s))) := by ring
      _ ≤ jbr η ^ (-((d : ℝ) + 1)) * C := mul_le_mul_of_nonneg_left hsharp hnegpow.le
      _ = C * jbr η ^ (-((d : ℝ) + 1)) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hjr]
  exact hval

/-- **Blueprint item 41, the unweighted form**: `∫ e^{−δ⟨η⟩^s} dη < ∞`. The weighted form at
`σ = 0`, where `⟨η⟩^0 = 1`. -/
theorem integrable_exp_neg_jbr_rpow {delta s : ℝ} (hdelta : 0 < delta) (hs : 0 < s) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => Real.exp (-(delta * jbr η ^ s))) volume := by
  have h := integrable_rpow_mul_exp_neg_jbr_rpow (d := d) (sigma := 0) hdelta hs le_rfl
  simpa using h

/-- **The mixed-bracket form of item 41**, which is what `GlobalData13`'s `hL2` and `hfinA` read:
the mode `k` is fixed and the integral is over the velocity fibre. `⟨η⟩ ≤ ⟨k,η⟩`
(`Limit.jbr_le_mixedBracket`) makes the mixed-bracket integrand pointwise smaller, at nonnegative
exponent. -/
theorem integrable_exp_neg_mixedBracket_rpow {delta s : ℝ} (hdelta : 0 < delta) (hs : 0 < s)
    (k : LatticeVec d) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(delta * mixedBracket k η ^ s))) volume := by
  have hcont : Continuous (fun η : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(delta * mixedBracket k η ^ s))) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_mixedBracket_rpow s k)).neg)
  refine (integrable_exp_neg_jbr_rpow (d := d) hdelta hs).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hcmp : jbr η ^ s ≤ mixedBracket k η ^ s :=
    Real.rpow_le_rpow (jbr_pos η).le (jbr_le_mixedBracket k η) hs.le
  nlinarith [hcmp, hdelta]

/-! ## The bracket split that separates the lattice sum from the fibre integral -/

/-- **`⟨k,η⟩^s ≥ ½(|k|^s + ⟨η⟩^s)` for `0 ≤ s`.**

Both `|k| ≤ ⟨k,η⟩` (`latticeNorm_le_mixedBracket`) and `⟨η⟩ ≤ ⟨k,η⟩`
(`Limit.jbr_le_mixedBracket`), so each of the two summands is at most `⟨k,η⟩^s` and their average
is too. This is what turns item 55's single Gevrey decay into the *product* of a lattice sum
(item 40) and a fibre integral (item 41). -/
theorem half_add_le_mixedBracket_rpow {s : ℝ} (hs : 0 ≤ s) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    (latticeNorm k ^ s + jbr η ^ s) / 2 ≤ mixedBracket k η ^ s := by
  have h1 : latticeNorm k ^ s ≤ mixedBracket k η ^ s :=
    Real.rpow_le_rpow (latticeNorm_nonneg k) (latticeNorm_le_mixedBracket k η) hs
  have h2 : jbr η ^ s ≤ mixedBracket k η ^ s :=
    Real.rpow_le_rpow (jbr_pos η).le (jbr_le_mixedBracket k η) hs
  linarith

end Limit

end LandauDamping

end
