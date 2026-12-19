import LandauDamping.Limit.Existence.Envelope

/-!
# P20 graded barrier — the envelope of a whole velocity-moment order, as a number

`_formalization/p20_apriori_barrier.blueprint.md` §10, items 12 and 13. Two utilities with no
estimate content, both needed before the graded Grönwall of `Barrier/GradedGrowth.lean` can be
stated at all.

## 1. `Limit.envSupOrder` — the order-indexed twin of `Limit.envSup`

The graded barrier controls `momentOf w t β` for **every** multi-index `β` of a given total order
`n = ∑ j, β j` by a single real, so the Grönwall's unknown is

    envSupOrder q₀ n b  =  sup { ⟨k,η⟩^{q₀}·‖b β k η‖ : ∑ β = n, k, η } ,

a supremum over an index set that carries the subtype slot `{β // ∑ j, β j = n}` on top of
`Limit.envSup`'s `(k, η)`. Everything else — the junk-tolerance, the `EnvBound` hypothesis on every
lemma — is `Limit.envSup`'s, for `Limit.envSup`'s recorded reason: without a bound the range is
unbounded above and `sSup` takes its junk value `0`.

⚠ **The degenerate dimension, and it is not a formality.** `{β : Fin 0 → ℕ // ∑ j, β j = n}` is
**empty for every `n ≥ 1`** — `Fin 0 → ℕ` is a singleton whose sum is `0` — so at `d = 0` the whole
index set is empty and `envSupOrder q₀ n b = sSup ∅ = 0` while the hypothesis
`∀ β, ∑ j, β j = n → EnvBound q₀ S (b β)` is *vacuous* and says nothing about `S` at all. Three
consequences, all visible in the signatures below:

* `Limit.envSupOrder_le` must carry `0 ≤ S`;
* `Limit.envSupOrder_le_add_of_sub` must carry `0 ≤ D` — this is a **correction to the blueprint's
  printed signature**, which flagged the trap for the first two `≤` lemmas and missed it here;
* `Limit.envSupOrder_nonneg` needs **no** extra hypothesis, because `sSup ∅ = 0` is already
  nonnegative — the blueprint's `0 ≤ S` is genuinely unused and is dropped, which strengthens the
  statement.

`Limit.envSupOrder_eq_zero_of_isEmpty` names the degenerate case rather than leaving it inside a
proof. At `d ≥ 1` the index set is never empty (`Pi.single 0 n` has total order `n`), so nothing in
the graded chain at a positive dimension ever meets it.

## 2. `Limit.monoHull` — a monotone, nonnegative, `≥ 1` hull of an `ℕ`-indexed sequence

    monoHull S n = 1 + ∑_{j ≤ n} |S j| .

The a-priori local envelope that GATE P20-C branch (C-i′) put on `hbarrierHi` is an arbitrary
`S : ℕ → ℝ` — **not** monotone, **not** nonnegative, and not bounded below by `1`. Every graded
closure estimate (`Limit.rhsMomentEnvConst_le_of_order` through
`Limit.envBound_regProfileRhs_of_graded`) needs all three of those. The hull supplies them at zero
cost and dominates the original sequence, which is all any consumer wants of it.

## Interval and regime

`Limit.envSupOrder`'s lemmas hold at every `q₀`, every `d` (the degenerate `d = 0` included, see
above) and every field family with an envelope bound at the order in question. `Limit.monoHull` is
unconditional: it is defined and monotone for every real sequence, with no hypothesis anywhere.

## Promotion

`Limit.monoHull` carries **no** Landau-damping content — it is the monotone hull of a real sequence
— and belongs in `AnalysisBase`; it is landed here, in the packet that needs it, with a promotion
entry (`PROM-P20-barrier-atoms`, extended in the same commit), exactly as
`Limit.gronwallBound_le_mul_exp` was. `Limit.envSupOrder` is **not** a promotion candidate, for
`Limit.envSup`'s own recorded reason: it is the least constant of this repository's
`Limit.EnvBound`.

## Source

No source label. Both are constructs of the graded estimate; `prop:P00-continuation`'s own Grönwall
is run in `Limit/Existence/Barrier/GradedGrowth.lean`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## A `sSup` bound that survives the empty range

`csSup_le` needs a nonempty set; at `d = 0` the range of `Limit.envSupOrder` is empty. This is the
one place the split is made, so that no lemma below repeats it. -/

/-- **`sSup s ≤ S` from an upper bound, with the empty set handled.** On `ℝ`, `sSup ∅ = 0`, so the
empty case needs — and only needs — `0 ≤ S`.

Interval and regime: every set of reals, every `0 ≤ S`. Faithfulness: exact (helper; no source
label). -/
theorem sSup_le_of_nonneg {s : Set ℝ} {S : ℝ} (hS : 0 ≤ S) (h : ∀ x ∈ s, x ≤ S) : sSup s ≤ S := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Real.sSup_empty]
    exact hS
  · exact csSup_le hne h

/-! ## Item 12 — the envelope of a whole order -/

/-- **The least constant of `Limit.EnvBound` across a whole velocity-moment order**, as a real
number:

    envSupOrder q₀ n b  =  sup_{∑β = n, k, η} ⟨k,η⟩^{q₀}·‖b β k η‖ .

The order-indexed twin of `Limit.envSup`, and the unknown of the graded Grönwall. **Junk-tolerant
in two distinct ways, and both matter:** without an `EnvBound` hypothesis the range is unbounded
above and `sSup` is `0`; and at `d = 0` with `n ≥ 1` the range is *empty* and `sSup` is `0` again.

Faithfulness: exact (a definition; no source label). -/
def envSupOrder (q0 : ℝ) (n : ℕ) (b : (Fin d → ℕ) → MixedCoeffField d d) : ℝ :=
  sSup (Set.range fun p : {β : Fin d → ℕ // ∑ j, β j = n} × LatticeVec d
      × EuclideanSpace ℝ (Fin d) =>
    mixedBracket p.2.1 p.2.2 ^ q0 * ‖b p.1.1 p.2.1 p.2.2‖)

/-- **The degenerate dimension, named.** When no multi-index has total order `n` — which happens
exactly at `d = 0`, `n ≥ 1` — the defining range is empty and the supremum is its junk value `0`.

Interval and regime: `d = 0` and `n ≥ 1`; at `d ≥ 1` the hypothesis is never satisfiable.

Faithfulness: exact (helper; no source label). -/
theorem envSupOrder_eq_zero_of_isEmpty {q0 : ℝ} {n : ℕ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hemp : IsEmpty {β : Fin d → ℕ // ∑ j, β j = n}) : envSupOrder q0 n b = 0 := by
  have hset : (Set.range fun p : {β : Fin d → ℕ // ∑ j, β j = n} × LatticeVec d
      × EuclideanSpace ℝ (Fin d) =>
      mixedBracket p.2.1 p.2.2 ^ q0 * ‖b p.1.1 p.2.1 p.2.2‖) = (∅ : Set ℝ) := by
    refine Set.eq_empty_of_subset_empty ?_
    rintro x ⟨p, rfl⟩
    exact (hemp.false p.1).elim
  rw [envSupOrder, hset, Real.sSup_empty]

/-- The defining range is bounded above by any envelope constant valid across the order, which is
what makes the `sSup` meaningful.

Interval and regime: every `q₀`, every `n`, every `d`. Faithfulness: exact (helper). -/
theorem bddAbove_envSupOrder_range {q0 S : ℝ} {n : ℕ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (h : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 S (b β)) :
    BddAbove (Set.range fun p : {β : Fin d → ℕ // ∑ j, β j = n} × LatticeVec d
      × EuclideanSpace ℝ (Fin d) => mixedBracket p.2.1 p.2.2 ^ q0 * ‖b p.1.1 p.2.1 p.2.2‖) := by
  refine ⟨S, ?_⟩
  rintro x ⟨p, rfl⟩
  exact h p.1.1 p.1.2 p.2.1 p.2.2

/-- **`envSupOrder` is itself an envelope constant, at every multi-index of the order.**

Interval and regime: every `q₀`, every `n`, every `d`; needs some envelope bound across the order.

Faithfulness: exact (helper). -/
theorem envBound_envSupOrder {q0 S : ℝ} {n : ℕ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (h : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 S (b β))
    (β : Fin d → ℕ) (hβ : ∑ j, β j = n) : EnvBound q0 (envSupOrder q0 n b) (b β) := by
  intro k η
  exact le_csSup (bddAbove_envSupOrder_range h) ⟨(⟨β, hβ⟩, k, η), rfl⟩

/-- **`envSupOrder` is the least envelope constant of the order**: any bound valid at every
multi-index of total order `n` dominates it.

⚠ **`0 ≤ S` is not decoration.** At `d = 0` with `n ≥ 1` the hypothesis `h` is vacuous and
`envSupOrder q₀ n b = 0`, so the conclusion is exactly `0 ≤ S` and nothing else supplies it.

Interval and regime: every `q₀`, every `n`, every `d`, every `0 ≤ S`.

Faithfulness: exact (helper). -/
theorem envSupOrder_le {q0 S : ℝ} {n : ℕ} {b : (Fin d → ℕ) → MixedCoeffField d d} (hS : 0 ≤ S)
    (h : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 S (b β)) : envSupOrder q0 n b ≤ S := by
  refine sSup_le_of_nonneg hS ?_
  rintro x ⟨p, rfl⟩
  exact h p.1.1 p.1.2 p.2.1 p.2.2

/-- **`envSupOrder` is nonnegative.**

**No hypothesis on `S` is needed**, and the blueprint's `0 ≤ S` is dropped: on the empty branch the
value is `sSup ∅ = 0`, and on the nonempty branch it dominates a product of nonnegatives. Dropping
an unused hypothesis strengthens the statement.

Interval and regime: every `q₀`, every `n`, every `d`.

Faithfulness: exact (helper), with one hypothesis fewer than the blueprint prints. -/
theorem envSupOrder_nonneg {q0 S : ℝ} {n : ℕ} {b : (Fin d → ℕ) → MixedCoeffField d d}
    (h : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 S (b β)) : 0 ≤ envSupOrder q0 n b := by
  rcases isEmpty_or_nonempty {β : Fin d → ℕ // ∑ j, β j = n} with hemp | hne
  · rw [envSupOrder_eq_zero_of_isEmpty hemp]
  · obtain ⟨β0⟩ := hne
    refine le_trans ?_ (envBound_envSupOrder h β0.1 β0.2 0 0)
    exact mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _)

/-- **`envSupOrder` moves by at most the envelope of the difference, uniformly over the order.**

This is the modulus of continuity that turns a time-Lipschitz graded family into a continuous
`envSupOrder`, and it is the only place the graded `hlip` of
`Limit/Existence/Barrier/GradedLip.lean` is spent.

⚠ **`0 ≤ D` is a correction to the blueprint's printed signature.** At `d = 0` with `n ≥ 1` all
three hypotheses are vacuous and both suprema are `0`, so the conclusion reads `0 ≤ D`; nothing
else supplies it. At `d ≥ 1` it is free from `hD` and any `β` of the order.

Interval and regime: every `q₀`, every `n`, every `d`, every `0 ≤ D`.

Faithfulness: exact (helper), with the one nonnegativity hypothesis the `d = 0` case forces. -/
theorem envSupOrder_le_add_of_sub {q0 S S' D : ℝ} {n : ℕ}
    {b b' : (Fin d → ℕ) → MixedCoeffField d d} (hD0 : 0 ≤ D)
    (_h : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 S (b β))
    (h' : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 S' (b' β))
    (hD : ∀ β : Fin d → ℕ, ∑ j, β j = n →
      EnvBound q0 D (fun k η => b β k η - b' β k η)) :
    envSupOrder q0 n b ≤ envSupOrder q0 n b' + D := by
  have hbase : (0 : ℝ) ≤ envSupOrder q0 n b' := envSupOrder_nonneg h'
  refine sSup_le_of_nonneg (by linarith) ?_
  rintro x ⟨p, rfl⟩
  have hw0 : (0 : ℝ) ≤ mixedBracket p.2.1 p.2.2 ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hDp := hD p.1.1 p.1.2 p.2.1 p.2.2
  have hbnd := envBound_envSupOrder h' p.1.1 p.1.2 p.2.1 p.2.2
  have hn : ‖b p.1.1 p.2.1 p.2.2‖
      ≤ ‖b' p.1.1 p.2.1 p.2.2‖ + ‖b p.1.1 p.2.1 p.2.2 - b' p.1.1 p.2.1 p.2.2‖ := by
    have hadd := norm_add_le (b' p.1.1 p.2.1 p.2.2)
      (b p.1.1 p.2.1 p.2.2 - b' p.1.1 p.2.1 p.2.2)
    simpa using hadd
  have hmul := mul_le_mul_of_nonneg_left hn hw0
  rw [mul_add] at hmul
  linarith

/-! ## Item 13 — the monotone hull of an `ℕ`-indexed real sequence -/

/-- **The monotone, nonnegative, `≥ 1` hull of a real sequence:**

    monoHull S n  =  1 + ∑_{j ≤ n} |S j| .

GATE P20-C branch (C-i′)'s a-priori local envelope hands the graded barrier an arbitrary
`S : ℕ → ℝ`, while every graded closure estimate needs `Monotone`, `0 ≤ ·` and `1 ≤ · 0`. The hull
supplies all three and dominates `S`, which is all any consumer of it asks.

Carries no Landau-damping content — `PROM-P20-barrier-atoms`.

Faithfulness: exact (a definition; no source label). -/
def monoHull (S : ℕ → ℝ) : ℕ → ℝ := fun n => 1 + ∑ j ∈ Finset.range (n + 1), |S j|

/-- **The hull is monotone**, by construction: the index set grows and every summand is
nonnegative. No hypothesis on `S`.

Faithfulness: exact (helper). -/
theorem monoHull_monotone (S : ℕ → ℝ) : Monotone (monoHull S) := by
  intro n m hnm
  have hsub : Finset.range (n + 1) ⊆ Finset.range (m + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => abs_nonneg (S j))
  simp only [monoHull]
  linarith

/-- **The hull is at least `1` at every index**, hence nonnegative. No hypothesis on `S`.

Faithfulness: exact (helper). -/
theorem one_le_monoHull (S : ℕ → ℝ) (n : ℕ) : 1 ≤ monoHull S n := by
  have h : (0 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), |S j| :=
    Finset.sum_nonneg fun j _ => abs_nonneg (S j)
  simp only [monoHull]
  linarith

/-- **The hull is nonnegative.** No hypothesis on `S`.

Faithfulness: exact (helper). -/
theorem monoHull_nonneg (S : ℕ → ℝ) (n : ℕ) : 0 ≤ monoHull S n :=
  le_trans zero_le_one (one_le_monoHull S n)

/-- **The hull dominates the sequence**, which is what makes it usable as a replacement for it.

Faithfulness: exact (helper). -/
theorem le_monoHull (S : ℕ → ℝ) (n : ℕ) : S n ≤ monoHull S n := by
  have hmem : n ∈ Finset.range (n + 1) := Finset.self_mem_range_succ n
  have hsingle : |S n| ≤ ∑ j ∈ Finset.range (n + 1), |S j| :=
    Finset.single_le_sum (f := fun j => |S j|) (fun j _ => abs_nonneg (S j)) hmem
  have habs : S n ≤ |S n| := le_abs_self (S n)
  simp only [monoHull]
  linarith

end

end Limit

end LandauDamping
