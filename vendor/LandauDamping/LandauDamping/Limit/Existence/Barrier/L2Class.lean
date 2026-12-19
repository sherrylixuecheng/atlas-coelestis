import LandauDamping.Limit.Existence.Envelope

/-!
# P20 barrier, item 1 — the envelope ⇒ `L²` bridge at `q0 > d`

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 1, the first genuinely new mathematical
content of the P20 barrier packet.

## What this module is for

The source's continuation argument (`prop:P00-continuation`,
`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex:382–442`) is a **two-norm** argument: the
high norm `X_*` is propagated by a Grönwall whose forcing rate is controlled by the **low** norm
`‖f_ε‖_{L²}`. On this repository's carrier the two norms are `Limit.EnvBound q0 S` (a pointwise
weighted **sup**) and `FieldTrace.mixedL2Norm` (the genuine `L²_{z,v}` norm through Plancherel), and
the source's domination `‖h‖_{L²} ≤ ‖h‖_{X_*}` — which it gets for free from the definition of
`X_*` (`:142`) — is **not** free here: a weighted sup dominates a weighted `L²` only after a
convergent lattice-times-fibre integral is spent.

That integral is the content of this module, and it converges **exactly** above the threshold
`q0 > d`:

    ∑ₖ ∫_η ⟨k,η⟩^{-2q₀} dη  <  ∞      ⟺      d < q₀ .

Both halves lose `d` — `d` from the `d`-dimensional velocity-frequency integral and `d` from the
`d`-dimensional lattice — and the split `⟨k,η⟩^{-2q₀} ≤ ⟨k⟩^{-q₀}·⟨η⟩^{-q₀}` distributes the order
symmetrically, so a single hypothesis `(d : ℝ) < q0` licenses both. **This is a genuine
translation-induced hypothesis with no counterpart in the source** (blueprint §7.3, point 1) and it
is the only place in the packet where the pointwise-envelope carrier changes *which estimate is
needed* rather than only how it is phrased. It is false at `q0 ≤ d`: at `q0 = d` already the fibre
integral of `⟨η⟩^{-d}` diverges.

## Direction

The bridge runs **envelope ⇒ `L²`**, never the reverse. It therefore does **not** re-enter
`MATH-P20-envelope-not-xlow`, whose obstruction is the `X_low ⇒` envelope (sup-embedding)
direction and whose blocker is `S3RegX`; nothing of that kind appears below.

## What supplies the two halves

The blueprint named two candidate landed lemmas and instructed that they be verified by
elaboration before the item is trusted. **Neither supplies its half**, and the finding is recorded
here rather than in a commit message:

* `Volterra.memLp_mixedBracket_neg_rpow` is the **one-dimensional** profile `t ↦ ⟨k, t·k⟩^{-σ}` on
  the half-line `Ioi 0` along the ray `η = t·k` — a statement about the density-decay transfer, not
  about the `d`-dimensional fibre integral `∫_{η ∈ ℝ^d}` needed here;
* `Limit.summable_latticeBracket_rpow_mul` *assumes* polynomial summability of `‖c k‖·|k|^m` and
  converts it to `⟨k⟩^N`-weighted summability; it does not supply a lattice `p`-series.

The two facts that do supply the halves are
`CylinderFourier.summable_latticeBracket_rpow_neg` (`AnalysisBase`, the lattice `p`-series
`∑ₖ⟨k⟩^{-2q} < ∞` for `d/2 < q`) and Mathlib's `integrable_rpow_neg_one_add_norm_sq`
(`(1+‖x‖²)^{-r/2}` is integrable for `finrank < r`). Both were confirmed by elaboration before this
module was written.

## Interval and regime

Every `d`, every `q0` with `(d : ℝ) < q0`, every coefficient field. **No measurability, no
continuity and no `L²` hypothesis is consumed**: `FieldTrace.mixedCoeffSquare` is total in `ℝ≥0∞`
and `lintegral_mono`/`ENNReal.tsum_le_tsum` are unconditional, which is what makes this bridge
cheap.

## Source

A bridge; no source label. The threshold `q0 > d` is recorded as `MATH-P20-barrier-q0-threshold`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The two convergence facts, and the pointwise split that separates them -/

/-- **The pointwise split of the mixed bracket weight.** `⟨k,η⟩² = 1 + |k|² + ‖η‖²` dominates both
`⟨k⟩² = 1 + |k|²` and `⟨η⟩² = 1 + ‖η‖²`, so at a nonpositive exponent

    ⟨k,η⟩^{-2q₀} = ⟨k,η⟩^{-q₀}·⟨k,η⟩^{-q₀} ≤ ⟨k⟩^{-q₀}·⟨η⟩^{-q₀} .

The order is spent **symmetrically**, `q₀` on the lattice and `q₀` on the fibre, which is why one
hypothesis `d < q₀` licenses both convergences. -/
theorem mixedBracket_rpow_neg_le {q0 : ℝ} (hq0 : 0 ≤ q0) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ (-(2 * q0)) ≤ latticeBracket k ^ (-q0) * jbr η ^ (-q0) := by
  have hb : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hlk : (0 : ℝ) < latticeBracket k := mixedBracket_pos k 0
  have hjb : (0 : ℝ) < jbr η := jbr_pos η
  have hle1 : latticeBracket k ≤ mixedBracket k η := by
    rw [latticeBracket_eq_sqrt, mixedBracket]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖η‖])
  have hle2 : jbr η ≤ mixedBracket k η := by
    rw [jbr, mixedBracket]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (latticeNorm k)])
  have hsplit : mixedBracket k η ^ (-(2 * q0))
      = mixedBracket k η ^ (-q0) * mixedBracket k η ^ (-q0) := by
    rw [← Real.rpow_add hb]; ring_nf
  rw [hsplit]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hlk hle1 (by linarith))
    (Real.rpow_le_rpow_of_nonpos hjb hle2 (by linarith))
    (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hlk.le _)

/-- **The fibre half:** `⟨η⟩^{-q₀}` is integrable on `ℝ^d` exactly above `q₀ = d`.

Mathlib's `integrable_rpow_neg_one_add_norm_sq` at `r := q0`, read through
`jbr η ^ (-q0) = (1 + ‖η‖²)^{-q0/2}` (`Real.rpow_div_two_eq_sqrt`) and
`finrank ℝ (EuclideanSpace ℝ (Fin d)) = d`. -/
theorem integrable_jbr_rpow_neg {q0 : ℝ} (hd : (d : ℝ) < q0) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => jbr η ^ (-q0))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < q0 := by
    rw [finrank_euclideanSpace_fin]; exact hd
  have h := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin d)) (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (r := q0) hfr
  refine h.congr (Filter.Eventually.of_forall fun η => ?_)
  change (1 + ‖η‖ ^ 2) ^ (-q0 / 2) = Real.sqrt (1 + ‖η‖ ^ 2) ^ (-q0)
  exact Real.rpow_div_two_eq_sqrt (-q0) (by positivity)

/-- **The lattice half:** `∑ₖ⟨k⟩^{-q₀}` converges exactly above `q₀ = d`.

`CylinderFourier.summable_latticeBracket_rpow_neg` at `q := q0/2`, whose own threshold
`d/2 < q0/2` is `d < q0`. -/
theorem summable_latticeBracket_rpow_neg_of_lt {q0 : ℝ} (hd : (d : ℝ) < q0) :
    Summable (fun k : LatticeVec d => latticeBracket k ^ (-q0)) := by
  have h := CylinderFourier.summable_latticeBracket_rpow_neg (d := d) (q := q0 / 2) (by linarith)
  simpa only [show -(2 * (q0 / 2)) = -q0 by ring] using h

/-! ## The fibre mass, the total mass, and their positivity -/

/-- **The velocity-fibre mass** `V(d,q₀) = ∫_{ℝ^d}⟨η⟩^{-q₀}dη`, finite exactly for `d < q₀`
(`integrable_jbr_rpow_neg`). A named constant, never evaluated. -/
def velBracketMass (d : ℕ) (q0 : ℝ) : ℝ :=
  ∫ η : EuclideanSpace ℝ (Fin d), jbr η ^ (-q0)

theorem velBracketMass_nonneg (d : ℕ) (q0 : ℝ) : 0 ≤ velBracketMass d q0 :=
  integral_nonneg fun η => Real.rpow_nonneg (jbr_pos η).le _

/-- The fibre integrand `η ↦ ⟨k,η⟩^{-2q₀}` is integrable at every mode, above the threshold:
continuous, and dominated by `⟨k⟩^{-q₀}·⟨η⟩^{-q₀}`. -/
theorem integrable_mixedBracket_rpow_neg {q0 : ℝ} (hd : (d : ℝ) < q0) (k : LatticeVec d) :
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => mixedBracket k η ^ (-(2 * q0)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      mixedBracket k η ^ (-(2 * q0)) :=
    (continuous_mixedBracket k).rpow_const fun η => Or.inl (mixedBracket_pos k η).ne'
  refine Integrable.mono' ((integrable_jbr_rpow_neg (d := d) hd).const_mul
      (latticeBracket k ^ (-q0))) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (mixedBracket_pos k η).le _)]
  exact mixedBracket_rpow_neg_le hq0 k η

/-- Each fibre integral is dominated by `⟨k⟩^{-q₀}·V(d,q₀)`, which is the summable majorant. -/
theorem integral_mixedBracket_rpow_neg_le {q0 : ℝ} (hd : (d : ℝ) < q0) (k : LatticeVec d) :
    (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0)))
      ≤ latticeBracket k ^ (-q0) * velBracketMass d q0 := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hmaj : ∫ η : EuclideanSpace ℝ (Fin d),
      latticeBracket k ^ (-q0) * jbr η ^ (-q0)
        = latticeBracket k ^ (-q0) * velBracketMass d q0 := by
    rw [velBracketMass, integral_const_mul]
  rw [← hmaj]
  exact integral_mono (integrable_mixedBracket_rpow_neg hd k)
    ((integrable_jbr_rpow_neg (d := d) hd).const_mul _)
    (fun η => mixedBracket_rpow_neg_le hq0 k η)

theorem integral_mixedBracket_rpow_neg_nonneg (q0 : ℝ) (k : LatticeVec d) :
    0 ≤ ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0)) :=
  integral_nonneg fun η => Real.rpow_nonneg (mixedBracket_pos k η).le _

/-- The mode-wise fibre masses are summable above the threshold: `⟨k⟩^{-q₀}·V(d,q₀)` majorizes
them and is summable by `summable_latticeBracket_rpow_neg_of_lt`. -/
theorem summable_integral_mixedBracket_rpow_neg {q0 : ℝ} (hd : (d : ℝ) < q0) :
    Summable (fun k : LatticeVec d =>
      ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0))) :=
  Summable.of_nonneg_of_le (fun k => integral_mixedBracket_rpow_neg_nonneg q0 k)
    (fun k => integral_mixedBracket_rpow_neg_le hd k)
    ((summable_latticeBracket_rpow_neg_of_lt hd).mul_right (velBracketMass d q0))

/-- **The bracket mass**

    K(d,q₀) = ∑ₖ ∫_η ⟨k,η⟩^{-2q₀} dη ,

the exact constant of the envelope ⇒ `L²` bridge. Finite exactly for `d < q₀`
(`summable_integral_mixedBracket_rpow_neg`); outside that range the `tsum` takes Mathlib's junk
value `0`, so no hypothesis is attached to the definition itself and the threshold travels on the
theorems.

The blueprint's embedded decision gate is resolved in favour of a `def` with its own positivity
lemma (house rule), not an abstract `∃ K`. -/
def bracketMass (d : ℕ) (q0 : ℝ) : ℝ :=
  ∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0))

theorem bracketMass_nonneg (d : ℕ) (q0 : ℝ) : 0 ≤ bracketMass d q0 :=
  tsum_nonneg fun k => integral_mixedBracket_rpow_neg_nonneg q0 k

/-! ## The bridge -/

/-- The envelope in its "divided" form: `‖c(k,η)‖ ≤ S·⟨k,η⟩^{-q₀}`. -/
theorem EnvBound.norm_le_rpow_neg {q0 S : ℝ} {c : MixedCoeffField d d} (h : EnvBound q0 S c)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖c k η‖ ≤ S * mixedBracket k η ^ (-q0) := by
  have hpos : (0 : ℝ) < mixedBracket k η ^ q0 :=
    Real.rpow_pos_of_pos (mixedBracket_pos k η) q0
  have hinv : mixedBracket k η ^ (-q0) = (mixedBracket k η ^ q0)⁻¹ := by
    rw [Real.rpow_neg (mixedBracket_pos k η).le]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact h k η

/-- **The coefficient square is dominated by `S²·K(d,q₀)`**, in `ℝ≥0∞` and with no side
condition beyond the threshold. Both halves of the bridge below are read off this one bound.

The chain is: the envelope pointwise, `lintegral_mono` (which needs no measurability),
`ofReal_integral_eq_lintegral_ofReal` fibre by fibre, and `ENNReal.ofReal_tsum_of_nonneg` on the
mode sum. -/
theorem mixedCoeffSquare_le_of_envBound {q0 S : ℝ} (hd : (d : ℝ) < q0)
    {c : MixedCoeffField d d} (h : EnvBound q0 S c) :
    mixedCoeffSquare c ≤ ENNReal.ofReal (S ^ 2 * bracketMass d q0) := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  -- the pointwise bound on the integrand, in `ℝ≥0∞`
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedCoeffSquareIntegrand c k η
        ≤ ENNReal.ofReal (S ^ 2 * mixedBracket k η ^ (-(2 * q0))) := by
    intro k η
    have hb := h.norm_le_rpow_neg k η
    have hbr0 : (0 : ℝ) ≤ mixedBracket k η ^ (-q0) :=
      Real.rpow_nonneg (mixedBracket_pos k η).le _
    have hsq : ‖c k η‖ ^ 2 ≤ S ^ 2 * mixedBracket k η ^ (-(2 * q0)) := by
      have hsplit : mixedBracket k η ^ (-(2 * q0))
          = mixedBracket k η ^ (-q0) * mixedBracket k η ^ (-q0) := by
        rw [← Real.rpow_add (mixedBracket_pos k η)]; ring_nf
      rw [hsplit]
      nlinarith [norm_nonneg (c k η), mul_nonneg hS0 hbr0]
    rw [mixedCoeffSquareIntegrand, ← ofReal_norm_eq_enorm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq
  -- fibre by fibre
  have hfib : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), mixedCoeffSquareIntegrand c k η)
        ≤ ENNReal.ofReal
            (S ^ 2 * ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0))) := by
    intro k
    refine le_trans (lintegral_mono (hpt k)) (le_of_eq ?_)
    have hint : Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
        S ^ 2 * mixedBracket k η ^ (-(2 * q0)))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (integrable_mixedBracket_rpow_neg hd k).const_mul _
    have hnn : (0 : EuclideanSpace ℝ (Fin d) → ℝ)
        ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))]
        fun η => S ^ 2 * mixedBracket k η ^ (-(2 * q0)) := by
      refine Filter.Eventually.of_forall fun η => ?_
      have hgoal : (0 : ℝ) ≤ S ^ 2 * mixedBracket k η ^ (-(2 * q0)) :=
        mul_nonneg (sq_nonneg S) (Real.rpow_nonneg (mixedBracket_pos k η).le _)
      exact hgoal
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul]
  -- the mode sum
  have hsum : mixedCoeffSquare c
      ≤ ∑' k : LatticeVec d, ENNReal.ofReal
          (S ^ 2 * ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0))) := by
    rw [mixedCoeffSquare_eq_tsum_lintegral]
    exact ENNReal.tsum_le_tsum hfib
  refine le_trans hsum (le_of_eq ?_)
  have hnn : ∀ k : LatticeVec d,
      (0 : ℝ) ≤ S ^ 2 * ∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0)) :=
    fun k => mul_nonneg (sq_nonneg S) (integral_mixedBracket_rpow_neg_nonneg q0 k)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn
    ((summable_integral_mixedBracket_rpow_neg hd).mul_left (S ^ 2)), tsum_mul_left, bracketMass]

/-- **Blueprint item 1: the envelope ⇒ `L²` bridge.** An envelope bound at an order strictly above
the dimension puts the coefficient field in `L²` and controls its `L²` norm:

    EnvBound q₀ S c  →  MixedCoeffL2 c  ∧  ‖c‖_{L²} ≤ √K(d,q₀)·S ,    for  d < q₀ .

This is the repository's replacement for the source's free domination `‖h‖_{L²} ≤ ‖h‖_{X_*}`
(`:142`), and the threshold `d < q₀` is the price of the high norm being a weighted **sup** rather
than a weighted `L²`. See the module docstring; the threshold is `MATH-P20-barrier-q0-threshold`.

**Two hypotheses of the blueprint's printed signature are carried but unused**, and the statement is
quoted verbatim rather than sharpened (the precedent is `FieldTrace.densityTrace_bound`'s
`_hq`/`_ht`, kept for the same reason — every consumer supplies them free). `_hq0 : 0 ≤ q0` is
implied by `(d : ℝ) < q0`, and `_hcont` is not needed at all: `FieldTrace.mixedCoeffSquare` is a
total `ℝ≥0∞`-valued functional and both `lintegral_mono` and `ENNReal.tsum_le_tsum` are
unconditional, so the bridge consumes **no** measurability or continuity of `c`.

Faithfulness: exact (a bridge; no source label). -/
theorem envBound_mixedCoeffL2 {q0 S : ℝ} (_hq0 : 0 ≤ q0) (hd : (d : ℝ) < q0)
    {c : MixedCoeffField d d} (_hcont : ∀ k : LatticeVec d, Continuous (c k))
    (h : EnvBound q0 S c) :
    MixedCoeffL2 c ∧ mixedL2Norm c ≤ Real.sqrt (bracketMass d q0) * S := by
  have hS0 : (0 : ℝ) ≤ S := h.nonneg
  have hK0 : (0 : ℝ) ≤ bracketMass d q0 := bracketMass_nonneg d q0
  have hkey := mixedCoeffSquare_le_of_envBound hd h
  refine ⟨lt_of_le_of_lt hkey ENNReal.ofReal_lt_top, ?_⟩
  have hreal : mixedL2NormSq c ≤ S ^ 2 * bracketMass d q0 := by
    rw [mixedL2NormSq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hkey
  have hsqrt : Real.sqrt (S ^ 2 * bracketMass d q0) = Real.sqrt (bracketMass d q0) * S := by
    rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS0, mul_comm]
  rw [mixedL2Norm, ← hsqrt]
  exact Real.sqrt_le_sqrt hreal

end

end Limit

end LandauDamping
