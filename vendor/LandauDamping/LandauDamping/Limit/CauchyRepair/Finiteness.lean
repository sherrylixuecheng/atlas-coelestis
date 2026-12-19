import LandauDamping.Limit.CauchyRepair.VectorProduct
import LandauDamping.Limit.CauchyRepair.Commutator

/-!
# The four landed P15a estimates, with the finiteness their consumers need

`Limit.sobolevNormQ` is `Real.sqrt (weightedCoeffSq … ).toReal`, so it reads the junk value `0`
whenever its functional is `⊤`. A bound on it is therefore **vacuous on the infinite branch**, and
every statement that consumes such a bound — `sobolevNormQ_add_le`, `sobolevNormQ_finsetSum_le`,
`l1L2Norm_le_sobolevNormQ`, and above all `abs_re_coeffPairing_le`, whose two slots must both be
`L²` — requires `weightedCoeffSq … ≠ ⊤` on the dominating side.

The four labelled P15a estimates do not assert it:

* `shearDot_sobolevNormQ_le` (`CauchyRepair/Product.lean`, `lem:P15a-product`, item 23),
* `shearDot_vector_sobolevNormQ_le` (`CauchyRepair/VectorProduct.lean`, item 31),
* `commCoeff_sobolevNormQ_le` (`CauchyRepair/Commutator.lean`, `lem:P15a-commutator`, item 25),
* `commCoeff_bound_at_background` (`CauchyRepair/Commutator.lean`, item 27).

## Why this is bookkeeping and not new mathematics

Each of those proofs establishes an `ℝ≥0∞`-valued majorant bound *first* — that is how the estimate
is proved at all — and only then descends through `sobolevNormQ_le_of_ennMixedL2_le`, which throws
the finiteness away. `NormBridge.lean`'s `ennMixedL2_weighted_sq` says the functional **is** the
squared `ennMixedL2`, so the very same majorant returns the missing fact:
`weightedCoeffSq_ne_top_of_ennMixedL2_ne_top`. This file collects the four consequences.

**No landed statement changes**, so no `alignment:` row changes: the estimates keep their exact
signatures and gain companions. The two `ℝ≥0∞`-level majorant statements this needs
(`ennMixedL2_le_of_peetre_majorant` and `ennMixedL2_shearDot_vector_le`) were made part of
`VectorProduct.lean`'s interface for the same reason. Register entry
`MATH-P15a-uniqueness-assembly`, blocker 1. `Limit.sobolevNormQ_symbol_mul_le`
(`CauchyRepair/Streaming.lean`) is the shape being matched: it returns the bound and the `≠ ⊤`
together, deliberately.

## The commutator half is proved here rather than hoisted, and is *shorter* than the bound

`Commutator.lean` is at its size budget, so the commutator's finiteness is derived here from that
module's public pieces (`norm_commCoeff_lattice_term_le`, `commConst`) rather than by restructuring
it. That costs nothing: finiteness needs only that the majorant is a product of two finite
quantities (`ENNReal.mul_ne_top`), where the *bound* additionally needs the `ENNReal.ofReal`
bookkeeping that identifies that product with a named real constant. In particular no sign
condition on `t` is needed here, where `commCoeff_sobolevNormQ_le` carries `ht : 0 ≤ t` to read
`1 + |t|` as `1 + t`.

## Interval and regime

Every real `t` (no sign condition anywhere in this file), every `d ≥ 1`, every `q_0` with
`q0Admissible P q0`; the commutator statements are at the *unweighted* order `0` on the left, for
the reason `Commutator.lean` records (the weight difference sits inside `commCoeff`).

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex` (`_formalization/p15a_cauchy_repair.blueprint.md`,
Layer H): no item of its own — these are the finiteness clauses of items 23, 25, 27 and 31, which
Layer H-D consumes and which the blueprint's item list does not supply. Register entry
`MATH-P15a-uniqueness-assembly`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The product estimates -/

/-- **Finiteness for `lem:P15a-product` (item 23).** The scalar sheared product of a coefficient
field with finite `H^{q_0}` functional again has finite `H^{q_0}` functional.

Hypotheses: exactly `shearDot_sobolevNormQ_le`'s, minus its unused `ht`. The proof is the same
majorant — `sobolevWeight_mul_enorm_shearDot_le` fed to `ennMixedL2_le_of_peetre_majorant` at the
lattice weight `c ℓ = ∑_j ‖Ê(ℓ)_j‖` — read for finiteness instead of for its value.

Faithfulness: exact (the finiteness clause of item 23). -/
theorem weightedCoeffSq_shearDot_ne_top (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hE1 : Summable fun l : LatticeVec d => ∑ j : Fin d, ‖E l j‖)
    (hE2 : Summable fun l : LatticeVec d =>
      (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
    (hg : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hgfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry g) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (shearDot t E (fun _ => g))) ≠ ⊤ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  have hq1 : (1 : ℝ) ≤ q0 := le_of_lt (lt_of_le_of_lt hd1 hq0.lt_of_dim)
  have hdq0 : (d : ℝ) < q0 := hq0.lt_of_dim
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdhalf : (d : ℝ) / 2 < q0 := by linarith
  have hgl1 : l1L2Norm g ≠ ⊤ := l1L2Norm_ne_top_of_weightedCoeffSq_ne_top hdhalf g hgfin hg
  have hmaj := ennMixedL2_le_of_peetre_majorant t
    (fun l : LatticeVec d => ∑ j : Fin d, ‖E l j‖)
    (fun l => Finset.sum_nonneg fun j _ => norm_nonneg _) hE1 hE2 g hg hgfin hgl1
    (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
      ENNReal.ofReal (sobolevWeight q0 k η) * ‖shearDot t E (fun _ => g) k η‖ₑ)
    (fun k η => sobolevWeight_mul_enorm_shearDot_le hq1 t E g k η)
  exact weightedCoeffSq_ne_top_of_ennMixedL2_le (shearDot t E (fun _ => g)) hmaj

/-- **Finiteness for the vector product estimate (item 31)**, i.e. for every term of the profile
difference equation. One line off `ennMixedL2_shearDot_vector_le`, which is the whole content of
item 31 before its descent to `ℝ`.

Hypotheses: exactly `shearDot_vector_sobolevNormQ_le`'s.

Faithfulness: exact (the finiteness clause of item 31). -/
theorem weightedCoeffSq_shearDot_vector_ne_top (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d, Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hu : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hufin : ∀ j : Fin d, weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u j)) ≠ ⊤)
    (hsum : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      Summable fun l : LatticeVec d =>
        E l j * u j (k - l) (η - t • latticeToEuclidean l)) :
    weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (shearDot t E u)) ≠ ⊤ :=
  weightedCoeffSq_ne_top_of_ennMixedL2_le (shearDot t E u)
    (ennMixedL2_shearDot_vector_le P hq0 ht E u hE1 hE2 hu hufin hsum)

/-! ## The commutator estimates -/

/-- **Finiteness for `lem:P15a-commutator` (item 25).**

    𝓜_{⟨·⟩^{0}}(Ĉ[w]) ≠ ⊤ ,

i.e. the commutator coefficient field of a datum with finite `H^{q_0}` functional is in `L²`. The
left-hand order is `0` for the reason `commCoeff_sobolevNormQ_le` records: the weight difference
`⟨k,η⟩^{q_0} − ⟨k−ℓ,η−tℓ⟩^{q_0}` already sits inside `commCoeff`.

Route: `norm_commCoeff_lattice_term_le` termwise and `enorm_tsum_le_tsum_enorm` (both
unconditional) give the `ℓ¹`-convolution majorant against the *weighted* datum; the landed sheared
Minkowski bound `Nonlinear.ennMixedL2_enorm_shearConv_le` turns it into a product of the `ℓ¹` mass
of the lattice weight and `ennMixedL2` of the weighted datum, and both factors are finite —
`hE`/`ENNReal.ofReal_tsum_of_nonneg` for the first, `ennMixedL2_weighted_eq_ofReal_sobolevNormQ`
for the second.

Regime: **every real `t`**; unlike `commCoeff_sobolevNormQ_le` this needs no sign condition, the
constant `1 + |t|` of `norm_commCoeff_lattice_term_le` never being converted to `1 + t`.

Faithfulness: exact (the finiteness clause of item 25). -/
theorem weightedCoeffSq_zero_commCoeff_ne_top (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {t : ℝ}
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (hE : Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)
    (hw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry w) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight (0 : ℝ))
        (mixedCoeffUncurry (commCoeff q0 t E w)) ≠ ⊤ := by
  classical
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  have hq1 : (1 : ℝ) ≤ q0 := le_of_lt (lt_of_le_of_lt hd1 hq0.lt_of_dim)
  have hq0nn : (0 : ℝ) ≤ q0 := by linarith
  have hkap0 : (0 : ℝ) ≤ commConst q0 * (1 + |t|) * (Real.sqrt 2 * jbr t) ^ (q0 + 1) := by
    have h1 : (0 : ℝ) ≤ commConst q0 := commConst_nonneg hq0nn
    have h2 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ (q0 + 1) :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) _
    have h3 : (0 : ℝ) ≤ 1 + |t| := by positivity
    positivity
  have hG0 : ∀ l : LatticeVec d,
      0 ≤ commConst q0 * (1 + |t|) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖) := by
    intro l
    have h4 : (0 : ℝ) ≤ latticeBracket (d := d) l ^ (q0 + 1) :=
      Real.rpow_nonneg (latticeBracket_nonneg l) _
    have h5 : (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    exact mul_nonneg hkap0 (mul_nonneg h4 h5)
  have hGs : Summable fun l : LatticeVec d =>
      commConst q0 * (1 + |t|) * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
        * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖) :=
    hE.mul_left _
  -- the weighted datum: measurability, and the `ℝ≥0∞` form of its enorm
  have hΨm : ∀ k : LatticeVec d, AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ((sobolevWeight q0 k η : ℝ) : ℂ) * w k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    have hm : Measurable fun η : EuclideanSpace ℝ (Fin d) => ((sobolevWeight q0 k η : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_sobolevWeight q0 k)
    exact hm.aestronglyMeasurable.mul (hw k)
  have hΨeq : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ‖((sobolevWeight q0 k η : ℝ) : ℂ) * w k η‖ₑ)
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ENNReal.ofReal (sobolevWeight q0 k η) * ‖w k η‖ₑ := by
    funext k η
    rw [enorm_mul, Nonlinear.enorm_ofReal_of_nonneg (sobolevWeight_pos q0 k η).le]
  -- the pointwise majorant
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖commCoeff q0 t E w k η‖ₑ
        ≤ ∑' l : LatticeVec d, ENNReal.ofReal (commConst q0 * (1 + |t|)
              * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
              * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖))
            * ‖((sobolevWeight q0 (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
                * w (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
    intro k η
    rw [commCoeff_apply]
    refine le_trans enorm_tsum_le_tsum_enorm (ENNReal.tsum_le_tsum ?_)
    intro l
    have hreal := norm_commCoeff_lattice_term_le hq1 t E w k l η
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (hG0 l)]
    refine ENNReal.ofReal_le_ofReal (le_trans hreal (le_of_eq ?_))
    ring
  -- the descent is only a finiteness claim, so the two factors need only be finite
  refine weightedCoeffSq_ne_top_of_ennMixedL2_ne_top (commCoeff q0 t E w) ?_
  have hleft : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ENNReal.ofReal (sobolevWeight (0 : ℝ) k η) * ‖commCoeff q0 t E w k η‖ₑ)
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ‖commCoeff q0 t E w k η‖ₑ := by
    funext k η
    rw [sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  rw [hleft]
  have hchain : ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ‖commCoeff q0 t E w k η‖ₑ)
      ≤ (∑' l : LatticeVec d, ENNReal.ofReal (commConst q0 * (1 + |t|)
              * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
              * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)))
          * ennMixedL2 (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
              ‖((sobolevWeight q0 k η : ℝ) : ℂ) * w k η‖ₑ) :=
    le_trans (ennMixedL2_mono hpt)
      (Nonlinear.ennMixedL2_enorm_shearConv_le t
        (fun l : LatticeVec d => ENNReal.ofReal (commConst q0 * (1 + |t|)
          * (Real.sqrt 2 * jbr t) ^ (q0 + 1)
          * (latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖E l j‖)))
        (fun k η => ((sobolevWeight q0 k η : ℝ) : ℂ) * w k η) hΨm)
  refine ne_top_of_le_ne_top ?_ hchain
  refine ENNReal.mul_ne_top ?_ ?_
  · rw [← ENNReal.ofReal_tsum_of_nonneg hG0 hGs]
    exact ENNReal.ofReal_ne_top
  · rw [hΨeq, ennMixedL2_weighted_eq_ofReal_sobolevNormQ w hwfin]
    exact ENNReal.ofReal_ne_top

/-! ## The weighted field mode sum, named

`commCoeff_bound_at_background` derives this summability internally and does not expose it, yet it
is precisely the hypothesis `weightedCoeffSq_zero_commCoeff_ne_top` and every Layer H-D consumer
needs about the *background* field. Naming it here is what stops the derivation from being written
a third time. -/

/-- **`lem:P15-field` Steps 1–3, as the summability item 25 asks for.** The `⟨ℓ⟩^{q_0+1}`-weighted
`ℓ¹` mode sum of the bare field coefficients of a velocity-moment family is summable.

The exponent bookkeeping is `commCoeff_bound_at_background`'s: `bareFieldCoeff_mode_sum_le` weights
by `⟨ℓ⟩^{(N : ℝ)}` with `N : ℕ`, and `hN : (N : ℝ) = q_0 + 1` makes the two exponents the same real
number rather than casting one into the other — so this lands at **integer** `q_0 + 1`, exactly as
item 27 does and for the same reason. `hside` is the finiteness side condition
`d/2 < P_w + γ_W − N`, carried explicitly with `P_w` free (item 27's docstring records why the
blueprint's claim that it is free at `P_w := σ+1` is false).

Faithfulness: exact (helper; the `Summable` half of `cor:P15-field-appl`(a) at general `N`). -/
theorem summable_bracket_rpow_mul_sum_norm_bareFieldCoeff (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {q0 : ℝ} {N : ℕ} (hN : (N : ℝ) = q0 + 1)
    {Pw C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hPw : 0 ≤ Pw)
    (hside : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hafin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (t : ℝ) :
    Summable fun l : LatticeVec d =>
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖bareFieldCoeff W (a 0) t l j‖ := by
  classical
  have hmode : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖ := by
    intro j
    exact (bareFieldCoeff_mode_sum_le (q := Nat.floor P.m) (N := N) hq hCW hgam hPw hside
      W hW a hvel hreg hL2 hafin t j).1
  have hexp : ∀ l : LatticeVec d,
      latticeBracket l ^ (q0 + 1) * ∑ j : Fin d, ‖bareFieldCoeff W (a 0) t l j‖
        = ∑ j : Fin d, latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖ := by
    intro l
    rw [hN, Finset.mul_sum]
  refine (summable_finsetSum
    (F := fun (j : Fin d) (l : LatticeVec d) =>
      latticeBracket l ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t l j‖)
    (Finset.univ : Finset (Fin d)) fun j _ => hmode j).congr ?_
  intro l
  exact (hexp l).symm

/-- **Finiteness for `lem:P15a-commutator` at the background field (item 27).** The companion of
`commCoeff_bound_at_background`, at exactly its hypotheses, obtained by feeding
`summable_bracket_rpow_mul_sum_norm_bareFieldCoeff` to
`weightedCoeffSq_zero_commCoeff_ne_top`.

Regime: every real `t` (item 27 itself carries `ht : 0 ≤ t`; finiteness does not need it), and the
same integer-`q_0 + 1` restriction and explicit `hside` that item 27 records.

Faithfulness: exact (the finiteness clause of item 27). -/
theorem weightedCoeffSq_zero_commCoeff_at_background_ne_top (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {q0 : ℝ} (hq0 : q0Admissible P q0) {N : ℕ}
    (hN : (N : ℝ) = q0 + 1) {Pw C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hPw : 0 ≤ Pw) (hside : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hafin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    {t : ℝ} (w : MixedCoeffField d d)
    (hw : ∀ k : LatticeVec d,
      AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hwfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry w) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight (0 : ℝ))
        (mixedCoeffUncurry (commCoeff q0 t (bareFieldCoeff W (a 0) t) w)) ≠ ⊤ :=
  weightedCoeffSq_zero_commCoeff_ne_top P hq0 (bareFieldCoeff W (a 0) t) w
    (summable_bracket_rpow_mul_sum_norm_bareFieldCoeff P hq hN hCW hgam hPw hside W hW a hvel
      hreg hL2 hafin t) hw hwfin

end

end Limit

end LandauDamping
