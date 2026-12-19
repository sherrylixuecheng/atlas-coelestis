import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.Estimate

/-!
# The trilinear shift-convolution estimate on the cylinder, in `ℝ≥0∞`

The `[0,∞]`-valued twin of `Cylinder/Trilinear/Estimate.lean`'s
`trilinear_estimate_l1H` / `trilinear_estimate_l1G`, with the bare double sum on the left and
**no** `MemLp`, `Summable` or `Integrable` hypothesis anywhere.

## Why the extended-real form is a separate layer, not a corollary

`Estimate.lean` bounds a *signed complex* object, `‖∑'_{(k,ℓ)} ∫ F·H·G‖`. Keeping that object
meaningful costs three `Summable` hypotheses and a fibrewise `MemLp` hypothesis, and a consumer that
only ever applies the estimate to a **nonnegative majorant** of its true integrand pays all four for
nothing. Here the object is

`∑' k, ∑' ℓ, ∫⁻ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)`   in `ℝ≥0∞`,

`⊤` is a legitimate value on either side, and the inequality is simply vacuous when the right
side is infinite. Nothing is assumed of `F`, `G`, `H` beyond measurability of each velocity fibre.

## The `ℝ≥0∞` proof is shorter than the real-valued one

`ENNReal.tsum_comm`, `ENNReal.tsum_mul_left` and `ENNReal.tsum_le_tsum` are unconditional, so the
summability bookkeeping that forces the real-valued core through a **discrete Young inequality**
(`ℓ¹ ∗ ℓ² → ℓ²`) has no counterpart here: the `ℓ¹` factor is pulled straight out of the double sum
and one Cauchy–Schwarz finishes. **Discrete Young is not used at all below.** The chain is

1. `lintegral_fiber_trilinear_le` — Hölder in `η` (`ENNReal.lintegral_mul_le_Lp_mul_Lq` at
   `p = q = 2`) plus the velocity-shift invariance `lintegral_sub_right_eq_self`;
2. `ennL2_tsum_mul_le` — Cauchy–Schwarz on the lattice, which in `ℝ≥0∞` *is* the same Hölder
   inequality read against `Measure.count`: `∑'` over the lattice is `∫⁻ ∂Measure.count`
   (`lintegral_count`), and that closes it in four lines with no discrete machinery;
3. `tsum_le_latticeBracketConst_mul_ennWeightedL2` — the weighted `ℓ¹ ⊆ ℓ²` embedding, again the
   same Cauchy–Schwarz, with `S_q = latticeBracketConst d q` identified through
   `summable_latticeBracket_rpow_neg`.

## Two cores, never one

`trilinear_core_l1H_enn` (bracket weight on `H`) and `trilinear_core_l1G_enn` (bracket weight on
`G`) are **separate declarations with different hypotheses**, exactly as their real-valued siblings
are, so that unification and not the prover picks the variant. They are not interchangeable and they
must not be merged or fused behind a `variant : Bool` argument: a consumer whose weighted `ℓ²` mass
is available on `G` cannot supply the `H`-weighted right-hand side, and conversely.

## Provenance

Commissioned by the Landau-damping repository, whose nonlinear-commutator packet applies both cores
to majorants throughout; promoted here unchanged under its register entry `PROM-P08-enncore`. The
`eq:P08-…` labels in the declaration docstrings below are that packet's source labels
(`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `lem:P08-P05`, tex lines 879–908 and
1320–1323) and are kept verbatim, because the promotion changed no statement, no proof and no
declaration docstring.

## Regime

Every `d`, every `n`, every `q > d/2`, every per-mode velocity shift family `c`. No positivity or
decay hypothesis beyond `ℝ≥0∞`-valuedness, and no finiteness anywhere.
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal

variable {d n : ℕ}

/-! ## The `ℝ≥0∞` `L²` surfaces

Four names, all built from one: `ennL2` on lattice families, `ennFiberL2` on the velocity fibre,
and the two weighted forms as `ennL2`/`ennMixedL2` of the weighted family — so the weighted norms
need no separate algebra. Every one of them is total: no summability, no `MemLp`, and `⊤` is a
value. -/

/-- **`ℓ²_k` norm of an `ℝ≥0∞`-valued lattice family**, `‖a‖ = (∑'_k (a k)²)^{1/2}`. -/
noncomputable def ennL2 (a : (Fin d → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∑' k : Fin d → ℤ, a k ^ 2) ^ (2 : ℝ)⁻¹

/-- **`L²_η` norm of the `k`-th velocity fibre** of an `ℝ≥0∞`-valued coefficient family,
`(∫⁻ η, (F k η)²)^{1/2}`. The `ℝ≥0∞` twin of `fiberL2`, and unlike it *not* a `toReal`. -/
noncomputable def ennFiberL2 (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (k : Fin d → ℤ) : ℝ≥0∞ :=
  (∫⁻ η, F k η ^ 2) ^ (2 : ℝ)⁻¹

/-- **Mixed `ℓ²_k L²_η` norm**, the `ℝ≥0∞` twin of `mixedL2`. -/
noncomputable def ennMixedL2 (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ennL2 (ennFiberL2 F)

/-- **`‖⟨ℓ⟩^q H‖_{ℓ²_ℓ}`**, the weighted lattice norm of `eq:P08-T1`'s right-hand side. -/
noncomputable def ennWeightedL2 (q : ℝ) (H : (Fin d → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ennL2 fun l => ENNReal.ofReal (latticeBracket l ^ q) * H l

/-- **`‖⟨k⟩^q G‖_{ℓ²_k L²_η}`**, the weighted mixed norm of `eq:P08-T2`'s right-hand side. -/
noncomputable def ennWeightedMixedL2 (q : ℝ)
    (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  ennMixedL2 fun k η => ENNReal.ofReal (latticeBracket k ^ q) * G k η

/-! ### Elementary algebra of the two norms -/

/-- Squaring undoes the square root: `‖a‖² = ∑'_k (a k)²`. -/
theorem ennL2_sq (a : (Fin d → ℤ) → ℝ≥0∞) : ennL2 a ^ 2 = ∑' k : Fin d → ℤ, a k ^ 2 := by
  rw [ennL2, ← ENNReal.rpow_natCast ((∑' k : Fin d → ℤ, a k ^ 2) ^ (2 : ℝ)⁻¹) 2,
    ← ENNReal.rpow_mul]
  norm_num

/-- Squaring undoes the square root, on the fibre. -/
theorem ennFiberL2_sq (F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (k : Fin d → ℤ) :
    ennFiberL2 F k ^ 2 = ∫⁻ η, F k η ^ 2 := by
  rw [ennFiberL2, ← ENNReal.rpow_natCast ((∫⁻ η, F k η ^ 2) ^ (2 : ℝ)⁻¹) 2, ← ENNReal.rpow_mul]
  norm_num

/-- `ennL2` is monotone in the family, pointwise. -/
theorem ennL2_mono {a b : (Fin d → ℤ) → ℝ≥0∞} (h : ∀ k, a k ≤ b k) : ennL2 a ≤ ennL2 b :=
  ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun k => pow_le_pow_left' (h k) 2) (by norm_num)

/-- `ennFiberL2` is monotone in the family, pointwise. -/
theorem ennFiberL2_mono {F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : ∀ k η, F k η ≤ G k η) (k : Fin d → ℤ) : ennFiberL2 F k ≤ ennFiberL2 G k :=
  ENNReal.rpow_le_rpow (lintegral_mono fun η => pow_le_pow_left' (h k η) 2) (by norm_num)

/-- `ennMixedL2` is monotone in the family, pointwise. -/
theorem ennMixedL2_mono {F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : ∀ k η, F k η ≤ G k η) : ennMixedL2 F ≤ ennMixedL2 G :=
  ennL2_mono fun k => ennFiberL2_mono h k

/-- **Homogeneity of `ennL2`**: a constant `ℝ≥0∞` multiplier factors straight out, with no
finiteness side condition (`ENNReal.tsum_mul_left` is unconditional). -/
theorem ennL2_const_mul (r : ℝ≥0∞) (a : (Fin d → ℤ) → ℝ≥0∞) :
    ennL2 (fun k => r * a k) = r * ennL2 a := by
  have hsq : ∀ k : Fin d → ℤ, (r * a k) ^ 2 = r ^ 2 * a k ^ 2 := fun k => by ring
  rw [ennL2, ennL2, tsum_congr hsq, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹),
    ← ENNReal.rpow_natCast r 2, ← ENNReal.rpow_mul]
  norm_num

/-- **Translation invariance of `ennL2`**, subtractive form: the lattice `tsum` does not see a
shift of the index. Hypothesis-free, as every `ℝ≥0∞` `tsum` reindex is. -/
theorem ennL2_sub_right (a : (Fin d → ℤ) → ℝ≥0∞) (l : Fin d → ℤ) :
    ennL2 (fun k => a (k - l)) = ennL2 a := by
  rw [ennL2, ennL2]
  congr 1
  exact (Equiv.subRight l).tsum_eq fun k => a k ^ 2

/-- **Translation invariance of `ennL2`**, additive form. -/
theorem ennL2_add_left (a : (Fin d → ℤ) → ℝ≥0∞) (l : Fin d → ℤ) :
    ennL2 (fun k => a (l + k)) = ennL2 a := by
  rw [ennL2, ennL2]
  congr 1
  exact (Equiv.addLeft l).tsum_eq fun k => a k ^ 2

/-- **Homogeneity of `ennFiberL2`** in a constant multiplier: `‖r·G_k‖_{L²} = r·‖G_k‖_{L²}`.
Needs measurability of the fibre, to pull `r²` out of `∫⁻`. -/
theorem ennFiberL2_const_mul (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hG : ∀ k, Measurable (G k)) (r : (Fin d → ℤ) → ℝ≥0∞) (k : Fin d → ℤ) :
    ennFiberL2 (fun k η => r k * G k η) k = r k * ennFiberL2 G k := by
  have hsq : ∀ η, (r k * G k η) ^ 2 = r k ^ 2 * G k η ^ 2 := fun η => by ring
  rw [ennFiberL2, ennFiberL2, lintegral_congr hsq,
    lintegral_const_mul (r k ^ 2) ((hG k).pow_const 2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹),
    ← ENNReal.rpow_natCast (r k) 2, ← ENNReal.rpow_mul]
  norm_num

/-- `‖⟨k⟩^q G‖_{ℓ²L²}` is `ennL2` of the weighted fibre norms — the form the `l1G` core needs. -/
theorem ennWeightedMixedL2_eq (q : ℝ) (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hG : ∀ k, Measurable (G k)) :
    ennWeightedMixedL2 q G
      = ennL2 fun k => ENNReal.ofReal (latticeBracket k ^ q) * ennFiberL2 G k := by
  rw [ennWeightedMixedL2, ennMixedL2]
  congr 1
  funext k
  exact ennFiberL2_const_mul G hG (fun k => ENNReal.ofReal (latticeBracket k ^ q)) k

/-! ## Cauchy–Schwarz on the lattice

The blueprint records this as gate G6-A's one Mathlib risk: `ENNReal.lintegral_mul_le_Lp_mul_Lq`
exists, but "the counting-measure/`tsum` analogue of Cauchy–Schwarz may not be in Mathlib". It is
not missing — it *is* that lemma, read against `Measure.count`, because `lintegral_count` turns the
lower Lebesgue integral over the discrete lattice into a `tsum`. Every function on `Fin d → ℤ` is
measurable (`Measurable.of_discrete`), so nothing is assumed. -/

/-- **Discrete Cauchy–Schwarz in `ℝ≥0∞`**: `∑'_k a_k b_k ≤ ‖a‖_{ℓ²}·‖b‖_{ℓ²}`.

Hölder at `p = q = 2` against `Measure.count`. **No summability hypothesis and no finiteness
hypothesis**: both sides may be `⊤`. -/
theorem ennL2_tsum_mul_le (a b : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' k : Fin d → ℤ, a k * b k ≤ ennL2 a * ennL2 b := by
  have hcount : ∀ f : (Fin d → ℤ) → ℝ≥0∞, ∫⁻ k, f k ∂Measure.count = ∑' k, f k :=
    fun f => lintegral_count f
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := (Measure.count : Measure (Fin d → ℤ)))
    (p := 2) (q := 2) Real.HolderConjugate.two_two (f := a) (g := b)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  simp only [Pi.mul_apply] at h
  rw [hcount, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num] at h
  have e1 : ∫⁻ k, a k ^ (2 : ℝ) ∂Measure.count = ∑' k : Fin d → ℤ, a k ^ 2 := by
    rw [← hcount]
    exact lintegral_congr fun k => by rw [ENNReal.rpow_two]
  have e2 : ∫⁻ k, b k ^ (2 : ℝ) ∂Measure.count = ∑' k : Fin d → ℤ, b k ^ 2 := by
    rw [← hcount]
    exact lintegral_congr fun k => by rw [ENNReal.rpow_two]
  rw [e1, e2] at h
  exact h

/-! ## The weighted `ℓ¹ ⊆ ℓ²` embedding, and `S_q` -/

/-- **`S_q` in `ℝ≥0∞`**: `‖⟨·⟩^{−q}‖_{ℓ²} = latticeBracketConst d q` above the critical exponent.

This is the one place a real `tsum` is imported: `summable_latticeBracket_rpow_neg` supplies the
convergence that makes `ENNReal.ofReal` commute with the sum, and `latticeBracketConst` is by
definition the square root of that sum. -/
theorem ennL2_ofReal_latticeBracket_rpow_neg {q : ℝ} (hq : (d : ℝ) / 2 < q) :
    ennL2 (fun l : Fin d → ℤ => ENNReal.ofReal (latticeBracket l ^ (-q)))
      = ENNReal.ofReal (latticeBracketConst d q) := by
  have hb : ∀ l : Fin d → ℤ, (0 : ℝ) ≤ latticeBracket l := fun l => mixedBracket_nonneg l _
  have hterm : ∀ l : Fin d → ℤ,
      ENNReal.ofReal (latticeBracket l ^ (-q)) ^ 2
        = ENNReal.ofReal (latticeBracket l ^ (-(2 * q))) := by
    intro l
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (hb l) _),
      ← Real.rpow_natCast (latticeBracket l ^ (-q)) 2, ← Real.rpow_mul (hb l)]
    norm_num
    ring_nf
  have hsum : Summable fun l : Fin d → ℤ => latticeBracket l ^ (-(2 * q)) :=
    summable_latticeBracket_rpow_neg hq
  have h0 : ∀ l : Fin d → ℤ, (0 : ℝ) ≤ latticeBracket l ^ (-(2 * q)) := fun l =>
    Real.rpow_nonneg (hb l) _
  rw [ennL2]
  simp only [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hsum, latticeBracketConst, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg h0) (by norm_num)]
  norm_num

/-- **The weighted `ℓ¹ ⊆ ℓ²` embedding in `ℝ≥0∞`**: for `q > d/2`,

`∑'_ℓ H ℓ ≤ S_q · ‖⟨ℓ⟩^q H‖_{ℓ²_ℓ}`.

Split `H ℓ = ⟨ℓ⟩^{−q}·(⟨ℓ⟩^q H ℓ)` and apply `ennL2_tsum_mul_le`. **No summability hypothesis**:
if the weighted `ℓ²` mass is `⊤` the bound is vacuous, exactly as `lem:P08-P05` intends. -/
theorem tsum_le_latticeBracketConst_mul_ennWeightedL2 {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (H : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' l : Fin d → ℤ, H l
      ≤ ENNReal.ofReal (latticeBracketConst d q) * ennWeightedL2 q H := by
  have hbpos : ∀ l : Fin d → ℤ, (0 : ℝ) < latticeBracket l := fun l => mixedBracket_pos l _
  have hsplit : ∀ l : Fin d → ℤ,
      H l = ENNReal.ofReal (latticeBracket l ^ (-q))
        * (ENNReal.ofReal (latticeBracket l ^ q) * H l) := by
    intro l
    have hone : ENNReal.ofReal (latticeBracket l ^ (-q)) * ENNReal.ofReal (latticeBracket l ^ q)
        = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hbpos l).le _),
        ← Real.rpow_add (hbpos l), neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    calc H l = 1 * H l := (one_mul _).symm
      _ = ENNReal.ofReal (latticeBracket l ^ (-q)) * ENNReal.ofReal (latticeBracket l ^ q)
            * H l := by rw [hone]
      _ = ENNReal.ofReal (latticeBracket l ^ (-q))
            * (ENNReal.ofReal (latticeBracket l ^ q) * H l) := by ring
  calc ∑' l : Fin d → ℤ, H l
      = ∑' l : Fin d → ℤ, ENNReal.ofReal (latticeBracket l ^ (-q))
          * (ENNReal.ofReal (latticeBracket l ^ q) * H l) := by
        exact tsum_congr hsplit
    _ ≤ ennL2 (fun l : Fin d → ℤ => ENNReal.ofReal (latticeBracket l ^ (-q)))
          * ennWeightedL2 q H :=
        ennL2_tsum_mul_le _ _
    _ = ENNReal.ofReal (latticeBracketConst d q) * ennWeightedL2 q H := by
        rw [ennL2_ofReal_latticeBracket_rpow_neg hq]

/-! ## The per-mode Hölder atom, with the shift -/

/-- **Per-mode fibre bound, `ℝ≥0∞` form.** For any velocity shift `c`,

`∫⁻ η, F k η · H ℓ · G m (η − c) ≤ ‖F k‖_{L²} · H ℓ · ‖G m‖_{L²}`.

Pull `H ℓ` out (legitimate even when `H ℓ = ⊤`, since the remaining integrand is measurable),
apply `ENNReal.lintegral_mul_le_Lp_mul_Lq` at `p = q = 2`, and recognize the shifted factor by
`lintegral_sub_right_eq_self` — translation invariance of `volume`, which needs no hypothesis at
all. The `ℝ≥0∞` twin of `integral_norm_fiber_trilinear_le`, with the two `MemLp` hypotheses
replaced by plain measurability. -/
theorem lintegral_fiber_trilinear_le
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (H : (Fin d → ℤ) → ℝ≥0∞)
    (c : EuclideanSpace ℝ (Fin n)) (k l m : Fin d → ℤ)
    (hF : Measurable (F k)) (hG : Measurable (G m)) :
    ∫⁻ η, F k η * H l * G m (η - c) ≤ ennFiberL2 F k * H l * ennFiberL2 G m := by
  have hGshift : Measurable fun η : EuclideanSpace ℝ (Fin n) => G m (η - c) :=
    hG.comp (measurable_id.sub_const c)
  -- Hölder in `η` on the pair `(F k, G m (· − c))`.
  have hholder : ∫⁻ η, F k η * G m (η - c)
      ≤ (∫⁻ η, F k η ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        * (∫⁻ η, G m (η - c) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (f := F k) (g := fun η => G m (η - c))
      hF.aemeasurable hGshift.aemeasurable
    simpa only [Pi.mul_apply] using h
  have hF2 : (∫⁻ η, F k η ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ennFiberL2 F k := by
    rw [ennFiberL2, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
    congr 1
    exact lintegral_congr fun η => by rw [ENNReal.rpow_two]
  have hG2 : (∫⁻ η, G m (η - c) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = ennFiberL2 G m := by
    rw [ennFiberL2, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
    congr 1
    calc ∫⁻ η, G m (η - c) ^ (2 : ℝ) = ∫⁻ η, G m (η - c) ^ 2 :=
          lintegral_congr fun η => by rw [ENNReal.rpow_two]
      _ = ∫⁻ η, G m η ^ 2 := lintegral_sub_right_eq_self (fun η => G m η ^ 2) c
  have hcomm : ∀ η : EuclideanSpace ℝ (Fin n),
      F k η * H l * G m (η - c) = H l * (F k η * G m (η - c)) := fun η => by ring
  calc ∫⁻ η, F k η * H l * G m (η - c) = ∫⁻ η, H l * (F k η * G m (η - c)) :=
        lintegral_congr hcomm
    _ = H l * ∫⁻ η, F k η * G m (η - c) := lintegral_const_mul (H l) (hF.mul hGshift)
    _ ≤ H l * (ennFiberL2 F k * ennFiberL2 G m) := by
        refine mul_le_mul_right ?_ _
        rw [← hF2, ← hG2]
        exact hholder
    _ = ennFiberL2 F k * H l * ennFiberL2 G m := by ring

/-! ## The reduction to the fibre-norm majorant

Common to both variants: index by index, the `η`-integral is replaced by the product of the two
fibre norms. -/

/-- **Fibre reduction, `ℝ≥0∞` form** (`eq:P05-reduced` in the nonnegative reading). The double
sum of `η`-integrals is bounded by the double sum of the scalar majorant. -/
theorem tsum_lintegral_trilinear_le_tsum
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (H : (Fin d → ℤ) → ℝ≥0∞)
    (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, F k η * H l * G (k - l) (η - c l)
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ,
          ennFiberL2 F k * H l * ennFiberL2 G (k - l) :=
  ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l =>
    lintegral_fiber_trilinear_le F G H (c l) k l (k - l) (hF k) (hG (k - l))

/-! ## Item 42 — `eq:P08-T1`, the bracket weight on `H` -/

/-- **`lem:P08-P05`, estimate `eq:P08-T1` — the `ℝ≥0∞` majorant form, weight on `H`.**

For `q > d/2`, any `[0,∞]`-valued measurable fibres `F, G`, any `[0,∞]`-valued lattice symbol `H`
and **any per-mode velocity shift family `c`**,

`∑'_k ∑'_ℓ ∫⁻ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)
    ≤ S_q · ‖F‖_{ℓ²L²} · ‖G‖_{ℓ²L²} · ‖⟨ℓ⟩^q H‖_{ℓ²}`,

with `S_q = latticeBracketConst d q` and **no hidden factor** — the constant of `eq:P08-q`
verbatim. Both sides may be `⊤`, in which case the inequality is vacuous, which is exactly the
reading `lem:P08-P05`'s proof records (tex line 1322).

Proof: the fibre reduction, then `ENNReal.tsum_comm` to bring the `ℓ`-sum outside, then
Cauchy–Schwarz in `k` on the two fibre-norm sequences (the shift `k ↦ k − ℓ` is invisible to
`ennL2`), then the weighted `ℓ¹` embedding on `H`. **No discrete Young inequality is needed**,
unlike the real-valued base version.

⚠️ Not interchangeable with `trilinear_core_l1G_enn`; see the module docstring (correction C6). -/
theorem trilinear_core_l1H_enn {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (H : (Fin d → ℤ) → ℝ≥0∞)
    (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, F k η * H l * G (k - l) (η - c l)
      ≤ ENNReal.ofReal (latticeBracketConst d q) * ennMixedL2 F * ennMixedL2 G
          * ennWeightedL2 q H := by
  set A : (Fin d → ℤ) → ℝ≥0∞ := ennFiberL2 F with hA
  set B : (Fin d → ℤ) → ℝ≥0∞ := ennFiberL2 G with hB
  -- Bring the `ℓ`-sum outside and factor `H ℓ` out of the `k`-sum.
  have hswap : (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, A k * H l * B (k - l))
      = ∑' l : Fin d → ℤ, H l * ∑' k : Fin d → ℤ, A k * B (k - l) := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun l => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => by ring
  -- Cauchy–Schwarz in `k`, the shift absorbed by `ennL2_sub_right`.
  have hinner : ∀ l : Fin d → ℤ,
      (∑' k : Fin d → ℤ, A k * B (k - l)) ≤ ennMixedL2 F * ennMixedL2 G := by
    intro l
    calc ∑' k : Fin d → ℤ, A k * B (k - l)
        ≤ ennL2 A * ennL2 (fun k => B (k - l)) := ennL2_tsum_mul_le _ _
      _ = ennMixedL2 F * ennMixedL2 G := by rw [ennL2_sub_right B l, hA, hB, ennMixedL2, ennMixedL2]
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, F k η * H l * G (k - l) (η - c l)
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, A k * H l * B (k - l) :=
        tsum_lintegral_trilinear_le_tsum F G H c hF hG
    _ = ∑' l : Fin d → ℤ, H l * ∑' k : Fin d → ℤ, A k * B (k - l) := hswap
    _ ≤ ∑' l : Fin d → ℤ, H l * (ennMixedL2 F * ennMixedL2 G) :=
        ENNReal.tsum_le_tsum fun l => mul_le_mul_right (hinner l) _
    _ = (∑' l : Fin d → ℤ, H l) * (ennMixedL2 F * ennMixedL2 G) := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (latticeBracketConst d q) * ennWeightedL2 q H
          * (ennMixedL2 F * ennMixedL2 G) :=
        mul_le_mul_left (tsum_le_latticeBracketConst_mul_ennWeightedL2 hq H) _
    _ = ENNReal.ofReal (latticeBracketConst d q) * ennMixedL2 F * ennMixedL2 G
          * ennWeightedL2 q H := by ring

/-! ## Item 43 — `eq:P08-T2`, the bracket weight on `G` -/

/-- **`lem:P08-P05`, estimate `eq:P08-T2` — the `ℝ≥0∞` majorant form, weight on `G`.**

Same left-hand side as `trilinear_core_l1H_enn`, but the bracket weight sits on the fibre norms of
`G` and `H` enters with its plain `ℓ²` mass:

`∑'_k ∑'_ℓ ∫⁻ η, F k η · H ℓ · G (k−ℓ) (η − c ℓ)
    ≤ S_q · ‖F‖_{ℓ²L²} · ‖H‖_{ℓ²} · ‖⟨k⟩^q G‖_{ℓ²L²}`.

Proof: the fibre reduction, then the reindex `k = m + ℓ` which puts the *`G`*-index in the outer
slot, then Cauchy–Schwarz in `ℓ` on `F` and `H`, then the weighted `ℓ¹` embedding on the fibre
norms of `G`. `ennFiberL2_const_mul` is what identifies `‖⟨·⟩^q‖`-weighted fibre norms with the
fibre norms of the weighted family, and it is the one place measurability of `G` is spent twice.

⚠️ Region I of `lem:P08-T0` needs **this** variant, not `trilinear_core_l1H_enn`; see the module
docstring (correction C6). -/
theorem trilinear_core_l1G_enn {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (F G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (H : (Fin d → ℤ) → ℝ≥0∞)
    (c : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, F k η * H l * G (k - l) (η - c l)
      ≤ ENNReal.ofReal (latticeBracketConst d q) * ennMixedL2 F * ennL2 H
          * ennWeightedMixedL2 q G := by
  set A : (Fin d → ℤ) → ℝ≥0∞ := ennFiberL2 F with hA
  set B : (Fin d → ℤ) → ℝ≥0∞ := ennFiberL2 G with hB
  -- Reindex `k = m + ℓ` inside each `ℓ`-slice, then swap so that `m` is the outer index.
  have hreindex : ∀ l : Fin d → ℤ,
      (∑' k : Fin d → ℤ, A k * H l * B (k - l))
        = ∑' m : Fin d → ℤ, A (l + m) * H l * B m := by
    intro l
    have h := (Equiv.addLeft l).tsum_eq fun k : Fin d → ℤ => A k * H l * B (k - l)
    rw [← h]
    refine tsum_congr fun m => ?_
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  have hswap : (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, A k * H l * B (k - l))
      = ∑' m : Fin d → ℤ, B m * ∑' l : Fin d → ℤ, A (l + m) * H l := by
    rw [ENNReal.tsum_comm]
    rw [show (∑' l : Fin d → ℤ, ∑' k : Fin d → ℤ, A k * H l * B (k - l))
        = ∑' l : Fin d → ℤ, ∑' m : Fin d → ℤ, A (l + m) * H l * B m from
      tsum_congr hreindex, ENNReal.tsum_comm]
    refine tsum_congr fun m => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun l => by ring
  -- Cauchy–Schwarz in `ℓ`, the shift absorbed by `ennL2_add_left`.
  have hinner : ∀ m : Fin d → ℤ,
      (∑' l : Fin d → ℤ, A (l + m) * H l) ≤ ennMixedL2 F * ennL2 H := by
    intro m
    have hre : ennL2 (fun l : Fin d → ℤ => A (l + m)) = ennL2 A := by
      rw [show (fun l : Fin d → ℤ => A (l + m)) = fun l : Fin d → ℤ => A (l - (-m)) by
        funext l; rw [sub_neg_eq_add]]
      exact ennL2_sub_right A (-m)
    calc ∑' l : Fin d → ℤ, A (l + m) * H l
        ≤ ennL2 (fun l => A (l + m)) * ennL2 H := ennL2_tsum_mul_le _ _
      _ = ennMixedL2 F * ennL2 H := by rw [hre, hA, ennMixedL2]
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η, F k η * H l * G (k - l) (η - c l)
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, A k * H l * B (k - l) :=
        tsum_lintegral_trilinear_le_tsum F G H c hF hG
    _ = ∑' m : Fin d → ℤ, B m * ∑' l : Fin d → ℤ, A (l + m) * H l := hswap
    _ ≤ ∑' m : Fin d → ℤ, B m * (ennMixedL2 F * ennL2 H) :=
        ENNReal.tsum_le_tsum fun m => mul_le_mul_right (hinner m) _
    _ = (∑' m : Fin d → ℤ, B m) * (ennMixedL2 F * ennL2 H) := ENNReal.tsum_mul_right
    _ ≤ ENNReal.ofReal (latticeBracketConst d q) * ennWeightedL2 q B
          * (ennMixedL2 F * ennL2 H) :=
        mul_le_mul_left (tsum_le_latticeBracketConst_mul_ennWeightedL2 hq B) _
    _ = ENNReal.ofReal (latticeBracketConst d q) * ennMixedL2 F * ennL2 H
          * ennWeightedMixedL2 q G := by
        rw [hB, ennWeightedL2, ← ennWeightedMixedL2_eq q G hG]
        ring

/-! ## Item 44 — the bridges to the real-valued `fiberL2` / `mixedL2`

⚠️ **`fiberL2` *is* `(eLpNorm …).toReal`, and `toReal ⊤ = 0`.** Every bridge below therefore puts
`≠ ⊤` in **conclusion** position, conjoined with the identity, so that a consumer which needs the
finiteness gets it from the same lemma rather than from a docstring. This is the trap
`AGENTS.md` records as four-times-bitten. -/

/-- For an a.e. strongly measurable fibre, the `ℝ≥0∞` fibre norm of `‖a k ·‖ₑ` is the Mathlib
`L²` seminorm. -/
theorem ennFiberL2_enorm_eq_eLpNorm (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin d → ℤ) (ha : AEStronglyMeasurable (a k) volume) :
    ennFiberL2 (fun k η => ‖a k η‖ₑ) k
      = eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [ennFiberL2, eLpNorm_two_eq_rpow_lintegral _ _ ha]

/-- **Fibre bridge (item 44).** On an `L²` fibre the `ℝ≥0∞` fibre norm is finite and equals
`ENNReal.ofReal (fiberL2 a k)`.

`≠ ⊤` is in the conclusion, deliberately: without it the `ofReal (toReal …)` round trip is not
invertible and the identity alone would be useless to a consumer that has to rule out `⊤`. -/
theorem ennFiberL2_enorm_ne_top_and_eq (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin d → ℤ) (ha : MemLp (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ennFiberL2 (fun k η => ‖a k η‖ₑ) k ≠ ⊤ ∧
      ennFiberL2 (fun k η => ‖a k η‖ₑ) k = ENNReal.ofReal (fiberL2 a k) := by
  have hne := ha.eLpNorm_ne_top
  rw [ennFiberL2_enorm_eq_eLpNorm a k ha.aestronglyMeasurable, fiberL2, ENNReal.ofReal_toReal hne]
  exact ⟨hne, rfl⟩

/-- **Mixed bridge (item 44).** If every fibre is `L²` and the fibre norms are square-summable,
the `ℝ≥0∞` mixed norm is finite and equals `ENNReal.ofReal (mixedL2 a)`.

Both hypotheses are exactly the real-valued side's own: `fiberL2` needs `MemLp` to be the fibre
`L²` norm rather than `0`, and `mixedL2` needs summability to be the mixed norm rather than `0`.
`≠ ⊤` is again in the conclusion. -/
theorem ennMixedL2_enorm_ne_top_and_eq (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (ha : ∀ k, MemLp (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hs : Summable fun k : Fin d → ℤ => fiberL2 a k ^ 2) :
    ennMixedL2 (fun k η => ‖a k η‖ₑ) ≠ ⊤ ∧
      ennMixedL2 (fun k η => ‖a k η‖ₑ) = ENNReal.ofReal (mixedL2 a) := by
  have hfib : ∀ k, ennFiberL2 (fun k η => ‖a k η‖ₑ) k = ENNReal.ofReal (fiberL2 a k) :=
    fun k => (ennFiberL2_enorm_ne_top_and_eq a k (ha k)).2
  have h0 : ∀ k : Fin d → ℤ, (0 : ℝ) ≤ fiberL2 a k ^ 2 := fun k => sq_nonneg _
  have hsq : (∑' k : Fin d → ℤ, ennFiberL2 (fun k η => ‖a k η‖ₑ) k ^ 2)
      = ENNReal.ofReal (∑' k : Fin d → ℤ, fiberL2 a k ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg h0 hs]
    refine tsum_congr fun k => ?_
    rw [hfib k, ← ENNReal.ofReal_pow (fiberL2_nonneg a k)]
  have hval : ennMixedL2 (fun k η => ‖a k η‖ₑ) = ENNReal.ofReal (mixedL2 a) := by
    rw [ennMixedL2, ennL2, hsq, mixedL2, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg h0) (by norm_num)]
    norm_num
  exact ⟨by rw [hval]; exact ENNReal.ofReal_ne_top, hval⟩

end CylinderFourier

namespace CylinderFourier
open MeasureTheory
open scoped ENNReal

/-- A constant factors out of the mixed extended L2 norm. -/
theorem ennMixedL2_const_mul {d n : ℕ}
    (G : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hG : ∀ k, Measurable (G k)) (r : ℝ≥0∞) :
    ennMixedL2 (fun k eta => r * G k eta) = r * ennMixedL2 G := by
  rw [ennMixedL2, ennMixedL2]
  rw [show ennFiberL2 (fun k eta => r * G k eta) =
      (fun k => r * ennFiberL2 G k) by
    funext k
    exact ennFiberL2_const_mul G hG (fun _ => r) k]
  exact ennL2_const_mul r (ennFiberL2 G)


end CylinderFourier
