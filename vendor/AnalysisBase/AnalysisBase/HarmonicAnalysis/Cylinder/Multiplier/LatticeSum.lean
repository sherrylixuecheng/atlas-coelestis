import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import AnalysisBase.HarmonicAnalysis.DiscreteConvolution

/-!
# Lattice bracket sums: `p`-series convergence on `ℤ^d` and the weighted `ℓ¹ ⊆ ℓ²` embedding

Phase-3 slice 5, items E14–E17, re-homing the lattice-specific half of
`TestProject/PDE/HarmonicAnalysis/TrilinearShiftConvolution.lean`.  The index-generic half —
discrete Cauchy–Schwarz, the shear reindexing family, discrete Young — is
`AnalysisBase/HarmonicAnalysis/DiscreteConvolution.lean` (run 5a); this module is its only
lattice-specific consumer and supplies the two facts that genuinely need `ℤ^d`:

* **convergence** of `∑_{k ∈ ℤ^d} ⟨k⟩^{-2q}` in the range `d/2 < q` (`lemma_002` / MR-2), and
* the resulting **weighted `ℓ¹` bound** `∑ |H(k)| ≤ S_q · ‖⟨·⟩^q H‖_{ℓ²}` (`lemma_003` / MR-3),

with `S_q = latticeBracketConst d q` the sharp constant of the Cauchy–Schwarz step, bound once and
for all outside every `k` and every field `H` (AGENTS' constants-uniform-by-type rule).

## The bracket

`latticeBracket` is item E3 in `Multiplier/Bracket.lean`, defined as `mixedBracket k 0` at velocity
dimension `0`; `latticeBracket_eq_sqrt` (E4) is the display `⟨k⟩ = √(1 + |k|²)`.  Its positivity
facts are used here as `mixedBracket_pos k 0` and `latticeNorm_le_mixedBracket k 0`, not re-proved.

## Exponents are **real** throughout

Every occurrence of `⟨k⟩ ^ σ` in this file is `Real.rpow`, matching the source: `q` is a real
Sobolev exponent constrained only by `d/2 < q`, never an integer.

## Convergence route

`summable_latticeBracket_rpow_neg` (E14) is Mathlib's lattice `p`-series
`ZLattice.summable_norm_rpow`, applied to the standard lattice
`L = span ℤ (range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)` inside `EuclideanSpace ℝ (Fin d)`
— whose `ℤ`-rank is `d` by `ZLattice.rank` + `finrank_euclideanSpace_fin` — and transported to
`ℤ^d` along the **existing** embedding `latticeToEuclidean` (item 18.1); no new embedding is
introduced.  The bracket is then dominated by the bare lattice norm off the origin
(`Real.rpow_le_rpow_of_nonpos`, valid because the exponent is negative), with the single spike at
`k = 0` added back by hand: `⟨0⟩ = 1` while `|0| = 0`, so the two differ at exactly one point.

## Naming hazard

Nothing here is related to `CylinderFourier.shearMap` / `shear`
(`SourceNormalized/Shear.lean`), the *continuous velocity* shear `(x, v) ↦ (x - t·v, v)` on
`Cylinder d d`.  The lattice shear `(k, ℓ) ↦ (k - ℓ, ℓ)` of the source is
`DiscreteConvolution.latticeShearEquiv`, in the run-5a module, and is not used by this file.

## Main declarations

* `summable_latticeBracket_rpow_neg` (E14) — `∑_k ⟨k⟩^{-2q} < ∞` for `d/2 < q`.
* `latticeBracketConst` (E15) — the constant `S_q = (∑_k ⟨k⟩^{-2q})^{1/2}`, with
  `latticeBracketConst_pos` (E16).
* `weighted_l1_le_latticeBracketConst_mul_l2` (E17) — `ℓ¹` summability and the bound
  `∑_k |H(k)| ≤ S_q · (∑_k (⟨k⟩^q |H(k)|)²)^{1/2}`.
* `scalar_trilinear_core_l1H` (T1) — the abstract scalar trilinear core with the bracket weight
  on the symbol `H`.
* `scalar_trilinear_core_l1G` (T2) — the same core with the weight on the sequence `b` instead.

## Phase-3 slice 6 addendum — the two abstract scalar cores

Items **T1**/**T2** below re-home the two `M003.a`/`M004.a` cores of
`TestProject/PDE/HarmonicAnalysis/TrilinearEstimate.lean`.  They live here, and not in
`Cylinder/Trilinear/`, because they are **pure lattice sums with no measure theory at all**: their
only three inputs are E17 (just above), `DiscreteConvolution.discrete_young_l1_l2` (E13) and
`DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq` (E5), all already visible from this module's two
existing imports — the file gains **no new import** for them.  The measure-theoretic layer that
consumes them (`fiberL2`, `mixedL2`, the headline estimates) is `Cylinder/Trilinear/*`.
-/

namespace CylinderFourier

open Module

variable {d : ℕ}

/-! ## Item E14 — the lattice `p`-series -/

/-- The bare lattice `p`-series on `ℤ^d`: `∑_k |k|^r` converges for `r < -d`.

Mathlib's `ZLattice.summable_norm_rpow` for the standard lattice
`span ℤ (range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) ⊆ EuclideanSpace ℝ (Fin d)`,
transported to `ℤ^d` along `latticeToEuclidean` (item 18.1), which is injective and lands in the
lattice.  Private: the public statement is the bracket version `summable_latticeBracket_rpow_neg`,
which is what every consumer wants (the bare version has a spurious `k = 0` term). -/
private theorem summable_latticeNorm_rpow {r : ℝ} (hr : r < -(d : ℝ)) :
    Summable fun k : Fin d → ℤ => latticeNorm k ^ r := by
  classical
  set b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis with hb
  set L : Submodule ℤ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℤ (Set.range b) with hL
  have hbi : ∀ i : Fin d, b i = EuclideanSpace.single i (1 : ℝ) := by intro i; simp [hb]
  have hmem : ∀ k : Fin d → ℤ, latticeToEuclidean k ∈ L := by
    intro k
    have hEq : latticeToEuclidean k = ∑ i, k i • b i := by
      ext j
      simp only [hbi]
      simp [latticeToEuclidean, Pi.single_apply]
    rw [hL, hEq]
    exact Submodule.sum_mem _ fun i _ =>
      zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hrank : r < -(Module.finrank ℤ L : ℝ) := by
    rw [ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
    exact hr
  have hsum : Summable fun z : L => ‖z‖ ^ r := ZLattice.summable_norm_rpow L r hrank
  have hinj : Function.Injective
      fun k : Fin d → ℤ => (⟨latticeToEuclidean k, hmem k⟩ : L) := by
    intro k₁ k₂ h
    have h' := congrArg (fun z : L => (z : EuclideanSpace ℝ (Fin d))) h
    funext i
    have hi : ((k₁ i : ℝ)) = ((k₂ i : ℝ)) := congrFun (congrArg WithLp.ofLp h') i
    exact_mod_cast hi
  -- the composed type is spelled out: leaving it to unification is prohibitively slow
  have key : Summable ((fun z : L => ‖z‖ ^ r) ∘
      fun k : Fin d → ℤ => (⟨latticeToEuclidean k, hmem k⟩ : L)) :=
    hsum.comp_injective hinj
  exact key

/-- **Phase-3 slice 5, item E14** (source `summable_bracket_neg_rpow_lattice`, **`lemma_002` /
MR-2**).  **The lattice bracket `p`-series converges above the critical exponent**:

`∑_{k ∈ ℤ^d} ⟨k⟩^{-2q} < ∞`   whenever   `d / 2 < q`.

The exponent is `Real.rpow`; the threshold `d/2 < q` is exactly `-(2q) < -d`, the Mathlib lattice
`p`-series condition.  Unlike the bare `∑ |k|^{-2q}`, this one has no singular term at `k = 0`
(`⟨0⟩ = 1`), which is precisely why the bracket, not the norm, is the object the estimates use. -/
theorem summable_latticeBracket_rpow_neg {q : ℝ} (hq : (d : ℝ) / 2 < q) :
    Summable fun k : Fin d → ℤ => latticeBracket k ^ (-(2 * q)) := by
  classical
  have hexp : -(2 * q) < -(d : ℝ) := by linarith
  have hexp0 : -(2 * q) ≤ 0 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hspike : Summable fun k : Fin d → ℤ => if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      simp only [Finset.mem_singleton] at hk
      simp [hk]
  have hmaj : Summable fun k : Fin d → ℤ =>
      latticeNorm k ^ (-(2 * q)) + (if k = 0 then (1 : ℝ) else 0) :=
    (summable_latticeNorm_rpow hexp).add hspike
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hmaj
  · exact (Real.rpow_pos_of_pos (mixedBracket_pos k 0) _).le
  · rcases eq_or_ne k 0 with rfl | hk
    · have h1 : latticeBracket (0 : Fin d → ℤ) = 1 := by
        rw [latticeBracket_eq_sqrt, latticeNorm_zero]
        norm_num
      have h2 : (0 : ℝ) ≤ latticeNorm (0 : Fin d → ℤ) ^ (-(2 * q)) :=
        Real.rpow_nonneg (latticeNorm_nonneg _) _
      have hone : (if (0 : Fin d → ℤ) = 0 then (1 : ℝ) else 0) = 1 := if_pos rfl
      rw [h1, Real.one_rpow, hone]
      linarith
    · have hpos : 0 < latticeNorm k := latticeNorm_pos hk
      have hle : latticeNorm k ≤ latticeBracket k := latticeNorm_le_mixedBracket k 0
      have h2 : (0 : ℝ) ≤ latticeNorm k ^ (-(2 * q)) :=
        Real.rpow_nonneg (latticeNorm_nonneg _) _
      have := Real.rpow_le_rpow_of_nonpos hpos hle hexp0
      simp only [if_neg hk, add_zero]
      exact this

/-! ## Items E15–E16 — the constant `S_q` -/

/-- **Phase-3 slice 5, item E15.  The lattice bracket constant** (source `latticeBracketConst`,
the `S_q` of `lemma_003`):

`S_q := (∑_{k ∈ ℤ^d} ⟨k⟩^{-2q})^{1/2}`.

Finite exactly in the range `d/2 < q` of item E14 (outside it the `tsum` is Mathlib's junk value
`0`, so no hypothesis is attached to the definition itself; `latticeBracketConst_pos` carries it).

`d` is an **explicit** argument here, where the source carries it as an implicit that every call
site supplies by `(d := d)`; the value is unchanged.  The constant is `∃`-free data bound outside
every `k` and every field, so no `∀ x, ∃ C` inversion is possible. -/
noncomputable def latticeBracketConst (d : ℕ) (q : ℝ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ, latticeBracket k ^ (-(2 * q)))

/-- **Phase-3 slice 5, item E16** (source `latticeBracketConst_pos`).  Above the critical exponent
the constant is strictly positive — the `k = 0` term alone contributes `⟨0⟩^{-2q} = 1`. -/
theorem latticeBracketConst_pos {q : ℝ} (hq : (d : ℝ) / 2 < q) : 0 < latticeBracketConst d q := by
  refine Real.sqrt_pos.mpr
    ((summable_latticeBracket_rpow_neg hq).tsum_pos (fun k => ?_) 0 ?_)
  · exact (Real.rpow_pos_of_pos (mixedBracket_pos k 0) _).le
  · exact Real.rpow_pos_of_pos (mixedBracket_pos (0 : Fin d → ℤ) 0) _

/-! ## Item E17 — the weighted `ℓ¹ ⊆ ℓ²` embedding -/

/-- **Phase-3 slice 5, item E17** (source `weighted_l1_le_latticeBracketConst_mul_l2`,
**`lemma_003` / MR-3**).  **The weighted `ℓ¹` bound**: above the critical exponent, an `ℓ²` bound
on the bracket-weighted coefficients controls the plain `ℓ¹` norm,

`∑_k |H(k)| ≤ S_q · (∑_k (⟨k⟩^q |H(k)|)²)^{1/2}`,

together with the `ℓ¹` summability itself.

Cauchy–Schwarz on counting measure (`DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq`, item E5)
applied to the split `|H(k)| = ⟨k⟩^{-q} · (⟨k⟩^{q}|H(k)|)`; item E14 supplies the summability of
the first factor's square, whose `tsum`'s square root is `S_q` by definition.  Both exponents are
`Real.rpow`. -/
theorem weighted_l1_le_latticeBracketConst_mul_l2 {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (H : (Fin d → ℤ) → ℂ)
    (hH : Summable fun k : Fin d → ℤ => (latticeBracket k ^ q * ‖H k‖) ^ 2) :
    Summable (fun k : Fin d → ℤ => ‖H k‖) ∧
      ∑' k : Fin d → ℤ, ‖H k‖
        ≤ latticeBracketConst d q
            * Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ q * ‖H k‖) ^ 2) := by
  set f : (Fin d → ℤ) → ℝ := fun k => latticeBracket k ^ (-q) with hf
  set g : (Fin d → ℤ) → ℝ := fun k => latticeBracket k ^ q * ‖H k‖ with hg
  -- the split `|H k| = f k * g k`, from `⟨k⟩^{-q} · ⟨k⟩^{q} = 1`
  have hsplit : ∀ k, f k * g k = ‖H k‖ := by
    intro k
    have hb : (0 : ℝ) < latticeBracket k := mixedBracket_pos k 0
    rw [hf, hg, ← mul_assoc, ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, one_mul]
  -- the first factor's square is the summand of item E14
  have hfsq : ∀ k, f k ^ 2 = latticeBracket k ^ (-(2 * q)) := by
    intro k
    have hb : (0 : ℝ) ≤ latticeBracket k := (mixedBracket_pos k 0).le
    rw [hf, ← Real.rpow_natCast (latticeBracket k ^ (-q)) 2, ← Real.rpow_mul hb]
    norm_num
    ring_nf
  have hf2 : Summable fun k : Fin d → ℤ => f k ^ 2 := by
    simpa only [hfsq] using summable_latticeBracket_rpow_neg (d := d) hq
  obtain ⟨hsum, hle⟩ := DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq f g hf2 hH
  have habs : ∀ k, |f k * g k| = ‖H k‖ := by
    intro k
    rw [hsplit k, abs_of_nonneg (norm_nonneg _)]
  have hconst : Real.sqrt (∑' k : Fin d → ℤ, f k ^ 2) = latticeBracketConst d q := by
    rw [latticeBracketConst]
    exact congrArg Real.sqrt (tsum_congr hfsq)
  refine ⟨by simpa only [habs] using hsum, ?_⟩
  calc ∑' k : Fin d → ℤ, ‖H k‖ = ∑' k : Fin d → ℤ, |f k * g k| := by
        exact tsum_congr fun k => (habs k).symm
    _ ≤ Real.sqrt (∑' k : Fin d → ℤ, f k ^ 2) * Real.sqrt (∑' k : Fin d → ℤ, g k ^ 2) := hle
    _ = latticeBracketConst d q
          * Real.sqrt (∑' k : Fin d → ℤ, (latticeBracket k ^ q * ‖H k‖) ^ 2) := by
        rw [hconst]

/-! ## Items T1–T2 — the abstract scalar trilinear cores (Phase-3 slice 6)

The two scalar inequalities underlying the P05b trilinear estimate, stated for bare nonnegative
sequences on `ℤ^d`.  Both bound the same left-hand side

`∑_k a_k · (∑_ℓ ‖H ℓ‖ · b (k − ℓ))`,

the difference being **which factor carries the bracket weight**: T1 puts it on the symbol `H`
(variant 1, MR-1), T2 puts it on `b` (variant 2, MR-2).  T2 is proved *from* T1 by the reflection
reindex `ℓ ↦ k − ℓ`, not by re-running the Cauchy–Schwarz/Young machinery.

Exponent discipline, as everywhere in this file: `latticeBracket ℓ ^ q` is `Real.rpow`, while the
outer `^ 2` on a sequence value is `npow`. -/

/-- **Phase-3 slice 6, item T1** (source `scalar_trilinear_core_l1H`, **MR-1 core, M003.a**).
**Abstract scalar core, variant 1 — the bracket weight on the symbol `H`.**

For nonnegative sequences `a, b : ℤ^d → ℝ` with summable squares, `q > d/2`, and a lattice symbol
`H : ℤ^d → ℂ` of finite bracket-weighted `ℓ²` mass,

`∑_k a_k · (∑_ℓ ‖H ℓ‖ · b (k−ℓ)) ≤ S_q · (∑_k a_k²)^{1/2} · (∑_k b_k²)^{1/2}
    · (∑_ℓ (⟨ℓ⟩^q ‖H ℓ‖)²)^{1/2}`,

with `S_q = latticeBracketConst d q` — no hidden factor.

Pure assembly of three already-proved atoms, with `c = ‖H ·‖` in the `ℓ¹` role:

* `weighted_l1_le_latticeBracketConst_mul_l2` (E17, just above) — `c ∈ ℓ¹` and
  `∑_ℓ ‖H ℓ‖ ≤ S_q · (∑_ℓ (⟨ℓ⟩^q ‖H ℓ‖)²)^{1/2}`;
* `DiscreteConvolution.discrete_young_l1_l2` (E13) — `c ∗ b ∈ ℓ²` with
  `‖c ∗ b‖_{ℓ²} ≤ ‖c‖_{ℓ¹} · ‖b‖_{ℓ²}`;
* `DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq` (E5) — discrete Cauchy–Schwarz in `k`.

The absolute value produced by E5 is inert on the left: `a ≥ 0` and the convolution is a `tsum` of
nonnegative terms. -/
theorem scalar_trilinear_core_l1H {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (a b : (Fin d → ℤ) → ℝ) (H : (Fin d → ℤ) → ℂ)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha2 : Summable fun k : Fin d → ℤ => a k ^ 2)
    (hb2 : Summable fun k : Fin d → ℤ => b k ^ 2)
    (hH : Summable fun l : Fin d → ℤ => (latticeBracket l ^ q * ‖H l‖) ^ 2) :
    ∑' k : Fin d → ℤ, a k * (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l))
      ≤ latticeBracketConst d q * Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * Real.sqrt (∑' k : Fin d → ℤ, b k ^ 2)
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖H l‖) ^ 2) := by
  -- E17: the weighted `ℓ¹` embedding, applied to `c = ‖H ·‖`
  obtain ⟨hcsum, hcle⟩ := weighted_l1_le_latticeBracketConst_mul_l2 hq H hH
  -- E13: discrete Young `ℓ¹ ∗ ℓ² → ℓ²` on `c` and `b`
  obtain ⟨hCBsum, hCBle⟩ :=
    DiscreteConvolution.discrete_young_l1_l2 (fun l : Fin d → ℤ => ‖H l‖) b
      (fun l => norm_nonneg _) hb0 hcsum hb2
  -- E5: discrete Cauchy–Schwarz in `k` against the convolution
  obtain ⟨_, hable⟩ :=
    DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq a
      (fun k : Fin d → ℤ => ∑' l : Fin d → ℤ, ‖H l‖ * b (k - l)) ha2 hCBsum
  have hcb_nonneg : ∀ k : Fin d → ℤ, 0 ≤ ∑' l : Fin d → ℤ, ‖H l‖ * b (k - l) := fun k =>
    tsum_nonneg fun l => mul_nonneg (norm_nonneg _) (hb0 _)
  have hLHS_eq : (∑' k : Fin d → ℤ, a k * (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l)))
      = ∑' k : Fin d → ℤ, |a k * (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l))| :=
    tsum_congr fun k => (abs_of_nonneg (mul_nonneg (ha0 k) (hcb_nonneg k))).symm
  rw [hLHS_eq]
  calc ∑' k : Fin d → ℤ, |a k * (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l))|
      ≤ Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * Real.sqrt (∑' k : Fin d → ℤ, (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l)) ^ 2) := hable
    _ ≤ Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * ((∑' l : Fin d → ℤ, ‖H l‖) * Real.sqrt (∑' k : Fin d → ℤ, b k ^ 2)) :=
        mul_le_mul_of_nonneg_left hCBle (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * ((latticeBracketConst d q
              * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖H l‖) ^ 2))
            * Real.sqrt (∑' k : Fin d → ℤ, b k ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcle (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = latticeBracketConst d q * Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * Real.sqrt (∑' k : Fin d → ℤ, b k ^ 2)
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ q * ‖H l‖) ^ 2) := by ring

/-- **Phase-3 slice 6, item T2** (source `scalar_trilinear_core_l1G`, **MR-2 core, M004.a**).
**Abstract scalar core, variant 2 — the bracket weight on `b`.**

For nonnegative `a, b : ℤ^d → ℝ` with `a` of summable square, `q > d/2`, a lattice symbol `H` of
summable square, and `b` of summable bracket-weighted square,

`∑_k a_k · (∑_ℓ ‖H ℓ‖ · b (k−ℓ)) ≤ S_q · (∑_k a_k²)^{1/2} · (∑_ℓ ‖H ℓ‖²)^{1/2}
    · (∑_m (⟨m⟩^q b_m)²)^{1/2}`.

⚠️ **Note the hypothesis list: there is no `Summable (b ·²)`.**  That `b ∈ ℓ¹` — hence `b ∈ ℓ²` —
is *derived* inside item T1 from the weighted embedding E17, which is the whole point of variant 2.

The proof is the mirror of variant 1 rather than a re-derivation: apply T1 at `a := a`,
`b := fun ℓ => ‖H ℓ‖` (the plain-`ℓ²` role) and `H := fun m => ((b m : ℝ) : ℂ)` (the weighted
role), using `‖((b m : ℝ) : ℂ)‖ = b m` for `b ≥ 0`, and match the two inner convolutions by the
reflection reindex `ℓ ↦ k − ℓ` (`Equiv.subLeft`). -/
theorem scalar_trilinear_core_l1G {q : ℝ} (hq : (d : ℝ) / 2 < q)
    (a b : (Fin d → ℤ) → ℝ) (H : (Fin d → ℤ) → ℂ)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha2 : Summable fun k : Fin d → ℤ => a k ^ 2)
    (hH : Summable fun l : Fin d → ℤ => ‖H l‖ ^ 2)
    (hb : Summable fun m : Fin d → ℤ => (latticeBracket m ^ q * b m) ^ 2) :
    ∑' k : Fin d → ℤ, a k * (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l))
      ≤ latticeBracketConst d q * Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * Real.sqrt (∑' l : Fin d → ℤ, ‖H l‖ ^ 2)
          * Real.sqrt (∑' m : Fin d → ℤ, (latticeBracket m ^ q * b m) ^ 2) := by
  -- the `ℂ`-coercion of a nonnegative real has norm equal to the real itself
  have hnorm : ∀ l : Fin d → ℤ, ‖((b l : ℝ) : ℂ)‖ = b l := fun l => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 l)]
  -- reflection reindex `ℓ ↦ k − ℓ` matches the two inner convolutions, per `k`
  have hinner : ∀ k : Fin d → ℤ,
      (∑' l : Fin d → ℤ, b l * ‖H (k - l)‖) = ∑' l : Fin d → ℤ, ‖H l‖ * b (k - l) := by
    intro k
    have hre := (Equiv.subLeft k).tsum_eq fun l : Fin d → ℤ => ‖H l‖ * b (k - l)
    simp only [Equiv.subLeft_apply, sub_sub_cancel] at hre
    rw [← hre]
    exact tsum_congr fun l => mul_comm _ _
  -- weighted-square summability transported to the `ℂ`-coercion of `b`
  have hHweighted : Summable fun l : Fin d → ℤ =>
      (latticeBracket l ^ q * ‖((b l : ℝ) : ℂ)‖) ^ 2 := by
    simpa only [hnorm] using hb
  have hkey := scalar_trilinear_core_l1H hq a (fun l : Fin d → ℤ => ‖H l‖)
    (fun m : Fin d → ℤ => ((b m : ℝ) : ℂ)) ha0 (fun _ => norm_nonneg _) ha2 hH hHweighted
  simp only [hnorm] at hkey
  calc ∑' k : Fin d → ℤ, a k * (∑' l : Fin d → ℤ, ‖H l‖ * b (k - l))
      = ∑' k : Fin d → ℤ, a k * (∑' l : Fin d → ℤ, b l * ‖H (k - l)‖) :=
        tsum_congr fun k => by rw [hinner k]
    _ ≤ latticeBracketConst d q * Real.sqrt (∑' k : Fin d → ℤ, a k ^ 2)
          * Real.sqrt (∑' l : Fin d → ℤ, ‖H l‖ ^ 2)
          * Real.sqrt (∑' m : Fin d → ℤ, (latticeBracket m ^ q * b m) ^ 2) := hkey

end CylinderFourier
