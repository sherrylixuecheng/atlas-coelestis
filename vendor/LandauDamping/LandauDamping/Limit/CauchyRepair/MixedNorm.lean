import LandauDamping.Limit.Classes
import LandauDamping.Gevrey.Nonlinear.Decomposition.ShearSum

/-!
# P15a Layer D — the `ℓ¹_k L²_η` mixed norm and the dual sheared Minkowski bound

The coefficient-side content of planner finding **M3**. The source's `eq:P15a-aniso-Hq0` transfers
an `H^{q_0}(𝕋^d)` field bound across the free-transport pullback to an `H^{q_0}_{z,v}` bound, and
that step is false: the pullback of a torus field is constant along the characteristics, so
`∫_{𝕋^d}|E(z+tv)|² dz = ‖E‖²_{L²(𝕋^d)}` for *every* `v` and the `v`-integral diverges unless
`E ≡ 0`. Consequently the product estimate `lem:P15a-product` cannot be a symmetric Moser split;
it must be **anisotropic** — Hölder in `z` at fixed `v`, then `L²` in `v` — which on the
coefficient carrier measures the field by its `ℓ²_l`-weighted mode sum and the smooth factor by
its **`ℓ¹_k L²_η`** mixed norm. This file supplies that norm and the Minkowski-type bound the
anisotropic split needs.

## The three declarations

* `l1L2Norm a = ∑'_k ‖a(k, ·)‖_{L²_η}` (item 17), `ℝ≥0∞`-valued so that it is total, matching
  `weightedCoeffSq`'s convention: no summability, no `MemLp`, and `⊤` is a legitimate value.
  With subadditivity, a.e.-invariance, and nonnegativity.
* `l1L2Norm_le_sobolevNormQ` (item 18): above the critical exponent, `d/2 < p`, the `ℓ¹_k`
  mixed norm is controlled by the joint Sobolev norm at order `p`. This is the `d/2` fixed orders
  the smooth factor pays; the consumers (`∇_v f⁰` Schwartz, `𝒟ₜ S_{ε'} f_{ε'}` at order `σ+1`)
  have them to spare.
* `mixedL2_le_l2_weight_mul_l1L2` (item 19): the **dual** of the landed
  `Nonlinear.ennMixedL2_enorm_shearConv_le` (`Gevrey/Nonlinear/Decomposition/ShearSum.lean`).
  There the shear weight `H` is measured in `ℓ¹` and the data in `ℓ²_k L²_η`; here the roles are
  swapped — `H` in `ℓ²` and the data in `ℓ¹_k L²_η`.

## Why the dual bound is *not* a weighted Cauchy–Schwarz

`ShearSum.lean` avoids a countable Minkowski inequality by splitting `H = √H·√H`, which works
exactly because its weight is `ℓ¹`. Here the weight is `ℓ²` and the `ℓ¹` sits on the *data* index,
so that trick does not transfer. The route taken instead is a bilinear expansion followed by two
Cauchy–Schwarz steps, all in `[0,∞]` where every rearrangement is unconditional: reindex the
majorant by `m = k − l`, expand `(∑'_m F_m)² = ∑'_m ∑'_{m'} F_m F_{m'}`, move `∫⁻` and `∑'_k`
inside (`lintegral_tsum`, `ENNReal.tsum_comm`), and bound each `(m, m')` pair by
`‖F_m‖·‖F_{m'}‖` — Hölder at `p = q = 2` in `η`, then the discrete Cauchy–Schwarz
`CylinderFourier.ennL2_tsum_mul_le` in `k`. For fixed `m` the `η`-integral is translation
invariant and the `k`-sum reindexes, so `‖F_m‖_{ℓ²_kL²_η} = ‖H‖_{ℓ²}·‖Ψ(m, ·)‖_{L²}` exactly.

## Regime

Every `d`, every shear time `t` (no sign condition), every nonnegative square-summable lattice
weight, and every coefficient field with a.e.-strongly-measurable fibres. Items 17 and 19 are
total in `[0,∞]`; item 18 is the one descent to `ℝ` and carries its finiteness hypothesis on the
dominating side, as `sobolevNormQ`'s junk value `0` at `⊤` requires.

## Register

* `PROM-P15a-shear` (filed): all three declarations mention **no** Landau-damping object — only
  `LatticeVec d`, `EuclideanSpace ℝ (Fin d)`, `eLpNorm` and a shear vector — so they belong beside
  `ShearSum.lean` in `AnalysisBase`. Not promoted here; the entry batches the round trip.
* `MATH-lq`: `l1L2Norm` is the **first mixed-norm `ℓ^q_k` object in this repository** (every
  landed mixed norm so far is `ℓ²_k`). The entry is restated, not closed.
* `MATH-P15a-aniso-Hq0` carries finding M3 itself; the field-side replacement is
  `bareFieldCoeff_l2_weighted_le_xlowNorm` in `CauchyRepair/FieldXlow.lean`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, `lem:P15a-aniso` Step 4 and `lem:P15a-product`, as
repaired under blueprint gate **GATE-A(i)** (`_formalization/p15a_cauchy_repair.blueprint.md`,
items 17–19). Neither item 17 nor item 19 has a source label: they are new objects, the
coefficient-side content of M3's repair.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item 17 — the `ℓ¹_k L²_η` mixed norm -/

/-- **The `ℓ¹_k L²_η` mixed norm of a coefficient field**,

    ‖a‖_{ℓ¹_k L²_η} = ∑_k ‖a(k, ·)‖_{L²(ℝ^d)} .

`ℝ≥0∞`-valued and therefore total: no summability, no `MemLp`, no measurability, and `⊤` is a
legitimate value — the same convention as `weightedCoeffSq`, so that the descent to `ℝ` happens
once, in `l1L2Norm_le_sobolevNormQ`, and carries its own finiteness there.

This is the **first mixed-norm `ℓ^q_k` object in this repository** (`MATH-lq`): every landed mixed
norm — `mixedL2`, `ennMixedL2`, `weightedCoeffSq` — is `ℓ²` in the lattice index.

Regime: every `d`, every coefficient field. Faithfulness: exact (new object; no source label). -/
def l1L2Norm (a : MixedCoeffField d d) : ℝ≥0∞ :=
  ∑' k : LatticeVec d, eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

theorem l1L2Norm_def (a : MixedCoeffField d d) :
    l1L2Norm a
      = ∑' k : LatticeVec d, eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- Nonnegativity, trivial in `ℝ≥0∞` — recorded because every estimate downstream quotes it. -/
theorem l1L2Norm_nonneg (a : MixedCoeffField d d) : 0 ≤ l1L2Norm a := zero_le

/-- The norm only sees the a.e.-class of each velocity fibre. -/
theorem l1L2Norm_congr_ae {a b : MixedCoeffField d d}
    (h : ∀ k : LatticeVec d,
      a k =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] b k) :
    l1L2Norm a = l1L2Norm b :=
  tsum_congr fun k => eLpNorm_congr_ae (h k)

/-- **Subadditivity**, with the sharp constant `1`: the fibrewise `L²` triangle inequality
(`eLpNorm_add_le`) followed by `ENNReal.tsum_add`. Both fields need a.e.-strongly-measurable
fibres, which is all `MemLp` supplies and all the triangle inequality needs. -/
theorem l1L2Norm_add_le {a b : MixedCoeffField d d}
    (ha : ∀ k : LatticeVec d,
      AEStronglyMeasurable (a k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hb : ∀ k : LatticeVec d,
      AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    l1L2Norm (a + b) ≤ l1L2Norm a + l1L2Norm b := by
  rw [l1L2Norm_def, l1L2Norm_def, l1L2Norm_def, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have hk : (a + b) k = a k + b k := Pi.add_apply a b k
  rw [hk]
  exact eLpNorm_add_le (by norm_num)

/-! ## Item 18 — the `ℓ²_k(⟨k⟩^p) → ℓ¹_k` comparison, above the critical exponent -/

/-- **`ℓ¹_k L²_η` is controlled by the joint Sobolev norm at any order `p > d/2`**:

    ‖a‖_{ℓ¹_k L²_η} ≤ S_p · ‖⟨∇_z, ∇_v⟩^p a‖_{L²} ,   S_p = latticeBracketConst d p .

The engine is `CylinderFourier.weighted_l1_le_latticeBracketConst_mul_l2` applied to the family of
fibre `L²` masses `k ↦ ‖a(k, ·)‖_{L²}`; the weighted `ℓ²` hypothesis it needs is supplied by the
pointwise domination `⟨k⟩ ≤ ⟨k, η⟩`, which is why the comparison costs exactly `d/2` orders and no
more.

`hfin` sits on the dominating side, as it must: `sobolevNormQ` is a `toReal` and takes the junk
value `0` when `weightedCoeffSq` is `⊤`, so without it the inequality would be satisfiable with
the right-hand side collapsed.

Regime: every `d`, every real `p` with `d/2 < p`, every coefficient field with finite weighted
coefficient square. Faithfulness: exact — this is the `d/2` fixed orders the smooth factor pays;
`∇_v f⁰` (Schwartz) and `𝒟ₜ S_{ε'} f_{ε'}` (order `σ+1 ≫ q_0+d`) both have them to spare. -/
theorem l1L2Norm_le_sobolevNormQ {p : ℝ} (hp : (d : ℝ) / 2 < p) (a : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a) ≠ ⊤) :
    (l1L2Norm a).toReal
      ≤ latticeBracketConst d p * sobolevNormQ p (mixedCoeffUncurry a) := by
  by_cases ha : ∀ k, AEStronglyMeasurable (a k) volume
  swap
  · push_neg at ha
    obtain ⟨k, hk⟩ := ha
    have htop : l1L2Norm a = ⊤ := by
      apply top_unique
      rw [← eLpNorm_of_not_aestronglyMeasurable (p := 2) hk, l1L2Norm_def]
      exact le_tsum (fun j => eLpNorm (a j) 2 volume) k
    rw [htop, ENNReal.toReal_top]
    exact mul_nonneg (latticeBracketConst_pos hp).le (Real.sqrt_nonneg _)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt hd0 hp
  -- (1) the weighted fibre masses are the summands of `weightedCoeffSq`, hence each is finite
  have hGtot : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2)
      = weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a) := rfl
  have htot : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2) ≠ ⊤ := by
    rw [hGtot]; exact hfin
  have hGne : ∀ k : LatticeVec d, (∫⁻ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top htot (le_tsum (fun j : LatticeVec d =>
      ∫⁻ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (sobolevWeight p j η) ^ 2 * ‖a j η‖ₑ ^ 2) k)
  -- (2) `1 ≤ ⟨k, η⟩^p`, so every plain fibre `L²` mass is finite too
  have hwt1 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevWeight p k η) ^ 2 := by
    intro k η
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevWeight p k η) := by
      rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
      exact ENNReal.ofReal_le_ofReal (one_le_sobolevWeight hp0.le k η)
    calc (1 : ℝ≥0∞) = 1 ^ 2 := (one_pow 2).symm
      _ ≤ ENNReal.ofReal (sobolevWeight p k η) ^ 2 := pow_le_pow_left' h1 2
  have hmass : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖a k η‖ₑ ^ 2)
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2 := by
    intro k
    refine lintegral_mono fun η => ?_
    calc ‖a k η‖ₑ ^ 2 = 1 * ‖a k η‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2 :=
          mul_le_mul_left (hwt1 k η) _
  have hfibne : ∀ k : LatticeVec d,
      eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro k
    have h3 : (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖a k η‖ₑ ^ 2) ≠ ⊤ :=
      ne_top_of_le_ne_top (hGne k) (hmass k)
    rw [← ennFiberL2_enorm_eq_eLpNorm a k (ha k), ennFiberL2]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) h3
  -- (3) `⟨k⟩ ≤ ⟨k, η⟩` pointwise, hence the weighted termwise comparison
  have hlbm : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      latticeBracket k ≤ mixedBracket k η := by
    intro k η
    rw [latticeBracket_eq_sqrt]
    simp only [mixedBracket]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖η‖])
  have hlb0 : ∀ k : LatticeVec d, (0 : ℝ) ≤ latticeBracket k := by
    intro k
    rw [latticeBracket_eq_sqrt]
    exact Real.sqrt_nonneg _
  have hwterm : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (latticeBracket k ^ p) ^ 2
        ≤ ENNReal.ofReal (sobolevWeight p k η) ^ 2 := by
    intro k η
    refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
    rw [sobolevWeight_apply]
    exact Real.rpow_le_rpow (hlb0 k) (hlbm k η) hp0.le
  have hterm : ∀ k : LatticeVec d,
      (latticeBracket k ^ p
          * (eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) ^ 2
        ≤ (∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2).toReal := by
    intro k
    have hlbp : (0 : ℝ) ≤ latticeBracket k ^ p := Real.rpow_nonneg (hlb0 k) p
    have hE : (ENNReal.ofReal (latticeBracket k ^ p)
          * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ^ 2
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2 := by
      rw [mul_pow, ← ennFiberL2_enorm_eq_eLpNorm a k (ha k), ennFiberL2_sq,
        ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      exact lintegral_mono fun η => mul_le_mul_left (hwterm k η) _
    have hEr := ENNReal.toReal_mono (hGne k) hE
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlbp] at hEr
  -- (4) the `ℓ²` summability hypothesis the engine needs, and its sum
  have hGsummable : Summable fun k : LatticeVec d =>
      (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2).toReal :=
    ENNReal.summable_toReal htot
  have hsummable : Summable fun k : LatticeVec d =>
      (latticeBracket k ^ p
        * (eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hterm hGsummable
  have hSbound : (∑' k : LatticeVec d,
      (latticeBracket k ^ p
        * (eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) ^ 2)
      ≤ (weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a)).toReal := by
    have h1 : (∑' k : LatticeVec d,
        (∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2).toReal)
        = (weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a)).toReal := by
      rw [← hGtot, ENNReal.tsum_toReal_eq hGne]
    rw [← h1]
    exact Summable.tsum_le_tsum hterm hsummable hGsummable
  -- (5) the weighted `ℓ¹ ⊆ ℓ²` engine, at the fibre `L²` masses
  have hnormH : ∀ k : LatticeVec d,
      ‖(((eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal : ℝ) : ℂ)‖
        = (eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
    intro k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hengine := weighted_l1_le_latticeBracketConst_mul_l2 hp
    (fun k : LatticeVec d =>
      (((eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal : ℝ) : ℂ))
    (by simpa only [hnormH] using hsummable)
  have hl1 : (l1L2Norm a).toReal
      = ∑' k : LatticeVec d,
          (eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [l1L2Norm_def, ENNReal.tsum_toReal_eq hfibne]
  have hC0 : (0 : ℝ) ≤ latticeBracketConst d p := (latticeBracketConst_pos hp).le
  calc (l1L2Norm a).toReal
      = ∑' k : LatticeVec d,
          ‖(((eLpNorm (a k) 2
              (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal : ℝ) : ℂ)‖ := by
        rw [hl1]; exact tsum_congr fun k => (hnormH k).symm
    _ ≤ latticeBracketConst d p
          * Real.sqrt (∑' k : LatticeVec d, (latticeBracket k ^ p
              * ‖(((eLpNorm (a k) 2
                  (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal : ℝ) : ℂ)‖) ^ 2) :=
        hengine.2
    _ ≤ latticeBracketConst d p
          * Real.sqrt ((weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a)).toReal) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC0
        simpa only [hnormH] using hSbound
    _ = latticeBracketConst d p * sobolevNormQ p (mixedCoeffUncurry a) := by
        rw [sobolevNormQ_def]

/-! ## Item 19 — the dual sheared Minkowski bound -/

/-- **The bilinear-expansion Minkowski bound in `[0,∞]`**: the mixed `ℓ²_k L²_η` norm of a
countable sum is at most the sum of the mixed norms.

Stated as its own lemma because it is the step the dual bound cannot get from a weighted
Cauchy–Schwarz. Route, all unconditional in `[0,∞]`: `(∑'_m F_m)² = ∑'_m ∑'_{m'} F_m F_{m'}`
(`pow_two` plus `ENNReal.tsum_mul_left`/`_right`), then `lintegral_tsum` and `ENNReal.tsum_comm`
to put the pair sum outermost, then Hölder at `p = q = 2` in `η` and
`CylinderFourier.ennL2_tsum_mul_le` in `k` on each pair. -/
private theorem ennMixedL2_tsum_le
    (F : LatticeVec d → LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hF : ∀ m k, AEMeasurable (F m k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k η => ∑' m : LatticeVec d, F m k η)
      ≤ ∑' m : LatticeVec d, ennMixedL2 (F m) := by
  -- `ennMixedL2` as a single sum-integral (the `hmix` step of `ShearSum.lean`)
  have hmix : ∀ G : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      ennMixedL2 G = (∑' k : LatticeVec d, ∫⁻ η, G k η ^ 2) ^ ((2 : ℝ)⁻¹) := by
    intro G
    rw [ennMixedL2, ennL2]
    congr 1
    exact tsum_congr fun k => ennFiberL2_sq G k
  -- per pair `(m, m')`: Hölder at `p = q = 2` in `η`, then discrete Cauchy–Schwarz in `k`
  have hpair : ∀ m m' : LatticeVec d,
      (∑' k : LatticeVec d, ∫⁻ η, F m k η * F m' k η)
        ≤ ennMixedL2 (F m) * ennMixedL2 (F m') := by
    intro m m'
    have hfib : ∀ k : LatticeVec d,
        (∫⁻ η, F m k η * F m' k η) ≤ ennFiberL2 (F m) k * ennFiberL2 (F m') k := by
      intro k
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2) (q := 2)
        Real.HolderConjugate.two_two (f := F m k) (g := F m' k) (hF m k) (hF m' k)
      simp only [Pi.mul_apply] at h
      rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num] at h
      have e1 : ∀ n : LatticeVec d,
          (∫⁻ η : EuclideanSpace ℝ (Fin d), F n k η ^ (2 : ℝ))
            = ∫⁻ η : EuclideanSpace ℝ (Fin d), F n k η ^ 2 :=
        fun n => lintegral_congr fun η => ENNReal.rpow_two _
      rw [e1 m, e1 m'] at h
      exact h
    calc (∑' k : LatticeVec d, ∫⁻ η, F m k η * F m' k η)
        ≤ ∑' k : LatticeVec d, ennFiberL2 (F m) k * ennFiberL2 (F m') k :=
          ENNReal.tsum_le_tsum hfib
      _ ≤ ennL2 (ennFiberL2 (F m)) * ennL2 (ennFiberL2 (F m')) := ennL2_tsum_mul_le _ _
      _ = ennMixedL2 (F m) * ennMixedL2 (F m') := rfl
  -- the bilinear expansion, unconditional in `[0,∞]`
  have hsq : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (∑' m : LatticeVec d, F m k η) ^ 2
        = ∑' m : LatticeVec d, ∑' m' : LatticeVec d, F m k η * F m' k η := by
    intro k η
    rw [pow_two, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun m => ENNReal.tsum_mul_left.symm
  have hint : ∀ k : LatticeVec d,
      (∫⁻ η, (∑' m : LatticeVec d, F m k η) ^ 2)
        = ∑' m : LatticeVec d, ∑' m' : LatticeVec d, ∫⁻ η, F m k η * F m' k η := by
    intro k
    let pair (m m' : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) := F m k η * F m' k η
    have hPair (m m' : LatticeVec d) : AEMeasurable (pair m m') volume :=
      (hF m k).mul (hF m' k)
    have hInner (m : LatticeVec d) :
        AEMeasurable (fun η => ∑' m' : LatticeVec d, pair m m' η) volume :=
      AEMeasurable.tsum (hPair m)
    calc
      _ = ∫⁻ η, ∑' m : LatticeVec d, ∑' m' : LatticeVec d, pair m m' η :=
        lintegral_congr (hsq k)
      _ = ∑' m : LatticeVec d, ∫⁻ η, ∑' m' : LatticeVec d, pair m m' η :=
        lintegral_tsum hInner
      _ = _ := tsum_congr fun m => lintegral_tsum (hPair m)
  have hmain : (∑' k : LatticeVec d, ∫⁻ η, (∑' m : LatticeVec d, F m k η) ^ 2)
      ≤ (∑' m : LatticeVec d, ennMixedL2 (F m)) ^ 2 := by
    calc (∑' k : LatticeVec d, ∫⁻ η, (∑' m : LatticeVec d, F m k η) ^ 2)
        = ∑' k : LatticeVec d, ∑' m : LatticeVec d, ∑' m' : LatticeVec d,
              ∫⁻ η, F m k η * F m' k η := tsum_congr hint
      _ = ∑' m : LatticeVec d, ∑' k : LatticeVec d, ∑' m' : LatticeVec d,
              ∫⁻ η, F m k η * F m' k η := ENNReal.tsum_comm
      _ = ∑' m : LatticeVec d, ∑' m' : LatticeVec d, ∑' k : LatticeVec d,
              ∫⁻ η, F m k η * F m' k η := tsum_congr fun m => ENNReal.tsum_comm
      _ ≤ ∑' m : LatticeVec d, ∑' m' : LatticeVec d,
              ennMixedL2 (F m) * ennMixedL2 (F m') :=
            ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun m' => hpair m m'
      _ = (∑' m : LatticeVec d, ennMixedL2 (F m)) ^ 2 := by
            rw [pow_two, ← ENNReal.tsum_mul_right]
            exact tsum_congr fun m => ENNReal.tsum_mul_left
  rw [hmix]
  calc (∑' k : LatticeVec d, ∫⁻ η, (∑' m : LatticeVec d, F m k η) ^ 2) ^ ((2 : ℝ)⁻¹)
      ≤ ((∑' m : LatticeVec d, ennMixedL2 (F m)) ^ 2) ^ ((2 : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow hmain (by norm_num)
    _ = ∑' m : LatticeVec d, ennMixedL2 (F m) := Nonlinear.ennSq_rpowHalf _

/-- **The shear reindex `l ↦ k − l`.** Moving the `ℓ¹` index of the majorant from the *weight*
slot to the *data* slot, which is what makes the dual bound's outer sum the one that factorizes.
Unconditional in `[0,∞]`: `Equiv.subLeft k` plus `sub_sub_cancel`. -/
private theorem tsum_shearWeight_reindex (t : ℝ) (H : LatticeVec d → ℝ)
    (Ψ : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    (∑' l : LatticeVec d,
        ENNReal.ofReal (H l) * ‖Ψ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      = ∑' m : LatticeVec d,
          ENNReal.ofReal (H (k - m)) * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ := by
  refine Eq.trans (((Equiv.subLeft k).tsum_eq fun l : LatticeVec d =>
    ENNReal.ofReal (H l) * ‖Ψ (k - l) (η - t • latticeToEuclidean l)‖ₑ).symm) ?_
  refine tsum_congr fun m => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]

/-- **Each reindexed summand's mixed norm factorizes exactly**:

    ‖ (k, η) ↦ H_{k−m} Ψ(m, η − t(k−m)) ‖_{ℓ²_k L²_η} = ‖H‖_{ℓ²} · ‖Ψ(m, ·)‖_{L²} .

For fixed `m` the `η`-integral is translation invariant
(`Internal.EuclideanVelocity.lintegral_norm_sq_sub_right`), so it does not depend on `k` at all,
and the `k`-sum reindexes to `∑'_l H_l²` by `Equiv.subRight m`. This is where the `ℓ²` half of the
dual bound's constant comes from, and it is an equality, not an estimate. -/
private theorem ennMixedL2_shearWeightTerm (t : ℝ) (H : LatticeVec d → ℝ)
    (hH0 : ∀ l, 0 ≤ H l) (hHsq : Summable fun l => H l ^ 2)
    (Ψ : MixedCoeffField d d) (m : LatticeVec d)
    (hΨm : AEStronglyMeasurable (Ψ m) volume) :
    ennMixedL2 (fun k η => ENNReal.ofReal (H (k - m))
        * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ)
      = ENNReal.ofReal (Real.sqrt (∑' l : LatticeVec d, H l ^ 2))
          * eLpNorm (Ψ m) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hS0 : (0 : ℝ) ≤ ∑' l : LatticeVec d, H l ^ 2 :=
    tsum_nonneg fun l => sq_nonneg (H l)
  have hfib : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), (ENNReal.ofReal (H (k - m))
          * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ) ^ 2)
        = ENNReal.ofReal (H (k - m)) ^ 2
            * ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖Ψ m η‖ₑ ^ 2 := by
    intro k
    rw [lintegral_congr fun η => mul_pow (ENNReal.ofReal (H (k - m)))
        ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ 2,
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      Internal.EuclideanVelocity.lintegral_norm_sq_sub_right (Ψ m)
        (t • latticeToEuclidean (k - m))]
  have hksum0 : (∑' k : LatticeVec d, ENNReal.ofReal (H (k - m)) ^ 2)
      = ∑' l : LatticeVec d, ENNReal.ofReal (H l) ^ 2 :=
    (Equiv.subRight m).tsum_eq fun l : LatticeVec d => ENNReal.ofReal (H l) ^ 2
  have hofReal : (∑' l : LatticeVec d, ENNReal.ofReal (H l) ^ 2)
      = ENNReal.ofReal (∑' l : LatticeVec d, H l ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun l => sq_nonneg (H l)) hHsq]
    exact tsum_congr fun l => (ENNReal.ofReal_pow (hH0 l) 2).symm
  have hmix : ennMixedL2 (fun k η => ENNReal.ofReal (H (k - m))
        * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ)
      = (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          (ENNReal.ofReal (H (k - m))
            * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ) ^ 2) ^ ((2 : ℝ)⁻¹) := by
    rw [ennMixedL2, ennL2]
    congr 1
    exact tsum_congr fun k => ennFiberL2_sq _ k
  rw [hmix, tsum_congr hfib, ENNReal.tsum_mul_right, hksum0, hofReal,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  congr 1
  · rw [ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  · rw [← ennFiberL2_enorm_eq_eLpNorm Ψ m hΨm, ennFiberL2]

/-- **The dual sheared Minkowski bound.** With `Y = (k − l, η − t·l)`,

    |Φ(k, η)| ≤ ∑'_l H_l |Ψ(Y)|   ⟹   ‖Φ‖_{ℓ²_kL²_η} ≤ ‖H‖_{ℓ²} · ‖Ψ‖_{ℓ¹_kL²_η} .

This is the **dual** of the landed `Nonlinear.ennMixedL2_enorm_shearConv_le`, with the two roles
swapped: there `H` is measured in `ℓ¹` and `Ψ` in `ℓ²_k L²_η`; here `H` is measured in `ℓ²` and
`Ψ` in `ℓ¹_k L²_η`. It is the coefficient-side content of finding **M3**'s repair — the `L²`-in-`v`
half of the anisotropic product estimate that replaces the source's symmetric Moser split.

Because the `ℓ¹` index is the *data* index and the weight is `ℓ²`, the `√H·√H` trick of
`ShearSum.lean` does not apply; the proof is a bilinear expansion plus two Cauchy–Schwarz steps
(`ennMixedL2_tsum_le`), after which each summand factorizes exactly, by translation invariance of
`volume` in `η` (`Internal.EuclideanVelocity.lintegral_norm_sq_sub_right`) and an
`Equiv.subRight` reindex in `k`.

Everything is in `[0,∞]`: no summability hypothesis for the `l`-sum being majorized, and both
sides may be `⊤`. `hΨm`, the only measurability hypothesis, **is** used — the termwise
factorization goes through `measurePreserving_sub_right`, which needs the fibre measurable. (The
argument that is carried for interface fidelity and genuinely unused is `_hΦm` on the majorant form
`mixedL2_le_l2_weight_mul_l1L2` below, where the left-hand side is a `∫⁻` and `ennMixedL2_mono`
needs no measurability of `Φ`; it is underscored there rather than linter-suppressed.)

Regime: every `d`, every `t` (no sign condition), every nonnegative square-summable real lattice
weight `H`, every `Ψ` with a.e.-strongly-measurable fibres. Faithfulness: exact (new; no source
label). -/
theorem ennMixedL2_shearConv_l2_le (t : ℝ) (H : LatticeVec d → ℝ) (hH0 : ∀ l, 0 ≤ H l)
    (hHsq : Summable fun l => H l ^ 2) (Ψ : MixedCoeffField d d)
    (hΨm : ∀ k, AEStronglyMeasurable (Ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k η => ∑' l : LatticeVec d,
        ENNReal.ofReal (H l) * ‖Ψ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (Real.sqrt (∑' l, H l ^ 2)) * l1L2Norm Ψ := by
  have hFmeas : ∀ m k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (H (k - m))
        * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro m k
    exact (((hΨm m).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean (k - m)))).enorm).const_mul _
  calc ennMixedL2 (fun k η => ∑' l : LatticeVec d,
          ENNReal.ofReal (H l) * ‖Ψ (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      = ennMixedL2 (fun k η => ∑' m : LatticeVec d, ENNReal.ofReal (H (k - m))
          * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ) := by
        refine congrArg ennMixedL2 ?_
        funext k η
        exact tsum_shearWeight_reindex t H Ψ k η
    _ ≤ ∑' m : LatticeVec d, ennMixedL2 (fun k η => ENNReal.ofReal (H (k - m))
          * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ) :=
        ennMixedL2_tsum_le
          (fun m k η => ENNReal.ofReal (H (k - m))
            * ‖Ψ m (η - t • latticeToEuclidean (k - m))‖ₑ) hFmeas
    _ = ∑' m : LatticeVec d, ENNReal.ofReal (Real.sqrt (∑' l : LatticeVec d, H l ^ 2))
          * eLpNorm (Ψ m) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
        tsum_congr fun m => ennMixedL2_shearWeightTerm t H hH0 hHsq Ψ m (hΨm m)
    _ = ENNReal.ofReal (Real.sqrt (∑' l : LatticeVec d, H l ^ 2)) * l1L2Norm Ψ := by
        rw [l1L2Norm_def]
        exact ENNReal.tsum_mul_left

/-- The majorant form of `ennMixedL2_shearConv_l2_le`: a field dominated fibrewise by the sheared
`ℓ²`-weighted convolution inherits the bound. This is the shape a consumer holding a pointwise
majorant uses; `ennMixedL2_shearConv_l2_le` is the shape a consumer holding the convolution
*itself* uses, and `lem:P15a-product` needs the latter. -/
theorem mixedL2_le_l2_weight_mul_l1L2 (t : ℝ) (H : LatticeVec d → ℝ) (hH0 : ∀ l, 0 ≤ H l)
    (hHsq : Summable fun l => H l ^ 2) (Ψ Φ : MixedCoeffField d d)
    (_hΦm : ∀ k, AEStronglyMeasurable (Φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΨm : ∀ k, AEStronglyMeasurable (Ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΦ : ∀ k η, ‖Φ k η‖ₑ
      ≤ ∑' l : LatticeVec d,
          ENNReal.ofReal (H l) * ‖Ψ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :
    ennMixedL2 (fun k η => ‖Φ k η‖ₑ)
      ≤ ENNReal.ofReal (Real.sqrt (∑' l, H l ^ 2)) * l1L2Norm Ψ :=
  le_trans (ennMixedL2_mono fun k η => hΦ k η)
    (ennMixedL2_shearConv_l2_le t H hH0 hHsq Ψ hΨm)

/-! ## Two-term subadditivity, for the product estimate's two engines -/

/-- **Minkowski for `ennMixedL2`, two terms.** The `ℓ²_k L²_η` norm in `[0,∞]` is subadditive:

    ‖F + G‖_{ℓ²_kL²_η} ≤ ‖F‖_{ℓ²_kL²_η} + ‖G‖_{ℓ²_kL²_η} .

`lem:P15a-product` needs exactly this and no more: its majorant splits into **two** pieces which are
closed by *different* engines — the `ℓ¹`-weighted sheared bound
`Nonlinear.ennMixedL2_enorm_shearConv_le` on the piece that lands on the data, and
`mixedL2_le_l2_weight_mul_l1L2` above on the piece that lands on the field — so the two must be
recombined.

Route: expand `(F+G)² = F² + 2FG + G²`, push `∫⁻` and `∑'_k` through (both are additive in `[0,∞]`,
unconditionally), bound the cross term by `ennMixedL2 F * ennMixedL2 G` with Hölder at `p = q = 2`
in `η` followed by discrete Cauchy–Schwarz in `k` — the same two steps `ennMixedL2_tsum_le` uses
per pair — and recognise `A² + 2AB + B² = (A+B)²`.

Unconditional except for a.e.-measurability of the fibres, which Hölder needs; both sides may
be `⊤`. -/
theorem ennMixedL2_add_le (F G : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hF : ∀ k, AEMeasurable (F k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hG : ∀ k, AEMeasurable (G k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k η => F k η + G k η) ≤ ennMixedL2 F + ennMixedL2 G := by
  have hmix : ∀ K : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      ennMixedL2 K = (∑' k : LatticeVec d, ∫⁻ η, K k η ^ 2) ^ ((2 : ℝ)⁻¹) := by
    intro K
    rw [ennMixedL2, ennL2]
    congr 1
    exact tsum_congr fun k => ennFiberL2_sq K k
  -- the cross term, by Hölder in `η` then discrete Cauchy–Schwarz in `k`
  have hcross : (∑' k : LatticeVec d, ∫⁻ η, F k η * G k η)
      ≤ ennMixedL2 F * ennMixedL2 G := by
    have hfib : ∀ k : LatticeVec d,
        (∫⁻ η, F k η * G k η) ≤ ennFiberL2 F k * ennFiberL2 G k := by
      intro k
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2) (q := 2)
        Real.HolderConjugate.two_two (f := F k) (g := G k) (hF k) (hG k)
      simp only [Pi.mul_apply] at h
      rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num] at h
      have e1 : ∀ K : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
          (∫⁻ η : EuclideanSpace ℝ (Fin d), K k η ^ (2 : ℝ))
            = ∫⁻ η : EuclideanSpace ℝ (Fin d), K k η ^ 2 :=
        fun K => lintegral_congr fun η => ENNReal.rpow_two _
      rw [e1 F, e1 G] at h
      exact h
    calc (∑' k : LatticeVec d, ∫⁻ η, F k η * G k η)
        ≤ ∑' k : LatticeVec d, ennFiberL2 F k * ennFiberL2 G k := ENNReal.tsum_le_tsum hfib
      _ ≤ ennL2 (ennFiberL2 F) * ennL2 (ennFiberL2 G) :=
          ennL2_tsum_mul_le (ennFiberL2 F) (ennFiberL2 G)
      _ = ennMixedL2 F * ennMixedL2 G := rfl
  -- expand the square and assemble
  have hexpand : (∑' k : LatticeVec d, ∫⁻ η, (F k η + G k η) ^ 2)
      ≤ (ennMixedL2 F + ennMixedL2 G) ^ 2 := by
    have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        (F k η + G k η) ^ 2 = F k η ^ 2 + (F k η * G k η + F k η * G k η) + G k η ^ 2 := by
      intro k η; ring
    have hsplit : (∑' k : LatticeVec d, ∫⁻ η, (F k η + G k η) ^ 2)
        = (∑' k : LatticeVec d, ∫⁻ η, F k η ^ 2)
          + ((∑' k : LatticeVec d, ∫⁻ η, F k η * G k η)
              + (∑' k : LatticeVec d, ∫⁻ η, F k η * G k η))
          + ∑' k : LatticeVec d, ∫⁻ η, G k η ^ 2 := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun k => ?_
      calc (∫⁻ η, (F k η + G k η) ^ 2)
          = ∫⁻ η, (F k η ^ 2 + (F k η * G k η + F k η * G k η) + G k η ^ 2) :=
            lintegral_congr fun η => hpt k η
        _ = (∫⁻ η, (F k η ^ 2 + (F k η * G k η + F k η * G k η))) + ∫⁻ η, G k η ^ 2 :=
            lintegral_add_right' _ ((hG k).pow_const 2)
        _ = ((∫⁻ η, F k η ^ 2) + ∫⁻ η, (F k η * G k η + F k η * G k η))
              + ∫⁻ η, G k η ^ 2 :=
            congrArg (· + ∫⁻ η, G k η ^ 2)
              (lintegral_add_right' (fun η => F k η ^ 2)
                (((hF k).mul (hG k)).add ((hF k).mul (hG k))))
        _ = ((∫⁻ η, F k η ^ 2) + ((∫⁻ η, F k η * G k η) + ∫⁻ η, F k η * G k η))
              + ∫⁻ η, G k η ^ 2 :=
            congrArg (fun x => (∫⁻ η, F k η ^ 2) + x + ∫⁻ η, G k η ^ 2)
              (lintegral_add_right' (fun η => F k η * G k η) ((hF k).mul (hG k)))
    have hA : (∑' k : LatticeVec d, ∫⁻ η, F k η ^ 2) = ennMixedL2 F ^ 2 := by
      rw [hmix F, Nonlinear.ennRpowHalf_sq]
    have hB : (∑' k : LatticeVec d, ∫⁻ η, G k η ^ 2) = ennMixedL2 G ^ 2 := by
      rw [hmix G, Nonlinear.ennRpowHalf_sq]
    rw [hsplit, hA, hB]
    have : (ennMixedL2 F + ennMixedL2 G) ^ 2
        = ennMixedL2 F ^ 2 + (ennMixedL2 F * ennMixedL2 G + ennMixedL2 F * ennMixedL2 G)
          + ennMixedL2 G ^ 2 := by ring
    rw [this]
    gcongr
  calc ennMixedL2 (fun k η => F k η + G k η)
      = (∑' k : LatticeVec d, ∫⁻ η, (F k η + G k η) ^ 2) ^ ((2 : ℝ)⁻¹) := hmix _
    _ ≤ ((ennMixedL2 F + ennMixedL2 G) ^ 2) ^ ((2 : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow hexpand (by norm_num)
    _ = ennMixedL2 F + ennMixedL2 G := Nonlinear.ennSq_rpowHalf _

end

end Limit

end LandauDamping
