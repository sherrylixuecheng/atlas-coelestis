import Mathlib

/-!
# Discrete convolution on counting measure — Cauchy–Schwarz, reindexing, Young

Index-generic toolkit for sums over a discrete index set.  Nothing here is tied to a
lattice: the Cauchy–Schwarz layer is stated for an arbitrary index type `ι`, and the
reindexing/Young layer for an arbitrary `AddCommGroup G`.  The lattice-specific
consumers (`G = Fin d → ℤ`) live downstream in
`AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/LatticeSum.lean`.

This is the **discrete** (counting-measure) companion of
`AnalysisBase/HarmonicAnalysis/ConvolutionLp.lean`, which treats the *continuous*
`ℝ`-convolution; the two share no statement.

## Contents

* `tsum_abs_mul_le_sqrt_tsum_sq` — discrete Cauchy–Schwarz on counting measure:
  for `f g : ι → ℝ` with summable squares, `∑' i, |f i * g i| ≤ √(∑' f²) · √(∑' g²)`,
  together with the summability of `|f · g|`.  No sign hypotheses.
* `sqrt_sum_sq_sum_le` (private) — finite Minkowski over a finite index family:
  `√(∑ᵢ (∑_{l∈T} x l i)²) ≤ ∑_{l∈T} √(∑ᵢ (x l i)²)`.
* `tsum_comp_sub_right`, `tsum_sq_sub_right` — translation invariance of
  counting-measure sums along `k ↦ k - l`.
* `latticeShearEquiv` and `tsum_latticeShear` — the shear automorphism
  `(k, l) ↦ (k - l, l)` of `G × G` and the resulting `ℝ≥0∞`-valued reindexing identity.
* `discrete_young_l1_l2` — the discrete Young inequality `ℓ¹ ∗ ℓ² → ℓ²` with sharp
  constant `1`.

## Mathlib reuse

Two statements that are often proved by hand in this setting are cited from Mathlib
rather than re-derived:

* the tsum-level discrete Cauchy–Schwarz is `Real.summable_mul_of_Lp_Lq_of_nonneg`
  together with `Real.inner_le_Lp_mul_Lq_tsum_of_nonneg` at `p = q = 2`
  (`Mathlib.Analysis.MeanInequalities`), modulo the `(∑ ·)^(1/2 : ℝ)` ↔ `√(∑ ·)`
  conversion;
* the two-term finite Minkowski inequality that drives the induction in
  `sqrt_sum_sq_sum_le` is `Real.Lp_add_le` at `p = 2`, modulo `|·|² = ·²`.

The family Minkowski inequality `sqrt_sum_sq_sum_le` itself is *not* in Mathlib and is
proved here by induction on the outer finset.

## Naming

`latticeShearEquiv` is the **discrete** shear `(k, l) ↦ (k - l, l)` on `G × G`.  It is
unrelated to `CylinderFourier.shear` / `CylinderFourier.shearMap`, which are the
*continuous velocity* shear `(x, v) ↦ (x - t • v, v)` on the cylinder phase space.
-/

open scoped ENNReal

namespace DiscreteConvolution

/-! ## Discrete Cauchy–Schwarz on counting measure -/

/-- `|h ·| ^ (2 : ℝ)` (an `rpow`) is `h · ^ 2` (an `npow`).  The bridge used to feed
Mathlib's `Real.Lp_add_le` / `Real.inner_le_Lp_mul_Lq_tsum_of_nonneg`, which are stated
with real exponents, from statements written with natural squares. -/
private theorem rpow_two_abs {ι : Type*} (h : ι → ℝ) :
    (fun i => |h i| ^ (2 : ℝ)) = fun i => h i ^ 2 := by
  funext i
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- **Discrete Cauchy–Schwarz on counting measure.**
For arbitrary `f g : ι → ℝ` (no sign hypotheses) with summable squares, the absolute
pointwise product is summable and
`∑' i, |f i · g i| ≤ √(∑' i, f i ²) · √(∑' i, g i ²)`.

Both halves are Mathlib at `p = q = 2`, applied to `|f|` and `|g|`:
`Real.summable_mul_of_Lp_Lq_of_nonneg` for the summability and
`Real.inner_le_Lp_mul_Lq_tsum_of_nonneg` for the bound, with `sq_abs` identifying the
square masses, `abs_mul` the product, and `Real.sqrt_eq_rpow` the two spellings of the
square root. -/
theorem tsum_abs_mul_le_sqrt_tsum_sq {ι : Type*} (f g : ι → ℝ)
    (hf2 : Summable fun i => f i ^ 2) (hg2 : Summable fun i => g i ^ 2) :
    Summable (fun i => |f i * g i|) ∧
      ∑' i, |f i * g i| ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
  have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hf2' : Summable (fun i => |f i| ^ (2 : ℝ)) := by rw [rpow_two_abs f]; exact hf2
  have hg2' : Summable (fun i => |g i| ^ (2 : ℝ)) := by rw [rpow_two_abs g]; exact hg2
  have hsum : Summable (fun i => |f i| * |g i|) :=
    Real.summable_mul_of_Lp_Lq_of_nonneg hconj (fun i => abs_nonneg (f i))
      (fun i => abs_nonneg (g i)) hf2' hg2'
  have hle := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hconj (fun i => abs_nonneg (f i))
    (fun i => abs_nonneg (g i)) hf2' hg2'
  rw [rpow_two_abs f, rpow_two_abs g] at hle
  refine ⟨by simpa only [abs_mul] using hsum, ?_⟩
  calc ∑' i, |f i * g i| = ∑' i, |f i| * |g i| := by simp only [abs_mul]
    _ ≤ (∑' i, f i ^ 2) ^ ((1 : ℝ) / 2) * (∑' i, g i ^ 2) ^ ((1 : ℝ) / 2) := hle
    _ = Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- **Finite Minkowski for the `ℓ²`-norm over a finite index family.**
For finite `S : Finset ι`, `T : Finset κ` and reals `x`,
`√(∑_{i∈S} (∑_{l∈T} x l i)²) ≤ ∑_{l∈T} √(∑_{i∈S} (x l i)²)`.

Induction on `T`; the two-term step is Mathlib's `Real.Lp_add_le` at `p = 2`.  This is
the finite triangle inequality behind the `T → ∞` limiting Minkowski step in
`discrete_young_l1_l2`. -/
private theorem sqrt_sum_sq_sum_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (x : κ → ι → ℝ) :
    Real.sqrt (∑ i ∈ S, (∑ l ∈ T, x l i) ^ 2) ≤
      ∑ l ∈ T, Real.sqrt (∑ i ∈ S, (x l i) ^ 2) := by
  classical
  have hmink : ∀ u v : ι → ℝ, Real.sqrt (∑ i ∈ S, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ S, u i ^ 2) + Real.sqrt (∑ i ∈ S, v i ^ 2) := by
    intro u v
    have h := Real.Lp_add_le S u v (p := 2) (by norm_num)
    rw [show (fun i => |u i + v i| ^ (2 : ℝ)) = fun i => (u i + v i) ^ 2 from
      rpow_two_abs _, rpow_two_abs u, rpow_two_abs v] at h
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact h
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha IH =>
    simp_rw [Finset.sum_insert ha]
    calc Real.sqrt (∑ i ∈ S, (x a i + ∑ l ∈ T, x l i) ^ 2)
        ≤ Real.sqrt (∑ i ∈ S, (x a i) ^ 2)
            + Real.sqrt (∑ i ∈ S, (∑ l ∈ T, x l i) ^ 2) := hmink (x a) _
      _ ≤ Real.sqrt (∑ i ∈ S, (x a i) ^ 2)
            + ∑ l ∈ T, Real.sqrt (∑ i ∈ S, (x l i) ^ 2) := by gcongr

/-! ## Counting-measure reindexing -/

/-- **Translation invariance of counting-measure sums.**
For `f : G → M` into a Hausdorff additive commutative monoid and any shift `l : G`,
`∑' k, f (k - l) = ∑' m, f m`.  The bijection is Mathlib's `Equiv.subRight l`. -/
theorem tsum_comp_sub_right {G M : Type*} [AddCommGroup G] [AddCommMonoid M]
    [TopologicalSpace M] [T2Space M] (f : G → M) (l : G) :
    ∑' k, f (k - l) = ∑' m, f m := by
  simpa using (Equiv.subRight l).tsum_eq f

/-- **Shift invariance of the counting-measure `ℓ²` mass.**
For `a : G → ℝ` and any shift `l : G`, `∑' k, a (k - l) ² = ∑' m, a m ²`. -/
theorem tsum_sq_sub_right {G : Type*} [AddCommGroup G] (a : G → ℝ) (l : G) :
    ∑' k, a (k - l) ^ 2 = ∑' m, a m ^ 2 :=
  tsum_comp_sub_right (fun k => a k ^ 2) l

/-- **Discrete shear bijection.** `σ : (k, l) ↦ (k - l, l)` on `G × G`, with two-sided
inverse `(m, l) ↦ (m + l, l)`.  It is a group automorphism, hence preserves the counting
measure; this is the mechanism behind `tsum_latticeShear`.

Not to be confused with `CylinderFourier.shear` / `CylinderFourier.shearMap`, the
continuous velocity shear on the cylinder phase space. -/
def latticeShearEquiv {G : Type*} [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem latticeShearEquiv_apply {G : Type*} [AddCommGroup G] (p : G × G) :
    latticeShearEquiv p = (p.1 - p.2, p.2) := rfl

@[simp] theorem latticeShearEquiv_symm_apply {G : Type*} [AddCommGroup G] (p : G × G) :
    (latticeShearEquiv (G := G)).symm p = (p.1 + p.2, p.2) := rfl

/-- **Shear reindexing on `[0,∞]`.** For any kernel `Φ : G × G → ℝ≥0∞`,
`∑' p, Φ p = ∑' p, Φ (p.1 + p.2, p.2)`, i.e. `∑_{k,l} Φ(k,l) = ∑_{m,l} Φ(m+l,l)`.
No summability hypothesis is needed: sums on `[0,∞]` are unconditional. -/
theorem tsum_latticeShear {G : Type*} [AddCommGroup G] (Φ : G × G → ℝ≥0∞) :
    ∑' p, Φ p = ∑' p : G × G, Φ (p.1 + p.2, p.2) := by
  rw [← (latticeShearEquiv (G := G)).symm.tsum_eq Φ]
  simp

/-! ## Discrete Young `ℓ¹ ∗ ℓ² → ℓ²` -/

/-- **Discrete Young inequality `ℓ¹ ∗ ℓ² → ℓ²`, sharp constant `1`.**
For nonnegative `c, b : G → ℝ` with `c ∈ ℓ¹` and `b ∈ ℓ²`, the discrete convolution
`(c ∗ b) k = ∑' l, c l · b (k - l)` lies in `ℓ²` and
`‖c ∗ b‖_{ℓ²} ≤ ‖c‖_{ℓ¹} · ‖b‖_{ℓ²}`.

This is the counting-measure statement, *not* the continuous
`Volterra.young_convolution_Lp`.  Route: the finite Minkowski inequality
`sqrt_sum_sq_sum_le` bounds every partial `ℓ²_k`-mass of `∑_{l∈T} c l · b (· - l)` by
`∑_{l∈T} c l · ‖b (· - l)‖_{ℓ²}`; the shift invariance `tsum_sq_sub_right` replaces
`‖b (· - l)‖_{ℓ²}` by `‖b‖_{ℓ²}`, and `∑_{l∈T} c l ≤ ‖c‖_{ℓ¹}`.  Passing `T → ∞` for
each fixed finite `k`-set `S` transfers the bound to the genuine convolution, and
`summable_of_sum_le` / `Real.tsum_le_of_sum_le` assemble `ℓ²`-membership and the final
estimate. -/
theorem discrete_young_l1_l2 {G : Type*} [AddCommGroup G] (c b : G → ℝ)
    (hc0 : ∀ l, 0 ≤ c l) (hb0 : ∀ k, 0 ≤ b k)
    (hc : Summable c) (hb : Summable fun k => b k ^ 2) :
    Summable (fun k => (∑' l, c l * b (k - l)) ^ 2) ∧
      Real.sqrt (∑' k, (∑' l, c l * b (k - l)) ^ 2)
        ≤ (∑' l, c l) * Real.sqrt (∑' k, b k ^ 2) := by
  have hA0 : 0 ≤ ∑' l, c l := tsum_nonneg hc0
  have hBnorm0 : 0 ≤ Real.sqrt (∑' k, b k ^ 2) := Real.sqrt_nonneg _
  have hAB0 : 0 ≤ (∑' l, c l) * Real.sqrt (∑' k, b k ^ 2) := mul_nonneg hA0 hBnorm0
  -- each `b m` is bounded by the `ℓ²` norm of `b`
  have hble : ∀ m, b m ≤ Real.sqrt (∑' k, b k ^ 2) := by
    intro m
    rw [← Real.sqrt_sq (hb0 m)]
    exact Real.sqrt_le_sqrt (hb.le_tsum m (fun j _ => sq_nonneg _))
  -- shift invariance of `ℓ²`-summability
  have hbshift_sum : ∀ l, Summable (fun k => b (k - l) ^ 2) := fun l =>
    hb.comp_injective (Equiv.subRight l).injective
  -- the convolution kernel is `ℓ¹` in `l` for each fixed `k`
  have hFsum : ∀ k, Summable (fun l => c l * b (k - l)) := by
    intro k
    apply Summable.of_nonneg_of_le (fun l => mul_nonneg (hc0 l) (hb0 _))
      (fun l => mul_le_mul_of_nonneg_left (hble (k - l)) (hc0 l))
    exact hc.mul_right _
  -- finite partial bound, uniform in the `l`-support `T`
  have hbound : ∀ S T : Finset G,
      Real.sqrt (∑ k ∈ S, (∑ l ∈ T, c l * b (k - l)) ^ 2)
        ≤ (∑' l, c l) * Real.sqrt (∑' k, b k ^ 2) := by
    intro S T
    calc Real.sqrt (∑ k ∈ S, (∑ l ∈ T, c l * b (k - l)) ^ 2)
        ≤ ∑ l ∈ T, Real.sqrt (∑ k ∈ S, (c l * b (k - l)) ^ 2) :=
          sqrt_sum_sq_sum_le S T (fun l k => c l * b (k - l))
      _ ≤ ∑ l ∈ T, c l * Real.sqrt (∑' k, b k ^ 2) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hXle : ∑ k ∈ S, b (k - l) ^ 2 ≤ ∑' k, b k ^ 2 :=
            calc ∑ k ∈ S, b (k - l) ^ 2
                ≤ ∑' k, b (k - l) ^ 2 :=
                  (hbshift_sum l).sum_le_tsum S (fun k _ => sq_nonneg _)
              _ = ∑' k, b k ^ 2 := tsum_sq_sub_right b l
          have hsplit : Real.sqrt (∑ k ∈ S, (c l * b (k - l)) ^ 2)
              = c l * Real.sqrt (∑ k ∈ S, b (k - l) ^ 2) := by
            rw [show (∑ k ∈ S, (c l * b (k - l)) ^ 2)
                  = c l ^ 2 * ∑ k ∈ S, b (k - l) ^ 2 from by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring),
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc0 l)]
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXle) (hc0 l)
      _ = (∑ l ∈ T, c l) * Real.sqrt (∑' k, b k ^ 2) := by rw [Finset.sum_mul]
      _ ≤ (∑' l, c l) * Real.sqrt (∑' k, b k ^ 2) :=
          mul_le_mul_of_nonneg_right (hc.sum_le_tsum T (fun i _ => hc0 i)) hBnorm0
  -- pass `T → ∞` to reach the genuine convolution, for each fixed finite `k`-set `S`
  have hSsqrt : ∀ S : Finset G,
      Real.sqrt (∑ k ∈ S, (∑' l, c l * b (k - l)) ^ 2)
        ≤ (∑' l, c l) * Real.sqrt (∑' k, b k ^ 2) := by
    intro S
    have htend : Filter.Tendsto
        (fun T : Finset G => Real.sqrt (∑ k ∈ S, (∑ l ∈ T, c l * b (k - l)) ^ 2))
        Filter.atTop
        (nhds (Real.sqrt (∑ k ∈ S, (∑' l, c l * b (k - l)) ^ 2))) := by
      apply (Real.continuous_sqrt.tendsto _).comp
      apply tendsto_finsetSum
      intro k _
      exact Filter.Tendsto.pow (hFsum k).hasSum 2
    exact le_of_tendsto htend (Filter.Eventually.of_forall (fun T => hbound S T))
  -- squared partial bound, then assemble summability + the final estimate
  have hSbound : ∀ S : Finset G,
      ∑ k ∈ S, (∑' l, c l * b (k - l)) ^ 2
        ≤ ((∑' l, c l) * Real.sqrt (∑' k, b k ^ 2)) ^ 2 := by
    intro S
    have hsn : 0 ≤ ∑ k ∈ S, (∑' l, c l * b (k - l)) ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    nlinarith [hSsqrt S, Real.sq_sqrt hsn,
      Real.sqrt_nonneg (∑ k ∈ S, (∑' l, c l * b (k - l)) ^ 2), hAB0]
  refine ⟨summable_of_sum_le (fun k => sq_nonneg _) hSbound, ?_⟩
  have htsum : ∑' k, (∑' l, c l * b (k - l)) ^ 2
      ≤ ((∑' l, c l) * Real.sqrt (∑' k, b k ^ 2)) ^ 2 :=
    Real.tsum_le_of_sum_le (fun k => sq_nonneg _) hSbound
  calc Real.sqrt (∑' k, (∑' l, c l * b (k - l)) ^ 2)
      ≤ Real.sqrt (((∑' l, c l) * Real.sqrt (∑' k, b k ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt htsum
    _ = (∑' l, c l) * Real.sqrt (∑' k, b k ^ 2) := Real.sqrt_sq hAB0

end DiscreteConvolution
