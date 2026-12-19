import LandauDamping.Limit.CauchyRepair.UniqClass

/-!
# The four shape lemmas the uniqueness assembly runs on

Layer H-D's four groups — the `∇_v f⁰` term, the `𝒟ₜ`-of-background term, the top-order transport
term and its lower-moment remainder — differ only in *which* coefficient family is sheared. This
file isolates what they share, so that each group is then two lines of bookkeeping rather than a
re-derivation.

## What is shared

* **One product estimate, at bounded field factors.**
  `sobolevNormQ_shearDot_vector_le_of_field_bounds` is `Limit.shearDot_vector_sobolevNormQ_le`
  (blueprint item 31) with the two field mode sums replaced by upper bounds `A`, `B` and the mixed
  norm `‖u_j‖_{ℓ¹_kL²_η}` traded for `S_{q_0}·‖u_j‖_{H^{q_0}}` through
  `Limit.l1L2Norm_le_sobolevNormQ`. Its right-hand side is therefore
  `(field constant) · ∑_j ‖u_j‖_{H^{q_0}}`, and each group supplies only the two numbers and the
  data sum. **This is the one place `d/2 < q_0` is spent**, and it is spent once.
* **One finite Cauchy–Schwarz on the moment index.** `sum_mul_le_sum_mul_sum` is what turns
  `∑_α ‖h_α‖·D_α` into `‖h‖_{X_low}·∑_α D_α`, i.e. what makes the Grönwall right-hand side
  quadratic.
* **One `t`-domination.** Every group's `t`-factor is a product of `(1+t)` and `(√2⟨t⟩)^{p}` with
  `p ≤ q_0 + 1`, and `one_add_le_one_add_rpow` / `jbr_le_one_add` dominate all of them by
  `(1+t)^{q_0+2}` — the single power the statement of blueprint item 43 displays.
* **Fibrewise measurability of the three brackets.** `Limit.shearDot_vector_sobolevNormQ_le` asks
  for its data fibrewise in `η`, while the solution carries product-measure measurability, so each
  bracket needs its own two-line fibre lemma.

## Interval and regime

`ht : 0 ≤ t` is needed only by the `t`-domination lemmas (`jbr t ≤ 1 + t` is false for `t < 0`);
everything else holds for every real `t`. Every `d ≥ 1`, every `q_0` with `q0Admissible P q0`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D, item 43's four-group sketch): helpers
with no source label — the shared skeleton of groups (i)–(iv).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The finite Cauchy–Schwarz that makes the Grönwall quadratic -/

/-- **A sum of products is at most the product of the sums**, for nonnegative families on a
`Finset`: the diagonal of the double sum is a sub-family of the whole.

This is what turns `∑_α ‖h_α‖·D_α` into `‖h‖_{X_low}·(∑_α D_α)`, hence what makes the pairing bound
quadratic in `‖h‖_{X_low}`. -/
theorem sum_mul_le_sum_mul_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := g) hg hi) (hf i hi)

/-! ## Dominating every `t`-factor by one power of `1 + t` -/

/-- `⟨t⟩ ≤ 1 + t` for `t ≥ 0`: `(1+t)² = 1 + 2t + t² ≥ 1 + t²`. -/
theorem jbr_le_one_add {t : ℝ} (ht : 0 ≤ t) : jbr t ≤ 1 + t := by
  rw [jbr_real]
  have h1 : (0 : ℝ) ≤ 1 + t := by linarith
  have hsq : 1 + t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
  calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt ((1 + t) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 1 + t := Real.sqrt_sq h1

/-- `1 ≤ 1 + t` for `t ≥ 0`. -/
theorem one_le_one_add {t : ℝ} (ht : 0 ≤ t) : (1 : ℝ) ≤ 1 + t := by linarith

/-- `(1+t)^{p} ≤ (1+t)^{p'}` for `p ≤ p'` and `t ≥ 0`. -/
theorem one_add_rpow_le_rpow {t : ℝ} (ht : 0 ≤ t) {p p' : ℝ} (hp : p ≤ p') :
    (1 + t) ^ p ≤ (1 + t) ^ p' :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add ht) hp

/-- `1 ≤ (1+t)^{p}` for `t ≥ 0` and `0 ≤ p`. -/
theorem one_le_one_add_rpow {t : ℝ} (ht : 0 ≤ t) {p : ℝ} (hp : 0 ≤ p) :
    (1 : ℝ) ≤ (1 + t) ^ p := by
  have h := one_add_rpow_le_rpow ht (p := 0) (p' := p) hp
  rwa [Real.rpow_zero] at h

/-- **The single `t`-domination of the packet**: for `0 ≤ t`, `0 ≤ p` and `p + 1 ≤ r`,

    (√2·⟨t⟩)^{p} ≤ (√2)^{p}·(1+t)^{r} ,

so every `t`-factor produced by items 25, 31 and `sobolevNormQ_dtMoment_le` is dominated by the
single power `(1+t)^{q_0+2}` that blueprint item 43 displays. -/
theorem sqrt_two_jbr_rpow_le {t : ℝ} (ht : 0 ≤ t) {p r : ℝ} (hp : 0 ≤ p) (hpr : p ≤ r) :
    (Real.sqrt 2 * jbr t) ^ p ≤ Real.sqrt 2 ^ p * (1 + t) ^ r := by
  have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hjbr : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  rw [Real.mul_rpow hs2 hjbr]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs2 p)
  calc jbr t ^ p ≤ (1 + t) ^ p :=
        Real.rpow_le_rpow hjbr (jbr_le_one_add ht) hp
    _ ≤ (1 + t) ^ r := one_add_rpow_le_rpow ht hpr

/-! ## Fibrewise measurability of the three brackets -/

/-- The streaming symbol is measurable in the velocity frequency at a frozen lattice point. -/
theorem measurable_dtSymbol_fibre (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    Measurable fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.dtSymbol t k η j := by
  have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      Nonlinear.dtSymbol t k η j := by
    simp only [Nonlinear.dtSymbol_apply]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        (continuous_id.sub continuous_const)))
  exact hcont.measurable

/-- The coordinate symbol `iη_j` is measurable in the velocity frequency. -/
theorem measurable_gradVSymbol_fibre (j : Fin d) :
    Measurable fun η : EuclideanSpace ℝ (Fin d) => Complex.I * ((η j : ℝ) : ℂ) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).measurable

/-- `𝒟ₜ·g`'s fibres are a.e.-strongly measurable when `g`'s are. -/
theorem aestronglyMeasurable_dtMul_fibre (t : ℝ) (g : MixedCoeffField d d) (j : Fin d)
    (k : LatticeVec d)
    (hg : AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (dtMul t g j k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h : dtMul t g j k
      = fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.dtSymbol t k η j * g k η := by
    funext η
    rw [dtMul_apply]
  rw [h]
  exact (measurable_dtSymbol_fibre t k j).aestronglyMeasurable.mul hg

/-- `(𝒟ₜc)_α`'s fibres are a.e.-strongly measurable when `c`'s are. -/
theorem aestronglyMeasurable_dtMoment_fibre (t : ℝ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d)
    (hα : AEStronglyMeasurable (c α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hβ : AEStronglyMeasurable (c (α - Pi.single j 1) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (dtMoment t c α j k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h : dtMoment t c α j k
      = fun η : EuclideanSpace ℝ (Fin d) =>
          Nonlinear.dtSymbol t k η j * c α k η
            + ((α j : ℕ) : ℂ) * c (α - Pi.single j 1) k η := by
    funext η
    rw [dtMoment_apply]
  rw [h]
  exact ((measurable_dtSymbol_fibre t k j).aestronglyMeasurable.mul hα).add
    (aestronglyMeasurable_const.mul hβ)

/-- `(∇_v f⁰)_α`'s fibres are a.e.-strongly measurable when `f⁰`'s are. -/
theorem aestronglyMeasurable_gradVCoeff_fibre
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d)
    (hα : AEStronglyMeasurable (f0 α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hβ : AEStronglyMeasurable (f0 (α - Pi.single j 1) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (gradVCoeff f0 α j k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h : gradVCoeff f0 α j k
      = fun η : EuclideanSpace ℝ (Fin d) =>
          Complex.I * ((η j : ℝ) : ℂ) * f0 α k η
            + ((α j : ℕ) : ℂ) * f0 (α - Pi.single j 1) k η := by
    funext η
    rw [gradVCoeff_apply]
  rw [h]
  exact ((measurable_gradVSymbol_fibre j).aestronglyMeasurable.mul hα).add
    (aestronglyMeasurable_const.mul hβ)

/-! ## A shear product, measurable against the product measure

This is where `MATH-coeffmeasure-fibrewise`'s bridge is spent. Every shear product is built from
fibrewise data and `Limit.aestronglyMeasurable_shearDot` is fibrewise, while the pairing side
(`abs_re_coeffPairing_le`, `memLp_coeffMeasure_of_tsum_lintegral_lt_top`) needs the
`coeffMeasure d d`-level form. -/

/-- **A shear product is a.e.-strongly measurable against `coeffMeasure d d`.**

`Limit.aestronglyMeasurable_shearDot` gives the fibre at every `k`;
`CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice` glues the fibres, which is
legitimate because the lattice factor of `CoeffIndex d d` is countable and discrete. `hsum` is the
same fibrewise summability the product estimate needs and is what makes the shear equal to what it
is written as.

Faithfulness: exact (helper; no source label). Register entry `MATH-coeffmeasure-fibrewise`, whose
bridge this consumes. -/
theorem aestronglyMeasurable_shearDot_coeffMeasure (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d)
    (hu : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsum : ShearSummable t E u) :
    AEStronglyMeasurable (mixedCoeffUncurry (shearDot t E u)) (coeffMeasure d d) :=
  aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
    aestronglyMeasurable_shearDot t E u hu k
      (Filter.Eventually.of_forall fun η => hsum.summable_shearTerm k η)

/-! ## A scalar multiple of a coefficient field -/

/-- **A natural-number multiple costs nothing**: `sobolevNormQ_symbol_mul_le` at `n = 0`, packaged
because the lower-moment remainder of the moment split is exactly of this shape. -/
theorem sobolevNormQ_natCast_mul_le (q : ℝ) (c : ℕ) (g : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry g) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (fun k η => ((c : ℕ) : ℂ) * g k η)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (fun k η => ((c : ℕ) : ℂ) * g k η))
          ≤ (c : ℝ) * sobolevNormQ q (mixedCoeffUncurry g) := by
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((c : ℕ) : ℂ)‖ ≤ (c : ℝ) * mixedBracket k η ^ (0 : ℝ) := by
    intro k η
    rw [Real.rpow_zero, mul_one, Complex.norm_natCast]
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := 0)
    (Nat.cast_nonneg c : (0 : ℝ) ≤ (c : ℝ)) (fun _ _ => ((c : ℕ) : ℂ)) hdom g (by rwa [add_zero])
  rw [add_zero] at h
  exact h

/-- **The streaming multiplier costs one order, at the `dtMul` spelling.** The finiteness clause of
`sobolevNormQ_symbol_mul_le` at `n = 1`, `C = 1 + |t|`, packaged for `Limit.dtMul` so that the
top-order transport shear's data factor can be shown finite without unfolding. -/
theorem weightedCoeffSq_dtMul_ne_top (q t : ℝ) (g : MixedCoeffField d d) (j : Fin d)
    (hfin : weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry g) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (dtMul t g j)) ≠ ⊤ := by
  have hfun : dtMul t g j
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          Nonlinear.dtSymbol t k η j * g k η := by
    funext k η
    rw [dtMul_apply]
  have hdtdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η ^ (1 : ℝ) := by
    intro k η
    rw [Real.rpow_one]
    exact norm_dtSymbol_le t k η j
  rw [hfun]
  exact (sobolevNormQ_symbol_mul_le (q := q) (n := 1) (by positivity : (0 : ℝ) ≤ 1 + |t|)
    (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
      Nonlinear.dtSymbol t k η j) hdtdom g hfin).1

/-! ## The product estimate at bounded field factors -/

/-- **Blueprint item 31, with the field factors already bounded and the mixed norm already
traded.** For a lattice field whose two mode sums are bounded by `A` and `B`,

    ‖⟨∇⟩^{q_0}(Φ·u)‖_{L²}
      ≤ 2^{q_0}·(A + (√2⟨t⟩)^{q_0}·B·S_{q_0})·∑_j ‖u_j‖_{H^{q_0}} ,

with `S_{q_0} = latticeBracketConst d q_0` the constant of the `ℓ¹_kL²_η ← H^{q_0}` comparison.

This is the shape all four groups of blueprint item 43 consume: the field factor is a single number
depending only on `(t, A, B)` and the data factor is the plain `Fin d`-sum of Sobolev norms.
`Limit.l1L2Norm_le_sobolevNormQ` at `p := q_0` is what trades the mixed norm, and it is the one
place `d/2 < q_0` is spent.

Regime: every `d ≥ 1`, every `q_0` with `q0Admissible P q0`, every real `t` (`ht` is inherited from
item 31 and unused there too).

Faithfulness: exact (item 31 composed with the landed mixed-norm comparison). -/
theorem sobolevNormQ_shearDot_vector_le_of_field_bounds (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d, Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hu : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hufin : ∀ j : Fin d, weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u j)) ≠ ⊤)
    (hsum : ShearSummable t E u)
    {A B : ℝ} (hB0 : 0 ≤ B)
    (hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A)
    (hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B) :
    sobolevNormQ q0 (mixedCoeffUncurry (shearDot t E u))
      ≤ peetreConst q0 * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * ∑ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (u j)) := by
  classical
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdq0 : (d : ℝ) < q0 := hq0.lt_of_dim
  have hdhalf : (d : ℝ) / 2 < q0 := by linarith
  have hZ0 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ q0 :=
    Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) q0
  have hlbc0 : (0 : ℝ) ≤ latticeBracketConst d q0 := (latticeBracketConst_pos hdhalf).le
  have hpe : (0 : ℝ) ≤ peetreConst q0 := peetreConst_nonneg q0
  refine le_trans (shearDot_vector_sobolevNormQ_le P hq0 ht E u hE1 hE2 hu hufin hsum) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hn0 : (0 : ℝ) ≤ sobolevNormQ q0 (mixedCoeffUncurry (u j)) := sobolevNormQ_nonneg _ _
  have hL0 : (0 : ℝ) ≤ (l1L2Norm (u j)).toReal := ENNReal.toReal_nonneg
  have hL : (l1L2Norm (u j)).toReal
      ≤ latticeBracketConst d q0 * sobolevNormQ q0 (mixedCoeffUncurry (u j)) :=
    l1L2Norm_le_sobolevNormQ hdhalf (u j) (hufin j)
  have hZB0 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ q0 * B := mul_nonneg hZ0 hB0
  have t1 : (∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
      ≤ A * sobolevNormQ q0 (mixedCoeffUncurry (u j)) :=
    mul_le_mul_of_nonneg_right (hA j) hn0
  have t2 : (Real.sqrt 2 * jbr t) ^ q0
        * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
        * (l1L2Norm (u j)).toReal
      ≤ (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0
          * sobolevNormQ q0 (mixedCoeffUncurry (u j)) := by
    calc (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
          * (l1L2Norm (u j)).toReal
        ≤ (Real.sqrt 2 * jbr t) ^ q0 * B * (l1L2Norm (u j)).toReal :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB j) hZ0) hL0
      _ ≤ (Real.sqrt 2 * jbr t) ^ q0 * B
            * (latticeBracketConst d q0 * sobolevNormQ q0 (mixedCoeffUncurry (u j))) :=
          mul_le_mul_of_nonneg_left hL hZB0
      _ = (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0
            * sobolevNormQ q0 (mixedCoeffUncurry (u j)) := by ring
  have hinner : (∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
        + (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
          * (l1L2Norm (u j)).toReal
      ≤ (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * sobolevNormQ q0 (mixedCoeffUncurry (u j)) := by
    have hexp : (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * sobolevNormQ q0 (mixedCoeffUncurry (u j))
        = A * sobolevNormQ q0 (mixedCoeffUncurry (u j))
          + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0
            * sobolevNormQ q0 (mixedCoeffUncurry (u j)) := by ring
    rw [hexp]
    exact add_le_add t1 t2
  calc peetreConst q0
        * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry (u j))
          + (Real.sqrt 2 * jbr t) ^ q0
            * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
            * (l1L2Norm (u j)).toReal)
      ≤ peetreConst q0
          * ((A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
              * sobolevNormQ q0 (mixedCoeffUncurry (u j))) :=
        mul_le_mul_of_nonneg_left hinner hpe
    _ = peetreConst q0 * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * sobolevNormQ q0 (mixedCoeffUncurry (u j)) := by ring

end

end Limit

end LandauDamping
