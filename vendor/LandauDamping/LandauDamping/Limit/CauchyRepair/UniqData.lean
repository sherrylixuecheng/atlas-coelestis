import LandauDamping.Limit.CauchyRepair.UniqDerived

/-!
# What the uniqueness class hands the assembly

`Limit.UnregClass` carries size, regularity and symmetry data at **one** Sobolev order
(`q_0 + 1`) about **one** solution. The assembly of `thm:P15a-uniqueness` consumes something else:
order-`q_0` data about the *difference* of two solutions, mode-sum bounds on the *fields* those
solutions generate, and bounds on the three *brackets* (`∇_v f⁰`, `𝒟ₜ`, and the lower-moment
remainder) applied to them. This file performs that translation, once.

## The four groups of translation

* **Fibres.** Every landed product estimate wants its data fibrewise in `η`
  (`AEStronglyMeasurable (u j k) volume`), while a solution carries the `coeffMeasure`-level form.
  `AnalysisBase`'s `CylinderFourier.aestronglyMeasurable_slice_of_coeffMeasure` slices it, exactly
  (not merely a.e. in `k`) because counting measure has no nonempty null set.
* **Orders.** The class asserts finiteness and size only at `q_0 + 1`; `CauchyRepair/Order.lean`
  descends both to `q_0`.
* **Differences.** `CauchyRepair/DiffFamily.lean`'s four closure lemmas turn the two solutions'
  regularity into the difference family's, which is what makes the *field* factor of the estimate
  `O(‖h‖_{X_low})` rather than `O(M)` — the whole reason the Grönwall is quadratic.
* **Brackets.** `sobolevNormQ_gradVCoeff_le`, `sobolevNormQ_dtMoment_le` and
  `sobolevNormQ_natCast_mul_le` price the three brackets; summed over `|α| ≤ ⌊m⌋` and over `j` they
  give the three data-factor bounds `uniqMomentCount d P · M`, `(1+t)·uniqMomentCount d P · M` and
  `uniqMomentCount d P · ‖h‖_{X_low}`.

`uniqMomentCount` is deliberately crude — `#{α}·d·(1+⌊m⌋)` — because nothing downstream is sharp in
it and a sharp count would have to distinguish `∑_α ∑_j 1` from `∑_α ∑_j α_j`.

## Interval and regime

Size statements are asserted on the horizon `Set.Icc 0 T`; regularity statements at every real `t`.
Every `d ≥ 1`, every `q_0` with `q0Admissible P q0`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D, items 40–43): helpers with no source
label of their own; item 40 (`isVelocityMomentFamily_sub`) is the landed one they build on.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The crude moment count -/

/-- **The crude multi-index count** `#{α : |α| ≤ ⌊m⌋}·d·(1 + ⌊m⌋)` that every data-factor bound of
Layer H-D carries: one factor for the `α`-sum, one for the `Fin d`-sum, and `1 + ⌊m⌋` for the
two-term price of a bracket (`‖c_α‖ + α_j‖c_{α−e_j}‖` with `α_j ≤ ⌊m⌋`).

Deliberately crude: nothing downstream is sharp in it, and it appears in no source constant. -/
def uniqMomentCount (d : ℕ) (P : LDParameters d) : ℝ :=
  ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * (d : ℝ) * (1 + (Nat.floor P.m : ℝ))

theorem uniqMomentCount_nonneg (d : ℕ) (P : LDParameters d) : 0 ≤ uniqMomentCount d P := by
  have h1 : (0 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h3 : (0 : ℝ) ≤ 1 + (Nat.floor P.m : ℝ) := by positivity
  rw [uniqMomentCount]
  positivity

/-- `|α − e_j| ≤ |α|`: truncated `ℕ` subtraction keeps a multi-index inside `multiIndexLeDeg`, so
every lower-moment remainder is indexed inside the `X_low` sum. -/
theorem mem_multiIndexLeDeg_sub_single {q : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d q) (j : Fin d) :
    α - Pi.single j 1 ∈ multiIndexLeDeg d q := by
  rw [mem_multiIndexLeDeg] at hα ⊢
  exact le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hα

/-! ## Fibres of a solution -/

/-- Every velocity fibre of every moment of a solution is a.e.-strongly measurable. The
`coeffMeasure`-level `UnregProfileSolution.hmeas`, sliced. -/
theorem UnregProfileSolution.measFibre {P : LDParameters d} {W : LatticeVec d → ℂ}
    (U : UnregProfileSolution P W) (t : ℝ) (α : Fin d → ℕ) (k : LatticeVec d) :
    AEStronglyMeasurable (U.a t α k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_slice_of_coeffMeasure (U.hmeas t α) k

/-! ## The class at order `q_0` -/

namespace UnregClass

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U : UnregProfileSolution P W}

/-! ### The descent from the enlarged order `σ_𝒰`

The class carries its three *order-dependent* fields `hL2`/`hfin`/`hbound` at the enlarged internal
threshold `Limit.uniqSigma q0 d = 2q_0 + 2d + 3` — `hL2` at `pmidOf σ_𝒰 d = 2q_0 + 3d + 4` — which
is what `Limit.cancelLicense_of_envBound` needs and is priced by `DEBT-R9-class-order-enlargement`;
and `hf0fin`/`hf0bound` at the intermediate order `p_mid = q_0 + d + 1` (`eq:P15-pmid`). Every
lower order the assembly reads — `p_mid`, the `q_0 + 1` the streaming bracket spends, and the `q_0`
the estimates consume — is *derived*, through `Limit.pmidOf_le_pmidOf_uniqSigma` and
`CauchyRepair/Order.lean`'s two monotonicity lemmas. `hL2` descends the same way (the weight
*increases* with the order, so the high-order form is the strong one) but `hS3` does **not**, which
is why the class carries `hS3` and `hS3mid` separately (`DEBT-P19-mid-order-class`).

The three `_of_le` lemmas below are the descent, once; everything after them is an instance. -/

/-- **The class's `L²` datum at any Sobolev order at or below the enlarged data order.**

`sobolevGevreyWeight` increases with its Sobolev order (`sobolevGevreyWeight_mono_sigma`), so the
high-order integrand dominates the low-order one pointwise and `Integrable.mono'` applies. This is
why the class carries `hL2` at the *top* of the range it needs and not at the bottom. -/
theorem hL2_of_le (CU : UnregClass P W q0 T M C_W gamma N U) {r : ℝ}
    (hr : r ≤ pmidOf (uniqSigma q0 d) d) (t : ℝ) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2) := by
  intro α hα
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((measurable_sobolevGevreyWeight r 0 0 k).aestronglyMeasurable.mul
      (U.measFibre t α k).norm).pow 2)
  refine Integrable.mono' (CU.hL2 t k α hα) hmeas ?_
  filter_upwards with ξ
  have h0 : (0 : ℝ) ≤ sobolevGevreyWeight r 0 0 k ξ := (sobolevGevreyWeight_pos r 0 0 k ξ).le
  have hn : (0 : ℝ) ≤ ‖U.a t α k ξ‖ := norm_nonneg _
  have hL : (0 : ℝ) ≤ sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖ := mul_nonneg h0 hn
  have hw : sobolevGevreyWeight r 0 0 k ξ
      ≤ sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ :=
    sobolevGevreyWeight_mono_sigma hr 0 0 k ξ
  have hstep : sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖
      ≤ sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ * ‖U.a t α k ξ‖ :=
    mul_le_mul_of_nonneg_right hw hn
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hL]
  nlinarith [hL, hstep]

/-- **The class's finiteness datum at any Sobolev order at or below the enlarged data order.** -/
theorem hfin_of_le (CU : UnregClass P W q0 T M C_W gamma N U) {r : ℝ}
    (hr : r ≤ pmidOf (uniqSigma q0 d) d) (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  fun α hα => weightedCoeffSq_ne_top_of_exponent_le hr _ (CU.hfin t α hα)

/-- **The class's size datum at any Sobolev order at or below the enlarged data order.** -/
theorem hbound_of_le (CU : UnregClass P W q0 T M C_W gamma N U) {r : ℝ}
    (hr : r ≤ pmidOf (uniqSigma q0 d) d) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P r (fun α => mixedCoeffUncurry (U.a t α)) ≤ M := by
  intro t ht
  exact le_trans (xlowNorm_mono_exponent P hr _ (CU.hfin t)) (CU.hbound t ht)

/-- `p_mid ≤ pmidOf σ_𝒰 d`, the descent step every `_mid` projection below runs on. -/
theorem pmid_le (CU : UnregClass P W q0 T M C_W gamma N U) :
    pmidOf q0 d ≤ pmidOf (uniqSigma q0 d) d :=
  pmidOf_le_pmidOf_uniqSigma CU.hq0.pos.le d

/-- Fibrewise weighted `L²` integrability of every moment at the intermediate weight `p_mid` — the
shape the landed commutator group reads, and what the class's `hL2` field said before the
enlargement. -/
theorem hL2mid (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2) :=
  CU.hL2_of_le CU.pmid_le t k

/-- Finiteness of the weighted coefficient square at the intermediate order `p_mid`. -/
theorem hfinMid (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le CU.pmid_le t

/-- The `X_mid` size bound at the intermediate order `p_mid`. -/
theorem hboundMid (CU : UnregClass P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xmidNorm P q0 (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le CU.pmid_le

/-- Finiteness of the weighted coefficient square one order above `q_0`. -/
theorem hfin1 (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le (le_trans (q0_add_one_le_pmidOf q0 d) CU.pmid_le) t

/-- The size bound one order above `q_0`. -/
theorem hbound1 (CU : UnregClass P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le (le_trans (q0_add_one_le_pmidOf q0 d) CU.pmid_le)

/-- Finiteness for the equilibrium datum one order above `q_0`. -/
theorem hf0fin1 (CU : UnregClass P W q0 T M C_W gamma N U) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (U.f0 α)) ≠ ⊤ :=
  fun α hα =>
    weightedCoeffSq_ne_top_of_exponent_le (q0_add_one_le_pmidOf q0 d) _ (CU.hf0fin α hα)

/-- The equilibrium datum's size one order above `q_0`. -/
theorem hf0bound1 (CU : UnregClass P W q0 T M C_W gamma N U) :
    xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (U.f0 α)) ≤ M :=
  le_trans (xlowNorm_mono_exponent P (q0_add_one_le_pmidOf q0 d) _ CU.hf0fin) CU.hf0bound

/-- **Fibrewise weighted `L²` integrability at the estimates' weight `q_0`.** -/
theorem hL2low (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2) :=
  CU.hL2_of_le (le_trans (q0_lt_pmidOf q0 d).le CU.pmid_le) t k

/-- Finiteness of the weighted coefficient square at the estimates' order `q_0`. -/
theorem hfin0 (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le (le_trans (q0_lt_pmidOf q0 d).le CU.pmid_le) t

/-- The size bound at the estimates' order `q_0`. -/
theorem hbound0 (CU : UnregClass P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P q0 (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le (le_trans (q0_lt_pmidOf q0 d).le CU.pmid_le)

/-- **The class's three order-dependent fields, at the enlarged threshold `σ_𝒰` itself** — the
form `Limit.cancelLicense_of_envBound` reads through the pointwise envelope. -/
theorem hfinSigma (CU : UnregClass P W q0 T M C_W gamma N U) (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (uniqSigma q0 d)) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le (uniqSigma_le_pmidOf_uniqSigma q0 d) t

/-- The size bound at the enlarged threshold `σ_𝒰` itself. -/
theorem hboundSigma (CU : UnregClass P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P (uniqSigma q0 d) (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le (uniqSigma_le_pmidOf_uniqSigma q0 d)

/-- Finiteness for the equilibrium datum at order `q_0`. -/
theorem hf0fin0 (CU : UnregClass P W q0 T M C_W gamma N U) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (U.f0 α)) ≠ ⊤ :=
  fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (CU.hf0fin1 α hα)

/-- The equilibrium datum's size at order `q_0`. -/
theorem hf0bound0 (CU : UnregClass P W q0 T M C_W gamma N U) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (U.f0 α)) ≤ M :=
  le_trans (xlowNorm_mono_exponent P (by linarith) _ CU.hf0fin1) CU.hf0bound1

/-- Fibrewise measurability of the equilibrium datum. -/
theorem hf0measFibre (CU : UnregClass P W q0 T M C_W gamma N U) (α : Fin d → ℕ)
    (k : LatticeVec d) :
    AEStronglyMeasurable (U.f0 α k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_slice_of_coeffMeasure (CU.hf0meas α) k

/-- `d/2 < q_0`, the one inequality the mixed-norm comparison needs. -/
theorem dim_half_lt (CU : UnregClass P W q0 T M C_W gamma N U) : (d : ℝ) / 2 < q0 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have := CU.hq0.lt_of_dim
  linarith

/-- `0 ≤ M`: the class's own size bound at `t = 0` forces it, `xlowNorm` being a sum of norms.
Recorded because every domination step below multiplies by `M`. -/
theorem M_nonneg (CU : UnregClass P W q0 T M C_W gamma N U) (hT : 0 ≤ T) : 0 ≤ M :=
  le_trans (xmidNorm_nonneg P (uniqSigma q0 d) _) (CU.hbound 0 ⟨le_rfl, hT⟩)

end UnregClass

/-! ## The difference family's four data -/

section Difference

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-- The difference of two solutions' moment families names the velocity moments **on the retained
range** `|α| ≤ ⌊m⌋` (blueprint item 40; no differentiation licence).

⚠ **Renamed and weakened on 2026-09-06** from `diff_isVelocityMomentFamily`, whose conclusion was
the full-range `IsVelocityMomentFamily`. `UnregClass.hareg` is now `C^{⌊m⌋+2}` rather than `C^∞`
(`MATH-R9-limit-class-membership` item (b1)), and `CoordSobolev.iteratedCoordDerivX` is total, so
`∂^α(f − g) = ∂^α f − ∂^α g` is available exactly on the retained range. That is all the
estimates read: every consumer of this fact reaches it through `Limit.bareField_modeSums`, whose
own trace step (`FieldTrace.fiber_sup_le_moment_sum_on`) is quantified over
`multiIndexLeDeg d ⌊m⌋`.

Faithfulness: exact (helper; no source label). -/
theorem diff_isVelocityMomentFamilyOn (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (U.a t - U'.a t) :=
  isVelocityMomentFamilyOn_sub_of_le (isVelocityMomentFamilyOn_of_full _ (U.hvel t))
    (isVelocityMomentFamilyOn_of_full _ (U'.hvel t)) (CU.hareg t) (CU'.hareg t) (by omega)

/-- The difference family's fibre bundle, at the weight `q_0`. -/
theorem diff_S3RegX (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) (k : LatticeVec d) :
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * (U.a t - U'.a t) 0 k (xToEuclidean ζ)) := by
  have hfun : (fun ζ : X d =>
        ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
          * (U.a t - U'.a t) 0 k (xToEuclidean ζ))
      = fun ζ : X d =>
          (((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
              * U.a t 0 k (xToEuclidean ζ))
            - (((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
              * U'.a t 0 k (xToEuclidean ζ)) := by
    funext ζ
    simp only [Pi.sub_apply]
    ring
  rw [hfun]
  exact S3RegX_sub (Nat.floor P.m) (CU.hS3 t k) (CU'.hS3 t k)

/-- The difference family's fibrewise weighted `L²` integrability, at the weight `q_0`. -/
theorem diff_integrable (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖(U.a t - U'.a t) α k ξ‖) ^ 2) := by
  intro α hα
  exact integrable_weight_norm_sq_sub (sobolevGevreyWeight q0 0 0)
    (fun k' => measurable_sobolevGevreyWeight q0 0 0 k') (U.a t α) (U'.a t α) k
    (U.measFibre t α k) (U'.measFibre t α k) (CU.hL2low t k α hα) (CU'.hL2low t k α hα)

/-- Product-measure measurability of the difference family. -/
theorem diff_meas (t : ℝ) (α : Fin d → ℕ) (U U' : UnregProfileSolution P W) :
    AEStronglyMeasurable (mixedCoeffUncurry ((U.a t - U'.a t) α)) (coeffMeasure d d) := by
  have h : mixedCoeffUncurry ((U.a t - U'.a t) α)
      = mixedCoeffUncurry (U.a t α) - mixedCoeffUncurry (U'.a t α) := by
    funext p
    rfl
  rw [h]
  exact (U.hmeas t α).sub (U'.hmeas t α)

/-- Fibrewise measurability of the difference family. -/
theorem diff_measFibre (t : ℝ) (α : Fin d → ℕ) (k : LatticeVec d)
    (U U' : UnregProfileSolution P W) :
    AEStronglyMeasurable ((U.a t - U'.a t) α k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_slice_of_coeffMeasure (diff_meas t α U U') k

/-- Finiteness of the difference family's weighted coefficient square, at the class's order. -/
theorem diff_fin1 (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry ((U.a t - U'.a t) α)) ≠ ⊤ := by
  intro α hα
  exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight (q0 + 1))
    (U.hmeas t α) (U'.hmeas t α) (CU.hfin1 t α hα) (CU'.hfin1 t α hα)

/-- Finiteness of the difference family's weighted coefficient square, at the estimates' order. -/
theorem diff_fin0 (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (t : ℝ) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry ((U.a t - U'.a t) α)) ≠ ⊤ :=
  fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (diff_fin1 CU CU' t α hα)

end Difference

/-! ## The field mode sums

`bareFieldCoeff_l1_le_xlowNorm` and `bareFieldCoeff_l2_weighted_le_xlowNorm` (blueprint items
20–21) at the two families the assembly needs, and the `⟨ℓ⟩^{q_0+1}`-weighted sum the commutator
estimate needs. All three are stated per component `j`, which is exactly the per-slot shape
`shearDot_vector_sobolevNormQ_le` asks for. -/

section ModeSums

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 C_W gamma : ℝ}

/-- **Blueprint items 20 and 21 at once**, for any family carrying the four order-`q_0` data.

⚠ **`hvel` was widened on 2026-09-06** from `IsVelocityMomentFamily` to
`IsVelocityMomentFamilyOn (multiIndexLeDeg d ⌊P.m⌋)`, the only range the underlying trace step
reads (`MATH-R9-limit-class-membership` item (b1)); a caller holding the full predicate supplies
`Limit.isVelocityMomentFamilyOn_of_full _ h`. -/
theorem bareField_modeSums (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) {q0 : ℝ}
    (hq0 : q0Admissible P q0) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight q0 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (t : ℝ) (j : Fin d) :
    (Summable fun l : LatticeVec d => ‖bareFieldCoeff W (a 0) t l j‖)
      ∧ (∑' l : LatticeVec d, ‖bareFieldCoeff W (a 0) t l j‖)
          ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry (a α))
      ∧ (Summable fun l : LatticeVec d =>
          (latticeBracket l ^ q0 * ‖bareFieldCoeff W (a 0) t l j‖) ^ 2)
      ∧ Real.sqrt (∑' l : LatticeVec d,
            (latticeBracket l ^ q0 * ‖bareFieldCoeff W (a 0) t l j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) := by
  obtain ⟨h1, h2⟩ := bareFieldCoeff_l1_le_xlowNorm P hq hq0 hCW hgam W hW a hvel hreg hL2 hfin t j
  obtain ⟨h3, h4⟩ :=
    bareFieldCoeff_l2_weighted_le_xlowNorm P hq hq0 hCW hgam W hW a hvel hreg hL2 hfin t j
  exact ⟨h1, h2, h3, h4⟩

end ModeSums

/-! ## The three bracket data sums -/

section DataSums

variable {P : LDParameters d} {q0 M : ℝ}

/-- **Group (i)'s data factor.** The `∇_v f⁰` bracket, summed over the moment index and the
components:

    ∑_{|α| ≤ ⌊m⌋} ∑_j ‖(∇_v f̂⁰)_α^j‖_{H^{q_0}} ≤ #{α}·d·(1+⌊m⌋)·M .

`sobolevNormQ_gradVCoeff_le` termwise, `α_j ≤ ⌊m⌋` for `|α| ≤ ⌊m⌋`, and the size bound at order
`q_0 + 1` on the datum. -/
theorem sum_sobolevNormQ_gradVCoeff_le (P : LDParameters d) {q0 M : ℝ}
    (f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure d d))
    (hfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hbound : xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (f0 α)) ≤ M)
    (hM0 : 0 ≤ M) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (gradVCoeff f0 α j))
      ≤ uniqMomentCount d P * M := by
  classical
  have hfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (f0 α)) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (hfin1 α hα)
  have hle1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ (q0 + 1) (mixedCoeffUncurry (f0 α)) ≤ M := by
    intro α hα
    refine le_trans ?_ hbound
    rw [xlowNorm_def]
    exact Finset.single_le_sum
      (f := fun β => sobolevNormQ (q0 + 1) (mixedCoeffUncurry (f0 β)))
      (fun β _ => sobolevNormQ_nonneg _ _) hα
  have hle0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (f0 α)) ≤ M := by
    intro α hα
    exact le_trans (sobolevNormQ_mono_exponent (by linarith) _ (hfin1 α hα)) (hle1 α hα)
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      sobolevNormQ q0 (mixedCoeffUncurry (gradVCoeff f0 α j))
        ≤ (1 + (Nat.floor P.m : ℝ)) * M := by
    intro α hα j
    have hsub : α - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg] at hα ⊢
      exact le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hα
    have hαj : (α j : ℝ) ≤ (Nat.floor P.m : ℝ) := by
      have h1 : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (f := fun i => α i) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ∑ i, α i ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp hα
      exact_mod_cast le_trans h1 h2
    have hb := sobolevNormQ_gradVCoeff_le q0 f0 α j (hmeas α) (hmeas _)
      (hfin1 α hα) (hfin0 _ hsub)
    refine le_trans hb.2 ?_
    have hA := hle1 α hα
    have hB := hle0 _ hsub
    have hB0 : (0 : ℝ) ≤ sobolevNormQ q0 (mixedCoeffUncurry (f0 (α - Pi.single j 1))) :=
      sobolevNormQ_nonneg _ _
    have hαj0 : (0 : ℝ) ≤ (α j : ℝ) := Nat.cast_nonneg _
    nlinarith [hA, hB, hB0, hαj0, hαj]
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
          sobolevNormQ q0 (mixedCoeffUncurry (gradVCoeff f0 α j))
      ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ _j : Fin d,
          (1 + (Nat.floor P.m : ℝ)) * M :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun j _ => hterm α hα j
    _ = uniqMomentCount d P * M := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, uniqMomentCount]
        ring

/-- **Group (ii)'s data factor.** The streaming bracket, summed over the moment index and the
components:

    ∑_{|α| ≤ ⌊m⌋} ∑_j ‖(𝒟ₜc)_α^j‖_{H^{q_0}} ≤ (1+t)·#{α}·d·(1+⌊m⌋)·M .

`sobolevNormQ_dtMoment_le` termwise. The extra `(1+t)` is finding **M1**: the streaming symbol is
`i(η − t·k)`, so its multiplier bound grows linearly in `t`, which the source's `|p(ξ)| ≤ ⟨ξ⟩`
drops. This is the one factor of `(1+t)` that group (ii) contributes to the displayed
`(1+t)^{q_0+2}`. -/
theorem sum_sobolevNormQ_dtMoment_le (P : LDParameters d) {q0 M t : ℝ} (ht : 0 ≤ t)
    (c : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (c α)) (coeffMeasure d d))
    (hfin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (c α)) ≠ ⊤)
    (hbound : xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (c α)) ≤ M)
    (hM0 : 0 ≤ M) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (dtMoment t c α j))
      ≤ (1 + t) * uniqMomentCount d P * M := by
  classical
  have hfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (c α)) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (hfin1 α hα)
  have hle1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ (q0 + 1) (mixedCoeffUncurry (c α)) ≤ M := by
    intro α hα
    refine le_trans ?_ hbound
    rw [xlowNorm_def]
    exact Finset.single_le_sum
      (f := fun β => sobolevNormQ (q0 + 1) (mixedCoeffUncurry (c β)))
      (fun β _ => sobolevNormQ_nonneg _ _) hα
  have hle0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (c α)) ≤ M := by
    intro α hα
    exact le_trans (sobolevNormQ_mono_exponent (by linarith) _ (hfin1 α hα)) (hle1 α hα)
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      sobolevNormQ q0 (mixedCoeffUncurry (dtMoment t c α j))
        ≤ (1 + t) * ((1 + (Nat.floor P.m : ℝ)) * M) := by
    intro α hα j
    have hsub : α - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg] at hα ⊢
      exact le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hα
    have hαj : (α j : ℝ) ≤ (Nat.floor P.m : ℝ) := by
      have h1 : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (f := fun i => α i) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ∑ i, α i ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp hα
      exact_mod_cast le_trans h1 h2
    have hb := sobolevNormQ_dtMoment_le q0 t c α j (hmeas α) (hmeas _)
      (hfin1 α hα) (hfin0 _ hsub)
    refine le_trans hb.2 ?_
    have habs : |t| = t := abs_of_nonneg ht
    rw [habs]
    have hA := hle1 α hα
    have hB := hle0 _ hsub
    have hB0 : (0 : ℝ) ≤ sobolevNormQ q0 (mixedCoeffUncurry (c (α - Pi.single j 1))) :=
      sobolevNormQ_nonneg _ _
    have hA0 : (0 : ℝ) ≤ sobolevNormQ (q0 + 1) (mixedCoeffUncurry (c α)) :=
      sobolevNormQ_nonneg _ _
    have hαj0 : (0 : ℝ) ≤ (α j : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ (Nat.floor P.m : ℝ) := Nat.cast_nonneg _
    have s1 : (1 + t) * sobolevNormQ (q0 + 1) (mixedCoeffUncurry (c α)) ≤ (1 + t) * M :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have s2 : (α j : ℝ) * sobolevNormQ q0 (mixedCoeffUncurry (c (α - Pi.single j 1)))
        ≤ (Nat.floor P.m : ℝ) * M := by
      calc (α j : ℝ) * sobolevNormQ q0 (mixedCoeffUncurry (c (α - Pi.single j 1)))
          ≤ (α j : ℝ) * M := mul_le_mul_of_nonneg_left hB hαj0
        _ ≤ (Nat.floor P.m : ℝ) * M := mul_le_mul_of_nonneg_right hαj hM0
    have s3 : (Nat.floor P.m : ℝ) * M ≤ (1 + t) * ((Nat.floor P.m : ℝ) * M) := by
      nlinarith [mul_nonneg hm0 hM0]
    have hexp : (1 + t) * ((1 + (Nat.floor P.m : ℝ)) * M)
        = (1 + t) * M + (1 + t) * ((Nat.floor P.m : ℝ) * M) := by ring
    rw [hexp]
    linarith
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
          sobolevNormQ q0 (mixedCoeffUncurry (dtMoment t c α j))
      ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ _j : Fin d,
          (1 + t) * ((1 + (Nat.floor P.m : ℝ)) * M) :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun j _ => hterm α hα j
    _ = (1 + t) * uniqMomentCount d P * M := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, uniqMomentCount]
        ring

/-- **Group (iv)'s data factor.** The lower-moment remainder of the moment split carries no
bracket at all, so its data factor is controlled by the *difference*'s own `X_low` norm:

    ∑_{|α| ≤ ⌊m⌋} ∑_j ‖α_j·h_{α−e_j}‖_{H^{q_0}} ≤ #{α}·d·(1+⌊m⌋)·‖h‖_{X_low} .

This is what makes group (iv) quadratic rather than linear in `‖h‖_{X_low}` — the source's
`rem:P15a-vbeta-Jeps` "one lower moment, no extra derivative". -/
theorem sum_sobolevNormQ_lowerMoment_le (P : LDParameters d) {q0 Xh : ℝ}
    (h : (Fin d → ℕ) → MixedCoeffField d d)
    (hfin0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (h α)) ≠ ⊤)
    (hbound : xlowNorm P q0 (fun α => mixedCoeffUncurry (h α)) ≤ Xh)
    (hX0 : 0 ≤ Xh) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry
          (fun k η => ((α j : ℕ) : ℂ) * h (α - Pi.single j 1) k η))
      ≤ uniqMomentCount d P * Xh := by
  classical
  have hle0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry (h α)) ≤ Xh := by
    intro α hα
    refine le_trans ?_ hbound
    rw [xlowNorm_def]
    exact Finset.single_le_sum
      (f := fun β => sobolevNormQ q0 (mixedCoeffUncurry (h β)))
      (fun β _ => sobolevNormQ_nonneg _ _) hα
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      sobolevNormQ q0 (mixedCoeffUncurry
          (fun k η => ((α j : ℕ) : ℂ) * h (α - Pi.single j 1) k η))
        ≤ (1 + (Nat.floor P.m : ℝ)) * Xh := by
    intro α hα j
    have hsub : α - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) := by
      rw [mem_multiIndexLeDeg] at hα ⊢
      exact le_trans (Finset.sum_le_sum fun i _ => Nat.sub_le _ _) hα
    have hαj : (α j : ℝ) ≤ (Nat.floor P.m : ℝ) := by
      have h1 : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (f := fun i => α i) (fun i _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ∑ i, α i ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp hα
      exact_mod_cast le_trans h1 h2
    have hb := sobolevNormQ_natCast_mul_le q0 (α j) (h (α - Pi.single j 1)) (hfin0 _ hsub)
    refine le_trans hb.2 ?_
    have hB := hle0 _ hsub
    have hB0 : (0 : ℝ) ≤ sobolevNormQ q0 (mixedCoeffUncurry (h (α - Pi.single j 1))) :=
      sobolevNormQ_nonneg _ _
    have hαj0 : (0 : ℝ) ≤ (α j : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ (Nat.floor P.m : ℝ) := Nat.cast_nonneg _
    calc (α j : ℝ) * sobolevNormQ q0 (mixedCoeffUncurry (h (α - Pi.single j 1)))
        ≤ (α j : ℝ) * Xh := mul_le_mul_of_nonneg_left hB hαj0
      _ ≤ (Nat.floor P.m : ℝ) * Xh := mul_le_mul_of_nonneg_right hαj hX0
      _ ≤ (1 + (Nat.floor P.m : ℝ)) * Xh := by nlinarith [hX0]
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
          sobolevNormQ q0 (mixedCoeffUncurry
            (fun k η => ((α j : ℕ) : ℂ) * h (α - Pi.single j 1) k η))
      ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ _j : Fin d,
          (1 + (Nat.floor P.m : ℝ)) * Xh :=
        Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun j _ => hterm α hα j
    _ = uniqMomentCount d P * Xh := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, uniqMomentCount]
        ring

end DataSums

end

end Limit

end LandauDamping
