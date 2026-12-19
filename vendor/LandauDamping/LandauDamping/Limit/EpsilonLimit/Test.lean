import LandauDamping.Limit.EpsilonLimit.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# P15 Layer E — finite-mode Schwartz tests on the coefficient carrier

The `ε → 0` limit of the profile hierarchy is identified *in a tested topology*: the limiting
equation is paired against a test which carries **finitely many lattice modes** and a **Schwartz
velocity-frequency fibre** on each of them.  This file builds that test class and the two
properties every later stage consumes:

* every test, and every polynomially reweighted test, lies in `L²(coeffMeasure d d)`
  (`CoeffSchwartzTest.memLp_two`, `CoeffSchwartzTest.weighted_memLp_two`) — so the pairing
  `coeffTestPairing` is an honest `L²` inner product and never Mathlib's `tsum` junk value;
* the pairing is **continuous for the stored `Lp` classes** of the carrier
  (`coeffTestPairing_tendsto_of_tendsto_Lp`), which is what converts the landed
  `EpsilonLimitSetup.regMomentLp_tendsto` into convergence of the tested moments
  (`EpsilonLimitSetup.regMoment_test_tendsto`).

## Why the weight moves to the test

The carrier stores `⟨∇⟩^{q₀}`-multiplied representatives, not the raw moments.  Rather than
extract a raw pointwise limit — which would be a statement about a representative of an `Lp`
class and is not available — every convergence statement here pairs the *raw* field against
`⟨∇⟩^{-q₀}ψ`.  `coeffPairing_sobolevMulCoeff_neg` is the (hypothesis-free, pointwise) identity
that licenses the move, and `CoeffSchwartzTest.weighted_memLp_two` at `r = -q₀` is what makes the
reweighted test an admissible first slot.

## Interval and regime

No time, no field, no profile in items 1–8: every `d`, every finite-mode Schwartz test, every
real reweighting exponent `r`.  Items 9–10 are stated at a fixed horizon time `t ∈ [0,T]` and on
the retained multi-index range `|α| ≤ ⌊m⌋` of `EpsilonLimitSetup`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `thm:P15-limit` Step 3
(`:1005--1033`).  Stage A of `_formalization/p15e_nonlinear_graph.blueprint.md` (items 1–10):
helpers only, no source label of their own — they are the tested topology in which
`eq:unreg-profile` is identified in Stage E.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal InnerProductSpace Topology

noncomputable section

variable {d : ℕ}

/-! ## Item 1 — the test class -/

/-- **A finite-mode Schwartz test on the coefficient carrier.**

`modes` is the finite set of retained lattice frequencies, `fiber k` is the Schwartz
velocity-frequency profile carried by mode `k`, and `fiber_eq_zero` says the two agree: the test
is supported on `modes`.

Both conditions are essential and neither is cosmetic.  Finiteness of `modes` is what reduces the
defining `tsum` of `coeffPairing` to a `Finset.sum` with no summability hypothesis
(`coeffTestPairing_apply`); Schwartz decay of each fibre is what survives multiplication by the
Sobolev symbol `⟨k,η⟩^{r}` at **every real** `r` (`CoeffSchwartzTest.weighted_memLp_two`), which is
what lets the carrier's stored weight be moved onto the test.

Faithfulness: exact (helper; no source label). -/
structure CoeffSchwartzTest (d : ℕ) where
  /-- The finite set of retained lattice frequencies. -/
  modes : Finset (LatticeVec d)
  /-- The Schwartz velocity-frequency fibre carried by each lattice frequency. -/
  fiber : LatticeVec d → SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ
  /-- The test is supported on `modes`. -/
  fiber_eq_zero : ∀ k : LatticeVec d, k ∉ modes → fiber k = 0

/-! ## Item 2 — the underlying coefficient field -/

/-- The coefficient field underlying a test: evaluate the Schwartz fibre.

Faithfulness: exact (helper; no source label). -/
def CoeffSchwartzTest.toCoeff (psi : CoeffSchwartzTest d) : MixedCoeffField d d :=
  fun k eta => psi.fiber k eta

@[simp]
theorem CoeffSchwartzTest.toCoeff_apply (psi : CoeffSchwartzTest d) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) : psi.toCoeff k eta = psi.fiber k eta := rfl

@[simp]
theorem CoeffSchwartzTest.toCoeff_eq_zero_of_not_mem (psi : CoeffSchwartzTest d)
    {k : LatticeVec d} (hk : k ∉ psi.modes) : psi.toCoeff k = 0 := by
  funext eta
  simp [CoeffSchwartzTest.toCoeff, psi.fiber_eq_zero k hk]

/-- The scalar form of `toCoeff_eq_zero_of_not_mem`, in the shape the integrand rewrites want. -/
theorem CoeffSchwartzTest.toCoeff_apply_eq_zero_of_not_mem (psi : CoeffSchwartzTest d)
    {k : LatticeVec d} (hk : k ∉ psi.modes) (eta : EuclideanSpace ℝ (Fin d)) :
    psi.toCoeff k eta = 0 := by
  rw [psi.toCoeff_eq_zero_of_not_mem hk]; rfl

/-- **The one-mode test.**  A single lattice frequency carrying an arbitrary Schwartz fibre.

Not required by any statement below; recorded because it is the witness that `CoeffSchwartzTest`
is not a vacuous class — `fiber_eq_zero` constrains the fibres only *outside* `modes`, so every
Schwartz function on every finite mode set is admissible, and the tested topology built on this
class is therefore not the topology of the zero functional. -/
def CoeffSchwartzTest.single (k0 : LatticeVec d)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : CoeffSchwartzTest d where
  modes := {k0}
  fiber := fun k => if k = k0 then f else 0
  fiber_eq_zero := fun k hk => by
    have hne : k ≠ k0 := by simpa using hk
    simp [hne]

@[simp]
theorem CoeffSchwartzTest.single_toCoeff_apply (k0 : LatticeVec d)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (eta : EuclideanSpace ℝ (Fin d)) :
    (CoeffSchwartzTest.single k0 f).toCoeff k0 eta = f eta := by
  simp [CoeffSchwartzTest.single, CoeffSchwartzTest.toCoeff]

/-! ## A fibre-level lemma: a polynomially bounded multiplier keeps a Schwartz fibre in `L²` -/

/-- **Polynomial growth times Schwartz stays square-integrable.**

If `‖w η‖ ≤ A·(1+‖η‖)^N` and `f` is Schwartz, then `w·f ∈ L²`.  This is the only analytic input of
items 3–4: the Sobolev symbol `η ↦ ⟨k,η⟩^{r}` is, at a **fixed** lattice frequency `k`, exactly
such a multiplier, at every real `r`.

Route: `SchwartzMap.one_add_le_sup_seminorm_apply` at order `N + k` bounds
`(1+‖η‖)^{N+k}‖f η‖` by a seminorm constant `C`, so `‖w η · f η‖ ≤ (A·C)·(1+‖η‖)^{-k}`, and
`k` is chosen by `Measure.HasTemperateGrowth.exists_eLpNorm_lt_top` so that the dominator is in
`L²`.  No temperate-growth (hence no smoothness) hypothesis on `w` is needed, which is why this
covers negative `r` and positive `r` uniformly.

Faithfulness: exact (helper; no source label). -/
theorem memLp_two_polyMul_schwartz (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (w : EuclideanSpace ℝ (Fin d) → ℂ)
    (hw : AEStronglyMeasurable w (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (N : ℕ) (A : ℝ) (hA : 0 ≤ A) (hbd : ∀ eta, ‖w eta‖ ≤ A * (1 + ‖eta‖) ^ N) :
    MemLp (fun eta => w eta * f eta) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨K, hK⟩ :=
    (inferInstance :
      (volume : Measure (EuclideanSpace ℝ (Fin d))).HasTemperateGrowth).exists_eLpNorm_lt_top 2
  -- the Schwartz seminorm constant at order `N + K`
  set C : ℝ :=
    2 ^ (N + K) *
      (Finset.Iic ((N + K : ℕ), (0 : ℕ))).sup
        (fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2) f with hCdef
  have hsup0 : (0 : ℝ) ≤
      (Finset.Iic ((N + K : ℕ), (0 : ℕ))).sup
        (fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2) f := apply_nonneg _ _
  have hC0 : 0 ≤ C := by
    rw [hCdef]; exact mul_nonneg (by positivity) hsup0
  have hCbd : ∀ eta : EuclideanSpace ℝ (Fin d), (1 + ‖eta‖) ^ (N + K) * ‖f eta‖ ≤ C := by
    intro eta
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := ((N + K : ℕ), (0 : ℕ))) (k := N + K) (n := 0) le_rfl le_rfl f eta
    simpa [hCdef] using h
  -- the `L²` dominator
  have hdom : MemLp
      (fun eta : EuclideanSpace ℝ (Fin d) => A * C * (1 + ‖eta‖) ^ (-(K : ℝ))) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine MemLp.const_mul ?_ (A * C)
    exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2 hK
  refine hdom.mono' (hw.mul f.continuous.aestronglyMeasurable) ?_
  filter_upwards with eta
  have hx : (0 : ℝ) < 1 + ‖eta‖ := by positivity
  have hsplit : (1 + ‖eta‖) ^ (-(K : ℝ)) * (1 + ‖eta‖) ^ (N + K) = (1 + ‖eta‖) ^ N := by
    rw [← Real.rpow_natCast (1 + ‖eta‖) (N + K), ← Real.rpow_add hx,
      ← Real.rpow_natCast (1 + ‖eta‖) N]
    congr 1
    push_cast
    ring
  have h1 : ‖w eta * f eta‖ ≤ A * ((1 + ‖eta‖) ^ N * ‖f eta‖) := by
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd eta) (norm_nonneg _)
  have h2 : (1 + ‖eta‖) ^ N * ‖f eta‖ ≤ (1 + ‖eta‖) ^ (-(K : ℝ)) * C := by
    rw [← hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCbd eta) (Real.rpow_nonneg hx.le _)
  calc ‖w eta * f eta‖ ≤ A * ((1 + ‖eta‖) ^ N * ‖f eta‖) := h1
    _ ≤ A * ((1 + ‖eta‖) ^ (-(K : ℝ)) * C) := mul_le_mul_of_nonneg_left h2 hA
    _ = A * C * (1 + ‖eta‖) ^ (-(K : ℝ)) := by ring

/-! ## Item 3 — measurability and `L²` membership -/

/-- The uncurried test field is measurable for `coeffMeasure d d`. -/
theorem CoeffSchwartzTest.aestronglyMeasurable (psi : CoeffSchwartzTest d) :
    AEStronglyMeasurable (mixedCoeffUncurry psi.toCoeff) (coeffMeasure d d) :=
  (measurable_from_prod_countable_right
    (fun k : LatticeVec d => (psi.fiber k).continuous.measurable)).aestronglyMeasurable

/-- **The single-fibre estimate behind items 3–4.**  At a fixed lattice frequency the Sobolev
symbol `η ↦ ⟨k,η⟩^{r}` is bounded by `⟨k⟩^{⌈r⌉}·(1+‖η‖)^{⌈r⌉}` — this holds at every real `r`
because `⟨k,η⟩ ≥ 1` makes the exponent monotone — so the fibre integral is finite by
`memLp_two_polyMul_schwartz`. -/
theorem CoeffSchwartzTest.lintegral_fibre_lt_top (psi : CoeffSchwartzTest d) (r : ℝ)
    (k : LatticeVec d) :
    (∫⁻ eta : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevWeight r k eta) ^ 2
          * ‖mixedCoeffUncurry psi.toCoeff (k, eta)‖ₑ ^ 2) < ⊤ := by
  set N : ℕ := ⌈r⌉₊ with hN
  set B : ℝ := Real.sqrt (1 + latticeNorm k ^ 2) with hB
  have hB0 : (0 : ℝ) ≤ B := Real.sqrt_nonneg _
  have hbracket : ∀ eta : EuclideanSpace ℝ (Fin d),
      mixedBracket k eta ≤ B * (1 + ‖eta‖) := by
    intro eta
    have heq : B * (1 + ‖eta‖)
        = Real.sqrt ((1 + latticeNorm k ^ 2) * (1 + ‖eta‖) ^ 2) := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + latticeNorm k ^ 2) ((1 + ‖eta‖) ^ 2),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + ‖eta‖), hB]
    rw [heq, mixedBracket]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [norm_nonneg eta, sq_nonneg (latticeNorm k), latticeNorm_nonneg k]
  have hbd : ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖((mixedBracket k eta ^ r : ℝ) : ℂ)‖ ≤ B ^ N * (1 + ‖eta‖) ^ N := by
    intro eta
    have h1 : (1 : ℝ) ≤ mixedBracket k eta := one_le_mixedBracket k eta
    have h4 : (0 : ℝ) ≤ mixedBracket k eta ^ r :=
      Real.rpow_nonneg (mixedBracket_nonneg k eta) r
    have h2 : mixedBracket k eta ^ r ≤ mixedBracket k eta ^ N := by
      have := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil r)
      rwa [← hN, Real.rpow_natCast] at this
    have h3 : mixedBracket k eta ^ N ≤ (B * (1 + ‖eta‖)) ^ N :=
      pow_le_pow_left₀ (le_trans zero_le_one h1) (hbracket eta) N
    have hnorm : ‖((mixedBracket k eta ^ r : ℝ) : ℂ)‖ = mixedBracket k eta ^ r := by
      simp [Real.norm_of_nonneg h4]
    rw [hnorm, ← mul_pow]
    exact h2.trans h3
  have hML : MemLp
      (fun eta : EuclideanSpace ℝ (Fin d) =>
        ((mixedBracket k eta ^ r : ℝ) : ℂ) * psi.fiber k eta) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    memLp_two_polyMul_schwartz (psi.fiber k) _
      ((Complex.measurable_ofReal.comp (measurable_sobolevWeight r k)).aestronglyMeasurable)
      N (B ^ N) (pow_nonneg hB0 N) hbd
  have hfin : (∫⁻ eta : EuclideanSpace ℝ (Fin d),
      ‖((mixedBracket k eta ^ r : ℝ) : ℂ) * psi.fiber k eta‖ₑ ^ 2) < ⊤ := by
    rw [← eLpNorm_two_sq _ _ hML.aestronglyMeasurable]
    exact lt_top_iff_ne_top.2 (ENNReal.pow_ne_top hML.eLpNorm_ne_top)
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr fun eta => ?_
  rw [enorm_mul, mul_pow, sobolevWeight_apply,
    Nonlinear.enorm_ofReal_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k eta) r)]
  rfl

/-- **Every polynomial reweighting of a finite-mode Schwartz test has finite `H^{r}` mass**, at
every real order `r`.  The lattice sum collapses to the finite mode set, and on each mode the
Sobolev symbol is a polynomially bounded multiplier of a Schwartz fibre.

Faithfulness: exact (helper; no source label). -/
theorem CoeffSchwartzTest.weightedCoeffSq_ne_top (psi : CoeffSchwartzTest d) (r : ℝ) :
    weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry psi.toCoeff) ≠ ⊤ := by
  classical
  have hterm : ∀ k : LatticeVec d, k ∉ psi.modes →
      (∫⁻ eta : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevWeight r k eta) ^ 2
          * ‖mixedCoeffUncurry psi.toCoeff (k, eta)‖ₑ ^ 2) = 0 := by
    intro k hk
    simp [mixedCoeffUncurry_apply, CoeffSchwartzTest.toCoeff, psi.fiber_eq_zero k hk]
  rw [weightedCoeffSq, tsum_eq_sum hterm]
  exact (ENNReal.sum_lt_top.2 fun k _ => psi.lintegral_fibre_lt_top r k).ne

/-- A finite-mode Schwartz test is in `L²(coeffMeasure d d)`. -/
theorem CoeffSchwartzTest.memLp_two (psi : CoeffSchwartzTest d) :
    MemLp (mixedCoeffUncurry psi.toCoeff) 2 (coeffMeasure d d) :=
  memLp_two_of_weightedCoeffSq_zero_ne_top psi.aestronglyMeasurable
    (psi.weightedCoeffSq_ne_top 0)

/-! ## Item 4 — the reweighted test -/

/-- **The Sobolev-reweighted test is again an `L²` coefficient field**, at every real order.
This is what lets a stored `⟨∇⟩^{q₀}` weight be moved onto the fixed test rather than off the
converging family. -/
theorem CoeffSchwartzTest.weighted_memLp_two (psi : CoeffSchwartzTest d) (r : ℝ) :
    MemLp (mixedCoeffUncurry (sobolevMulCoeff r psi.toCoeff)) 2 (coeffMeasure d d) :=
  memLp_two_sobolevMulCoeff r psi.aestronglyMeasurable (psi.weightedCoeffSq_ne_top r)

/-! ## Item 5 — the two test-side operations -/

/-- The complex velocity-frequency coordinate `η ↦ η_j` has temperate growth: it is a continuous
linear map. -/
theorem hasTemperateGrowth_coordC (j : Fin d) :
    Function.HasTemperateGrowth
      (fun eta : EuclideanSpace ℝ (Fin d) => ((eta j : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).hasTemperateGrowth

/-- Velocity-frequency translation has temperate growth. -/
theorem hasTemperateGrowth_addRight (v : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun eta : EuclideanSpace ℝ (Fin d) => eta + v) :=
  Function.HasTemperateGrowth.id'.add (Function.HasTemperateGrowth.const v)

/-- Velocity-frequency translation grows at least linearly, which is `compCLM`'s second
hypothesis. -/
theorem exists_norm_le_addRight (v : EuclideanSpace ℝ (Fin d)) :
    ∃ (n : ℕ) (C : ℝ), ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖eta‖ ≤ C * (1 + ‖eta + v‖) ^ n := by
  refine ⟨1, 1 + ‖v‖, fun eta => ?_⟩
  have h1 : ‖eta‖ ≤ ‖eta + v‖ + ‖v‖ := by
    calc ‖eta‖ = ‖eta + v - v‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖eta + v‖ + ‖v‖ := norm_sub_le _ _
  have h2 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg _
  have h3 : (0 : ℝ) ≤ ‖eta + v‖ := norm_nonneg _
  rw [pow_one]
  nlinarith

/-- **Multiplication of the test by the velocity-frequency coordinate `η_j`.**  This is the
test-side adjoint of the streaming multiplier produced by `dtMoment`. -/
def CoeffSchwartzTest.etaMul (psi : CoeffSchwartzTest d) (j : Fin d) : CoeffSchwartzTest d where
  modes := psi.modes
  fiber := fun k =>
    SchwartzMap.smulLeftCLM (𝕜 := ℂ) ℂ
      (fun eta : EuclideanSpace ℝ (Fin d) => ((eta j : ℝ) : ℂ)) (psi.fiber k)
  fiber_eq_zero := fun k hk => by rw [psi.fiber_eq_zero k hk, map_zero]

@[simp]
theorem CoeffSchwartzTest.etaMul_modes (psi : CoeffSchwartzTest d) (j : Fin d) :
    (psi.etaMul j).modes = psi.modes := rfl

@[simp]
theorem CoeffSchwartzTest.etaMul_toCoeff_apply (psi : CoeffSchwartzTest d) (j : Fin d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (psi.etaMul j).toCoeff k eta = ((eta j : ℝ) : ℂ) * psi.toCoeff k eta := by
  change SchwartzMap.smulLeftCLM (𝕜 := ℂ) ℂ
      (fun eta : EuclideanSpace ℝ (Fin d) => ((eta j : ℝ) : ℂ)) (psi.fiber k) eta = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coordC j)]
  simp

/-- **Translation of the test in velocity frequency.**  This is the test-side adjoint of the
shear change of variables `ζ = η - t·l`. -/
def CoeffSchwartzTest.shift (psi : CoeffSchwartzTest d) (v : EuclideanSpace ℝ (Fin d)) :
    CoeffSchwartzTest d where
  modes := psi.modes
  fiber := fun k =>
    SchwartzMap.compCLM (𝕜 := ℂ) (hasTemperateGrowth_addRight v)
      (exists_norm_le_addRight v) (psi.fiber k)
  fiber_eq_zero := fun k hk => by rw [psi.fiber_eq_zero k hk, map_zero]

@[simp]
theorem CoeffSchwartzTest.shift_modes (psi : CoeffSchwartzTest d)
    (v : EuclideanSpace ℝ (Fin d)) : (psi.shift v).modes = psi.modes := rfl

@[simp]
theorem CoeffSchwartzTest.shift_toCoeff_apply (psi : CoeffSchwartzTest d)
    (v : EuclideanSpace ℝ (Fin d)) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (psi.shift v).toCoeff k eta = psi.toCoeff k (eta + v) := rfl

/-! ## Item 6 — the tested pairing -/

/-- **The tested coefficient pairing** `⟪ψ, g⟫ = ∑_k ∫_η conj(ψ_k(η))·g_k(η)`.

Conjugate-linear in the test, matching `coeffPairing`'s (and Mathlib's) convention. -/
def coeffTestPairing (psi : CoeffSchwartzTest d) (g : MixedCoeffField d d) : ℂ :=
  coeffPairing psi.toCoeff g

/-- **The outer sum is finite.**  Because the test vanishes off `modes`, the defining `tsum`
reduces to a `Finset.sum` with **no** summability hypothesis on `g`. -/
theorem coeffTestPairing_apply (psi : CoeffSchwartzTest d) (g : MixedCoeffField d d) :
    coeffTestPairing psi g
      = ∑ k ∈ psi.modes, ∫ eta : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (psi.toCoeff k eta) * g k eta := by
  classical
  rw [coeffTestPairing, coeffPairing]
  refine tsum_eq_sum fun k hk => ?_
  simp [CoeffSchwartzTest.toCoeff, psi.fiber_eq_zero k hk]

/-! ## Item 7 — Cauchy–Schwarz, with licences only on the second slot -/

/-- The `Lp` norm of the canonical representative of an `L²` coefficient field is its unweighted
`sobolevNormQ`.  (The `hnormeq` step of `abs_re_coeffPairing_le`, named.) -/
theorem norm_toLp_eq_sobolevNormQ_zero {c : MixedCoeffField d d}
    (hc : MemLp (mixedCoeffUncurry c) 2 (coeffMeasure d d)) :
    ‖hc.toLp (mixedCoeffUncurry c)‖ = sobolevNormQ 0 (mixedCoeffUncurry c) := by
  have hunw : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry c)
      = ∑' k : LatticeVec d, ∫⁻ eta : EuclideanSpace ℝ (Fin d),
          ‖mixedCoeffUncurry c (k, eta)‖ₑ ^ 2 := by
    rw [weightedCoeffSq]
    refine tsum_congr fun k => lintegral_congr fun eta => ?_
    rw [sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_pow, one_mul]
  have hsq : eLpNorm (mixedCoeffUncurry c) 2 (coeffMeasure d d) ^ 2
      = weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry c) := by
    rw [eLpNorm_two_sq _ _ hc.aestronglyMeasurable, hunw]
    exact lintegral_coeffMeasure_eq_tsum_lintegral (hc.aestronglyMeasurable.enorm.pow_const 2)
  rw [Lp.norm_toLp, sobolevNormQ, ← hsq, ENNReal.toReal_pow,
    Real.sqrt_sq ENNReal.toReal_nonneg]

/-- **Cauchy–Schwarz for the tested pairing.**  Only `g` carries measurability and finiteness
licences; the test's own licences are discharged internally by items 3–4.

Faithfulness: exact (helper; no source label). -/
theorem norm_coeffTestPairing_le (psi : CoeffSchwartzTest d) (g : MixedCoeffField d d)
    (hmg : AEStronglyMeasurable (mixedCoeffUncurry g) (coeffMeasure d d))
    (hfg : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry g) ≠ ⊤) :
    ‖coeffTestPairing psi g‖
      ≤ sobolevNormQ 0 (mixedCoeffUncurry psi.toCoeff)
        * sobolevNormQ 0 (mixedCoeffUncurry g) := by
  have hMa : MemLp (mixedCoeffUncurry psi.toCoeff) 2 (coeffMeasure d d) := psi.memLp_two
  have hMb : MemLp (mixedCoeffUncurry g) 2 (coeffMeasure d d) :=
    memLp_two_of_weightedCoeffSq_zero_ne_top hmg hfg
  rw [coeffTestPairing, coeffPairing_eq_inner hMa hMb]
  calc ‖⟪hMa.toLp (mixedCoeffUncurry psi.toCoeff), hMb.toLp (mixedCoeffUncurry g)⟫_ℂ‖
      ≤ ‖hMa.toLp (mixedCoeffUncurry psi.toCoeff)‖ * ‖hMb.toLp (mixedCoeffUncurry g)‖ :=
        norm_inner_le_norm _ _
    _ = sobolevNormQ 0 (mixedCoeffUncurry psi.toCoeff)
        * sobolevNormQ 0 (mixedCoeffUncurry g) := by
        rw [norm_toLp_eq_sobolevNormQ_zero hMa, norm_toLp_eq_sobolevNormQ_zero hMb]

/-! ## Item 8 — continuity of the tested pairing along the stored `Lp` classes -/

/-- **The weight moves between the two slots, with no hypothesis.**  This is a pointwise identity
of the integrands: `⟨k,η⟩^{-q}·⟨k,η⟩^{q} = 1`, and the symbol is real, so it survives the
conjugation of the first slot. -/
theorem coeffPairing_sobolevMulCoeff_neg (q : ℝ) (a b : MixedCoeffField d d) :
    coeffPairing (sobolevMulCoeff (-q) a) (sobolevMulCoeff q b) = coeffPairing a b := by
  rw [coeffPairing, coeffPairing]
  refine tsum_congr fun k => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
  dsimp only
  have hpos : (0 : ℝ) < mixedBracket k eta := mixedBracket_pos k eta
  have hne : (mixedBracket k eta ^ q : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos q)
  have hinv : (mixedBracket k eta ^ (-q) : ℝ) * (mixedBracket k eta ^ q : ℝ) = 1 := by
    rw [Real.rpow_neg hpos.le, inv_mul_cancel₀ hne]
  rw [sobolevMulCoeff_apply, sobolevMulCoeff_apply, map_mul, Complex.conj_ofReal]
  calc ((mixedBracket k eta ^ (-q) : ℝ) : ℂ) * (starRingEnd ℂ) (a k eta)
        * (((mixedBracket k eta ^ q : ℝ) : ℂ) * b k eta)
      = (((mixedBracket k eta ^ (-q) : ℝ) * (mixedBracket k eta ^ q : ℝ) : ℝ) : ℂ)
          * ((starRingEnd ℂ) (a k eta) * b k eta) := by
        push_cast
        ring
    _ = (starRingEnd ℂ) (a k eta) * b k eta := by
        rw [hinv]
        simp

/-- **Tested pairing is continuous for the carrier's stored classes.**

If the `⟨∇⟩^{q}`-multiplied representatives of `u i` converge in `L²(coeffMeasure d d)` to that of
`z`, then the *raw* tested pairings converge.  No representative-level pointwise convergence is
used: the whole argument runs in the `Lp` inner product, against the fixed reweighted test
`⟨∇⟩^{-q}ψ`.

Faithfulness: exact (helper; no source label). -/
theorem coeffTestPairing_tendsto_of_tendsto_Lp {ι : Type*} {l : Filter ι} (q : ℝ)
    (psi : CoeffSchwartzTest d) (u : ι → MixedCoeffField d d) (z : MixedCoeffField d d)
    (U : ι → CoeffL2 d d) (Z : CoeffL2 d d)
    (hU : ∀ i, (U i : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (sobolevMulCoeff q (u i)))
    (hZ : (Z : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (sobolevMulCoeff q z))
    (h : Tendsto U l (𝓝 Z)) :
    Tendsto (fun i => coeffTestPairing psi (u i)) l (𝓝 (coeffTestPairing psi z)) := by
  have hMw : MemLp (mixedCoeffUncurry (sobolevMulCoeff (-q) psi.toCoeff)) 2 (coeffMeasure d d) :=
    psi.weighted_memLp_two (-q)
  set W := hMw.toLp (mixedCoeffUncurry (sobolevMulCoeff (-q) psi.toCoeff)) with hWdef
  have key : ∀ (v : MixedCoeffField d d) (V : CoeffL2 d d),
      ((V : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (sobolevMulCoeff q v)) →
      coeffTestPairing psi v = ⟪W, V⟫_ℂ := by
    intro v V hV
    have hMv : MemLp (mixedCoeffUncurry (sobolevMulCoeff q v)) 2 (coeffMeasure d d) :=
      MemLp.ae_eq hV (Lp.memLp V)
    have hVeq : hMv.toLp (mixedCoeffUncurry (sobolevMulCoeff q v)) = V := by
      rw [show hMv.toLp (mixedCoeffUncurry (sobolevMulCoeff q v))
            = (Lp.memLp V).toLp ((V : CoeffIndex d d → ℂ)) from
          (MemLp.toLp_eq_toLp_iff hMv (Lp.memLp V)).2 hV.symm,
        Lp.toLp_coeFn]
    rw [coeffTestPairing, ← coeffPairing_sobolevMulCoeff_neg q psi.toCoeff v,
      coeffPairing_eq_inner hMw hMv, hVeq, hWdef]
  rw [key z Z hZ]
  have hconv : Tendsto (fun i => ⟪W, U i⟫_ℂ) l (𝓝 ⟪W, Z⟫_ℂ) :=
    Filter.Tendsto.inner tendsto_const_nhds h
  exact hconv.congr fun i => (key (u i) (U i) (hU i)).symm

/-! ## Item 9 — the retained moments converge in the tested topology -/

/-- The stored coordinate of the regularized carrier is the `L²` class of the Sobolev-multiplied
raw moment. -/
theorem coeFn_regXlowPoint_apply {P : LDParameters d}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {eps : ℝ} (heps : 0 < eps)
    (idx : RetainedIndex P) :
    ((regXlowPoint P S C t ht eps idx : CoeffL2 d d) : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (sobolevMulCoeff q0 ((S eps).a t idx)) := by
  rw [regXlowPoint_of_pos P S C t ht heps]
  simp only [xlowLpOf, WithLp.ofLp_toLp]
  exact MemLp.coeFn_toLp _

/-- **`thm:P15-limit`, Step 3 at the endpoints.**  Along the chosen positive-scale sequence, every
retained regularized moment converges to the canonical limit moment *in the tested pairing*, at
every fixed horizon time.

Faithfulness: exact (helper; no source label). -/
theorem EpsilonLimitSetup.regMoment_test_tendsto {P : LDParameters d} (D : EpsilonLimitSetup P)
    (psi : CoeffSchwartzTest d) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Tendsto (fun n : ℕ => coeffTestPairing psi ((D.S (positiveScaleSeq n)).a t alpha))
      atTop (𝓝 (coeffTestPairing psi (D.limitMoment t alpha))) := by
  refine coeffTestPairing_tendsto_of_tendsto_Lp D.q0 psi
    (fun n : ℕ => (D.S (positiveScaleSeq n)).a t alpha) (D.limitMoment t alpha)
    (fun n : ℕ => regXlowPoint P D.S D.C t t.property (positiveScaleSeq n) ⟨alpha, halpha⟩)
    (D.limitCurve t ⟨alpha, halpha⟩) (fun n => ?_) ?_
    ((D.regMomentLp_tendsto t halpha).comp positiveScaleSeq_tendsto)
  · exact coeFn_regXlowPoint_apply D.S D.C t.property (positiveScaleSeq_pos n) ⟨alpha, halpha⟩
  · rw [D.limitMoment_of_mem t halpha, sobolevMulCoeff_xlowCoeffRep]

/-! ## Item 10 — the common equilibrium datum -/

/-- **The equilibrium datum shared by every regularization scale.**  `EpsilonLimitSetup.hf0`
already says every scale carries the *same* `f0`; this names it, so that the unregularized limit
equation can quote a background datum without choosing a scale. -/
def EpsilonLimitSetup.commonF0 {P : LDParameters d} (D : EpsilonLimitSetup P) :
    (Fin d → ℕ) → MixedCoeffField d d :=
  (D.S 1).f0

/-- Every scale's equilibrium datum **is** `commonF0`.

Stated without the blueprint's `0 < eps` hypothesis: `EpsilonLimitSetup.hf0` is unconditional, so
requiring positivity would only weaken the lemma. -/
theorem EpsilonLimitSetup.commonF0_eq {P : LDParameters d} (D : EpsilonLimitSetup P) (eps : ℝ) :
    (D.S eps).f0 = D.commonF0 :=
  D.hf0 eps 1

end

end Limit

end LandauDamping
