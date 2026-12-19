import LandauDamping.Physical.Envelope

/-!
# The position sup bound: an `x`-uniform envelope from `L¹` norms of pure position derivatives

Every uniform-in-position hypothesis this packet needs — `Limit.PositionMultiplierHyp`'s two
dominating functions, the domination that lets the competitor's coefficient be differentiated in
time, and blueprint item 19.12's `x`-uniform half — asks for the same thing: a bound

    sup_{x ∈ Q_d} ‖w x‖ ≤ C_{d,N} · ( ∫_{Q_d} ‖w‖ + ∑_j ∫_{Q_d} ‖∂_{x_j}^{2N} w‖ )

for a `2π`-periodic `w`, with `2N > d`.  Amendment A5 of
`_formalization/r10_physical_uniqueness.blueprint.md` recorded that neither repository had it and
weakened item 19.12 accordingly; this module supplies it, and **it costs no new analysis** — it is
`Limit.Envelope`'s argument run in the position variable alone, where the multiplier
`Limit.boxCoeff_coordDerivX` needs no dominating function at all (only continuity, periodicity and
differentiability, all free for a `C^{2N}` periodic function).

## The argument, in three lines

* `boxCoeff (∂_{x_j}^{2N} w) k = (i k_j)^{2N} · boxCoeff w k` — the position multiplier iterated
  (`boxCoeff_iterate_coordDerivX`).
* Hence `(1 + ∑_j k_j^{2N})·‖boxCoeff w k‖` is bounded by the `L¹` norms on the right, and
  `Limit.mixedBracket_pow_le_sum_coord_pow` at `ξ = 0` converts that into
  `⟨k⟩^{2N}‖boxCoeff w k‖ ≤ …` (`latticeBracket_pow_mul_norm_boxCoeff_le`).
* The coefficients are therefore `ℓ¹` for `2N > d`
  (`CylinderFourier.summable_latticeBracket_rpow_neg`), so the Fourier series converges absolutely
  and `Limit.hasSum_boxCoeff_fourierMode` returns `w` itself — whose modulus is at most the sum of
  the moduli of the coefficients (`norm_le_positionSupBound`).

## Regime

Every `d`, every `N` with `d < 2N`, every `2π`-periodic `w` of class `C^{2N}` on the cover.  No
decay, smallness or Gevrey hypothesis; the position box `Q_d` has finite measure, so nothing about
integrability on it is assumed either.

## Fidelity

Helpers throughout; no source `label:`.  This is blueprint item 19.12's `x`-uniform half, recorded
as unavailable by amendment A5 and supplied here.

## Promotion

This is generic harmonic analysis on the `2π`-cover of `𝕋^d` and belongs with `Limit.boxCoeff` in
whichever repository that ends up in; it is filed with `PROM-R10-phys-hkell`'s family rather than
as a separate candidate, because it is stated through `Limit.boxCoeff` and
`PeriodicSynthesis.fourierMode`, which are LandauDamping-side objects carrying this repository's
normalization.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Two order casts, named once -/

/-- Monotonicity of the smoothness order along `ℕ → WithTop ℕ∞`. -/
private theorem contDiffOrder_le {a b : ℕ} (h : a ≤ b) :
    ((a : ℕ) : WithTop ℕ∞) ≤ ((b : ℕ) : WithTop ℕ∞) := by
  exact_mod_cast h

/-- A positive smoothness order is nonzero — the shape `ContDiff.differentiable` asks for. -/
private theorem contDiffOrder_ne_zero {a : ℕ} (h : 1 ≤ a) :
    ((a : ℕ) : WithTop ℕ∞) ≠ 0 := by
  have ha : a ≠ 0 := by omega
  exact_mod_cast ha

/-! ## The iterated position derivative of a scalar function -/

/-- One coordinate derivative costs one order of smoothness. -/
theorem contDiff_coordDerivX_natOrder (j : Fin d) {n : ℕ} {w : X d → ℂ}
    (hw : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) w) :
    ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (CoordSobolev.coordDerivX j w) := by
  have hfd : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) (fun x : X d => fderiv ℝ w x) := by
    refine hw.fderiv_right ?_
    have : ((n : ℕ) : WithTop ℕ∞) + 1 = ((n + 1 : ℕ) : WithTop ℕ∞) := by
      push_cast
      ring
    rw [this]
  have happ : ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
      (fun L : X d →L[ℝ] ℂ => L (Geometry.coordinateDirection (d := d) j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (Geometry.coordinateDirection (d := d) j)).contDiff
  exact happ.comp hfd

/-- The `m`-fold coordinate derivative costs `m` orders of smoothness. -/
theorem contDiff_iterate_coordDerivX_natOrder (j : Fin d) :
    ∀ (m n : ℕ) {w : X d → ℂ}, ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) w →
      ContDiff ℝ ((n : ℕ) : WithTop ℕ∞) ((CoordSobolev.coordDerivX j)^[m] w) := by
  intro m
  induction m with
  | zero => intro n w hw; simpa using hw
  | succ m ih =>
    intro n w hw
    have hstep : ContDiff ℝ ((m + n : ℕ) : WithTop ℕ∞) (CoordSobolev.coordDerivX j w) := by
      refine contDiff_coordDerivX_natOrder j ?_
      have : (m + n + 1 : ℕ) = (m + 1 + n : ℕ) := by omega
      rwa [this]
    have := ih n hstep
    rwa [← Function.iterate_succ_apply] at this

/-- The `m`-fold coordinate derivative of a `2π`-periodic function is `2π`-periodic. -/
theorem periodicX2pi_iterate_coordDerivX (j : Fin d) :
    ∀ (m n : ℕ) {w : X d → ℂ}, ContDiff ℝ ((m + (n + 1) : ℕ) : WithTop ℕ∞) w →
      PeriodicX2pi w → PeriodicX2pi ((CoordSobolev.coordDerivX j)^[m] w) := by
  intro m
  induction m with
  | zero => intro n w _ hper; simpa using hper
  | succ m ih =>
    intro n w hw hper
    have hdiff : ∀ x : X d, DifferentiableAt ℝ w x := fun x =>
      (hw.differentiable (contDiffOrder_ne_zero (by omega))) x
    have hstep : ContDiff ℝ ((m + (n + 1) : ℕ) : WithTop ℕ∞) (CoordSobolev.coordDerivX j w) := by
      refine contDiff_coordDerivX_natOrder j ?_
      have : (m + (n + 1) + 1 : ℕ) = (m + 1 + (n + 1) : ℕ) := by omega
      rwa [this]
    have hstepper : PeriodicX2pi (CoordSobolev.coordDerivX j w) :=
      periodicX2pi_coordDerivX j hper hdiff
    have := ih n hstep hstepper
    rwa [← Function.iterate_succ_apply] at this

/-! ## The iterated position multiplier on `boxCoeff` -/

/-- **The position multiplier, iterated.**

    boxCoeff (∂_{x_j}^m w) k = (i k_j)^m · boxCoeff w k .

Each step is `Limit.boxCoeff_coordDerivX`, whose hypotheses (continuity, periodicity, everywhere
differentiability, continuity of the derivative) are all free from `C^{m+1}` regularity and
periodicity — **no dominating function appears**, which is what makes the position-only argument
cheaper than the mixed one.

Regime: every `d`, `j`, `k`, `m`; `w` of class `C^{m+1}` and `2π`-periodic. -/
theorem boxCoeff_iterate_coordDerivX (j : Fin d) :
    ∀ (m : ℕ) {w : X d → ℂ}, ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) w → PeriodicX2pi w →
      ∀ k : LatticeVec d,
        boxCoeff ((CoordSobolev.coordDerivX j)^[m] w) k
          = (Complex.I * ((k j : ℝ) : ℂ)) ^ m * boxCoeff w k := by
  intro m
  induction m with
  | zero => intro w _ _ k; simp
  | succ m ih =>
    intro w hw hper k
    have hw2 : ContDiff ℝ ((m + 2 : ℕ) : WithTop ℕ∞) w := by
      have hm : (m + 1 + 1 : ℕ) = (m + 2 : ℕ) := by omega
      rwa [hm] at hw
    -- the inner `m`-fold derivative is `C²`, hence `C¹` with a continuous derivative
    have hwm : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) ((CoordSobolev.coordDerivX j)^[m] w) :=
      contDiff_iterate_coordDerivX_natOrder j m 2 hw2
    have hpm : PeriodicX2pi ((CoordSobolev.coordDerivX j)^[m] w) := by
      refine periodicX2pi_iterate_coordDerivX j m 1 ?_ hper
      have hm : (m + (1 + 1) : ℕ) = (m + 2 : ℕ) := by omega
      rw [hm]
      exact hw2
    have hcont : Continuous ((CoordSobolev.coordDerivX j)^[m] w) := hwm.continuous
    have hdiff : ∀ x : X d, DifferentiableAt ℝ ((CoordSobolev.coordDerivX j)^[m] w) x :=
      fun x => (hwm.differentiable (contDiffOrder_ne_zero (by omega))) x
    have hdcont : Continuous
        (CoordSobolev.coordDerivX j ((CoordSobolev.coordDerivX j)^[m] w)) := by
      have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
          (CoordSobolev.coordDerivX j ((CoordSobolev.coordDerivX j)^[m] w)) := by
        refine contDiff_coordDerivX_natOrder j (n := 1) ?_
        have hm : (1 + 1 : ℕ) = (2 : ℕ) := by omega
        rw [hm]
        exact hwm
      exact h1.continuous
    have hstep := boxCoeff_coordDerivX j hcont hpm hdiff hdcont k
    have hiter : (CoordSobolev.coordDerivX j)^[m + 1] w
        = CoordSobolev.coordDerivX j ((CoordSobolev.coordDerivX j)^[m] w) :=
      Function.iterate_succ_apply' _ _ _
    rw [hiter, hstep, ih (w := w) (hw2.of_le (contDiffOrder_le (by omega))) hper k]
    ring

/-! ## The weighted coefficient bound -/

/-- The bracket of a lattice mode, bounded by pure coordinate powers — `Limit.mixedBracket` at
velocity frequency `0`. -/
theorem latticeBracket_pow_le_sum_coord_pow (N : ℕ) (k : LatticeVec d) :
    latticeBracket k ^ (2 * N : ℕ)
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N *
        (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N))
          + ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N)) := by
  have hle : latticeBracket k ≤ mixedBracket k (0 : EuclideanSpace ℝ (Fin d)) :=
    Background.latticeBracket_le_mixedBracket k (0 : EuclideanSpace ℝ (Fin d))
  have hnn : (0 : ℝ) ≤ latticeBracket k := le_trans zero_le_one (one_le_latticeBracket k)
  refine le_trans (pow_le_pow_left₀ hnn hle (2 * N)) ?_
  exact mixedBracket_pow_le_sum_coord_pow N k (0 : EuclideanSpace ℝ (Fin d))

/-- **The weighted coefficient bound.**

    ⟨k⟩^{2N} · ‖boxCoeff w k‖
      ≤ (1 + 2d)^N · boxCoeffConst d · ( ∫_{Q_d}‖w‖ + ∑_j ∫_{Q_d}‖∂_{x_j}^{2N} w‖ ) ,

uniformly in `k`.  This is `Limit.mixedBracket_pow_mul_norm_physCoeff_le`'s argument with the
velocity variable absent, hence with no dominating function anywhere.

Regime: every `d`, `N`, `k`; `w` of class `C^{2N+1}` and `2π`-periodic. -/
theorem latticeBracket_pow_mul_norm_boxCoeff_le (N : ℕ) (hN : 1 ≤ N) {w : X d → ℂ}
    (hw : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) w) (hper : PeriodicX2pi w)
    (k : LatticeVec d) :
    latticeBracket k ^ (2 * N : ℕ) * ‖boxCoeff w k‖
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d *
        ((∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w x‖)
          + ∑ j : Fin d, ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
              ‖(CoordSobolev.coordDerivX j)^[2 * N] w x‖) := by
  classical
  have hA0 : (0 : ℝ) ≤ ‖boxCoeff w k‖ := norm_nonneg _
  have hC0 : (0 : ℝ) ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N := by positivity
  have h0 : ‖boxCoeff w k‖
      ≤ boxCoeffConst d * ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w x‖ :=
    norm_boxCoeff_le w k
  have hcoord : ∀ j : Fin d,
      ((k j : ℝ)) ^ (2 * N) * ‖boxCoeff w k‖
        ≤ boxCoeffConst d * ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            ‖(CoordSobolev.coordDerivX j)^[2 * N] w x‖ := by
    intro j
    have hmul := boxCoeff_iterate_coordDerivX j (2 * N) (w := w) hw hper k
    have hnorm : ‖boxCoeff ((CoordSobolev.coordDerivX j)^[2 * N] w) k‖
        = ((k j : ℝ)) ^ (2 * N) * ‖boxCoeff w k‖ := by
      rw [hmul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      congr 1
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [← hnorm]
    exact norm_boxCoeff_le _ k
  have hsum : (∑ j : Fin d, ((k j : ℝ)) ^ (2 * N)) * ‖boxCoeff w k‖
      ≤ boxCoeffConst d * ∑ j : Fin d,
          ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            ‖(CoordSobolev.coordDerivX j)^[2 * N] w x‖ := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hcoord j
  have hzero : (∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N)) * ‖boxCoeff w k‖
      ≤ 0 := by
    have : ∀ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N) * ‖boxCoeff w k‖
        = ((0 : ℝ)) ^ (2 * N) * ‖boxCoeff w k‖ := by
      intro i
      norm_num
    rw [Finset.sum_mul]
    refine le_of_eq ?_
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [this i, zero_pow (by omega), zero_mul]
  have hgroup : (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N))
        + ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N)) * ‖boxCoeff w k‖
      ≤ boxCoeffConst d *
        ((∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w x‖)
          + ∑ j : Fin d, ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
              ‖(CoordSobolev.coordDerivX j)^[2 * N] w x‖) := by
    have hexp : (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N))
          + ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N)) * ‖boxCoeff w k‖
        = ‖boxCoeff w k‖ + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) * ‖boxCoeff w k‖
          + (∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N)) * ‖boxCoeff w k‖ := by
      ring
    rw [hexp, mul_add]
    linarith
  calc latticeBracket k ^ (2 * N : ℕ) * ‖boxCoeff w k‖
      ≤ (((1 + 2 * d : ℕ) : ℝ) ^ N *
          (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N))
            + ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N))) * ‖boxCoeff w k‖ :=
        mul_le_mul_of_nonneg_right (latticeBracket_pow_le_sum_coord_pow N k) hA0
    _ = ((1 + 2 * d : ℕ) : ℝ) ^ N *
          ((1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N))
            + ∑ i : Fin d, ((0 : EuclideanSpace ℝ (Fin d)) i) ^ (2 * N)) * ‖boxCoeff w k‖) := by
        ring
    _ ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * (boxCoeffConst d *
          ((∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w x‖)
            + ∑ j : Fin d, ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
                ‖(CoordSobolev.coordDerivX j)^[2 * N] w x‖)) :=
        mul_le_mul_of_nonneg_left hgroup hC0
    _ = ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d *
          ((∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w x‖)
            + ∑ j : Fin d, ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
                ‖(CoordSobolev.coordDerivX j)^[2 * N] w x‖) := by
        ring

/-! ## The sup bound -/

/-- The constant of the position sup bound: the mode normalization, the bracket constant of the
coefficient bound, and the lattice `p`-series `∑_k ⟨k⟩^{-2N}`.  Named with its own nonnegativity
lemma rather than inlined (`AGENTS.md`). -/
def positionSupConst (d N : ℕ) : ℝ :=
  fourierModeNormalization d * (((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d)
    * ∑' k : LatticeVec d, latticeBracket k ^ (-(2 * N : ℝ))

theorem positionSupConst_nonneg (d N : ℕ) : 0 ≤ positionSupConst d N := by
  have h1 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have h2 : (0 : ℝ) ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d :=
    mul_nonneg (by positivity) (boxCoeffConst_nonneg d)
  have h3 : (0 : ℝ) ≤ ∑' k : LatticeVec d, latticeBracket k ^ (-(2 * N : ℝ)) :=
    tsum_nonneg fun k => Real.rpow_nonneg
      (le_trans zero_le_one (one_le_latticeBracket k)) _
  rw [positionSupConst]
  positivity

/-- The lattice `p`-series, in the `npow` spelling the coefficient bound produces. -/
theorem summable_latticeBracket_npow_inv (N : ℕ) (hN : d < 2 * N) :
    Summable fun k : LatticeVec d => (latticeBracket k ^ (2 * N : ℕ))⁻¹ := by
  have hd : (d : ℝ) < (2 * N : ℝ) := by exact_mod_cast hN
  have hsum := summable_latticeBracket_rpow_neg_of_lt (d := d) (q0 := (2 * N : ℝ)) hd
  refine hsum.congr fun k => ?_
  have hpos : (0 : ℝ) < latticeBracket k := lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hcast : (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, Real.rpow_neg hpos.le, Real.rpow_natCast]

/-- **The position sup bound.**

    ‖w x‖ ≤ C_{d,N} · ( ∫_{Q_d}‖w‖ + ∑_j ∫_{Q_d}‖∂_{x_j}^{2N} w‖ ) ,

uniformly in `x`, for a `2π`-periodic `w` of class `C^{2N+1}` and `d < 2N`.

This is the `x`-uniform envelope every domination hypothesis of the physical uniqueness argument
needs, and blueprint amendment A5 recorded as unavailable.  The route is the coefficient bound
`latticeBracket_pow_mul_norm_boxCoeff_le` plus the lattice `p`-series, which makes the Fourier
series absolutely convergent; `Limit.hasSum_boxCoeff_fourierMode` then returns `w` itself.

Regime: every `d`, every `N` with `1 ≤ N` and `d < 2N`, every `x`. -/
theorem norm_le_positionSupConst_mul (N : ℕ) (hN1 : 1 ≤ N) (hN : d < 2 * N) {w : X d → ℂ}
    (hw : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) w) (hper : PeriodicX2pi w) (x : X d) :
    ‖w x‖ ≤ positionSupConst d N *
      ((∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w y‖)
        + ∑ j : Fin d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            ‖(CoordSobolev.coordDerivX j)^[2 * N] w y‖) := by
  classical
  set A : ℝ := (∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w y‖)
    + ∑ j : Fin d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖(CoordSobolev.coordDerivX j)^[2 * N] w y‖ with hA
  set C1 : ℝ := ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d with hC1
  have hC1nn : (0 : ℝ) ≤ C1 := by
    rw [hC1]
    exact mul_nonneg (by positivity) (boxCoeffConst_nonneg d)
  have hAnn : (0 : ℝ) ≤ A := by
    rw [hA]
    have h1 : (0 : ℝ) ≤ ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w y‖ :=
      integral_nonneg fun y => norm_nonneg _
    have h2 : (0 : ℝ) ≤ ∑ j : Fin d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖(CoordSobolev.coordDerivX j)^[2 * N] w y‖ :=
      Finset.sum_nonneg fun j _ => integral_nonneg fun y => norm_nonneg _
    linarith
  -- the pointwise coefficient decay
  have hdecay : ∀ k : LatticeVec d,
      ‖boxCoeff w k‖ ≤ C1 * A * (latticeBracket k ^ (2 * N : ℕ))⁻¹ := by
    intro k
    have hpos : (0 : ℝ) < latticeBracket k ^ (2 * N : ℕ) := by
      have h1 : (0 : ℝ) < latticeBracket k :=
        lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
      positivity
    have hmain := latticeBracket_pow_mul_norm_boxCoeff_le N hN1 hw hper k
    rw [← hA, ← hC1] at hmain
    rw [le_mul_inv_iff₀ hpos]
    linarith [hmain]
  -- absolute summability of the coefficients
  have hsummable : Summable fun k : LatticeVec d => ‖boxCoeff w k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdecay ?_
    exact (summable_latticeBracket_npow_inv N hN).mul_left (C1 * A)
  -- the Fourier series returns `w`
  have hcont : Continuous w := hw.continuous
  have hHS := hasSum_boxCoeff_fourierMode hcont hper hsummable x
  have hnormterm : ∀ k : LatticeVec d,
      ‖boxCoeff w k * fourierMode k x‖
        = fourierModeNormalization d * ‖boxCoeff w k‖ := by
    intro k
    rw [norm_mul, fourierMode_eq_latticeChar, norm_mul, norm_latticeChar, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (fourierModeNormalization_nonneg d)]
    ring
  have hsumterm : Summable fun k : LatticeVec d => ‖boxCoeff w k * fourierMode k x‖ := by
    refine (hsummable.mul_left (fourierModeNormalization d)).congr fun k => ?_
    rw [hnormterm k]
  calc ‖w x‖ = ‖∑' k : LatticeVec d, boxCoeff w k * fourierMode k x‖ := by rw [hHS.tsum_eq]
    _ ≤ ∑' k : LatticeVec d, ‖boxCoeff w k * fourierMode k x‖ :=
        norm_tsum_le_tsum_norm hsumterm
    _ = ∑' k : LatticeVec d, fourierModeNormalization d * ‖boxCoeff w k‖ :=
        tsum_congr hnormterm
    _ = fourierModeNormalization d * ∑' k : LatticeVec d, ‖boxCoeff w k‖ := tsum_mul_left
    _ ≤ fourierModeNormalization d *
          ∑' k : LatticeVec d, C1 * A * (latticeBracket k ^ (2 * N : ℕ))⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (fourierModeNormalization_nonneg d)
        exact hsummable.tsum_le_tsum hdecay
          ((summable_latticeBracket_npow_inv N hN).mul_left (C1 * A))
    _ = fourierModeNormalization d *
          (C1 * A * ∑' k : LatticeVec d, (latticeBracket k ^ (2 * N : ℕ))⁻¹) := by
        rw [tsum_mul_left]
    _ = positionSupConst d N * A := by
        have hrw : (∑' k : LatticeVec d, (latticeBracket k ^ (2 * N : ℕ))⁻¹)
            = ∑' k : LatticeVec d, latticeBracket k ^ (-(2 * N : ℝ)) := by
          refine tsum_congr fun k => ?_
          have hpos : (0 : ℝ) < latticeBracket k :=
            lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
          have hcast : (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) := by
            push_cast
            ring
          rw [hcast, Real.rpow_neg hpos.le, Real.rpow_natCast]
        rw [hrw, positionSupConst, hC1]
        ring

/-! ## The fibrewise form -/

/-- **The position sup bound, fibrewise in the velocity** — the shape
`Limit.PositionMultiplierHyp`'s dominating functions are built from.  `Limit.iteratedPositionDeriv`
is *definitionally* the iterate of `CoordSobolev.coordDerivX` on the position fibre, so this is the
previous theorem with no extra content.

Regime: every `d`, `N` with `1 ≤ N`, `d < 2N`, every `x`, `v`; `u` fibrewise `C^{2N+1}` and
`2π`-periodic in position. -/
theorem norm_le_positionSupConst_mul_fibre (N : ℕ) (hN1 : 1 ≤ N) (hN : d < 2 * N)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖u x v‖ ≤ positionSupConst d N *
      ((∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, ‖u y v‖)
        + ∑ j : Fin d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
            ‖iteratedPositionDeriv j (2 * N) u y v‖) :=
  norm_le_positionSupConst_mul N hN1 hN (hu v) (hper v) x

end

end Limit

end LandauDamping
