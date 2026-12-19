import LandauDamping.Gevrey.XastBridge.Bridge
import LandauDamping.Base.GevreySymbol.MomentSup
import LandauDamping.Gevrey.CarrierDomination

/-!
# `lem:P14-Xast-domination` — `‖𝖡(t,∇)(v^α ·)‖_{L²} ≲ ‖·‖_{X_*}`, uniformly in `t`

The converse direction of `Gevrey/CarrierDomination.lean`. There the bootstrap energy dominates
the carrier norm; here the **bootstrap weight applied to a velocity moment** is dominated by the
carrier norm, with a `t`-independent constant. That is what makes the bootstrap quantities finite
on `X_*` data, and it is the one estimate `sec:P14-conv` needs across the seam in this direction.

## The four steps, each with a landed engine

Write `μ = e^{r_*⟨k,η⟩^{s_*}}` for the `X_*` weight and `𝖡(t,·)` for the bootstrap weight.

1. **Leibniz against `μ⁻¹`.** `∂^α_η ĥ_k = ∂^α_η (μ^{-1}·(μ ĥ_k))`, and
   `FieldTrace.norm_iteratedCoordDerivX_weightMul_le` at `Ψ := μ⁻¹` gives, pointwise,
   `‖a α (k,η)‖ ≤ (iicCard d q · 2^q · symbolDerivConst q (−r_*) s_* 0) · μ(k,η)^{-1}
   · ∑_{|γ|≤q} ‖b γ (k,η)‖`.
   `μ⁻¹` is `sobolevGevreyWeight 0 (−r_*) s_*` — a **negative** Gevrey rate, which is exactly what
   blueprint item 18 (`rem:P14-sign`) generalized `psiSup` to allow.
2. **The bridge.** Multiplying by `𝖡(t,k,η) ≥ 0` and applying `symbolB_mul_muInv_le` replaces
   `𝖡·μ⁻¹` by the `t`-uniform constant `bridgeConst`.
3. **Chebyshev.** `(∑_{γ ∈ S} x_γ)² ≤ (card S)·∑_{γ ∈ S} x_γ²`, the landed
   `sq_sum_le_card_mul_sum_sq`, at the cost of the `√(card S)` in `xastDomConst`.
4. **Square, `∑'_k`, `∫⁻_η`, `toReal`, `√`.** The `γ`-sum commutes out of the fibre integral and
   each `∑'_k ∫ ‖b γ‖²` is one nonnegative summand of the `X_*` square.

Step 4 is the `k`-summed analogue of `FieldTrace.sqrt_integral_norm_iteratedCoordDerivX_sq_le`,
in the `ℝ≥0∞`/`weightedCoeffSq` spelling rather than the Bochner one.

## Three hypotheses that are not decoration

* `hname` names `a α` as `∂^α_η(μ^{-1}·(μ ĥ_k))`. It is **not** `IsVelocityMomentFamily a`: the
  Leibniz engine's own `hvel` names the moment family of the *weighted* field `b`, whereas `a`
  is the moment family of the un-weighted one. Blueprint risk 2 anticipated exactly this and its
  fallback (define `a` and carry `i^{|α|}`) is what `hname` states, as an equation rather than a
  definition so that no `L²`-membership of `v^α h` is assumed.
* `hmeas` is needed because step 4 pulls a **finite sum out of a lower Lebesgue integral**, and
  `∫⁻` is *superadditive* without measurability (`AnalysisBase`'s own `CoeffSq` docstring says
  so). Per-`k`, `volume`-a.e.-in-`η` is the weakest shape that discharges it. On the abstract
  coefficient side it is the honest hypothesis; on the **carrier** side it is derivable from
  `hbF` and is carried only for want of the product-measure slicing API — register entry
  `DEBT-P14-xastdom-hmeas`.
* `hfin` is the junk-value guard `FieldTrace.fiber_sup_le_moment_sum` documents at length, one
  layer up: `gevreyNormB` is `√((·).toReal)` and `toReal ⊤ = 0`, so an infinite right-hand side
  would collapse to `0` while the left-hand side does not. On the carrier side it is discharged
  from `parseval_mixed`, so `gevreyNormB_le_xastNorm` does not carry it.

## The carrier side and `MATH-torus-instance`

`gevreyNormB_le_xastNorm` takes the cylinder-side moment family `F` with
`hF : ‖A_γ x‖ = ‖F γ‖`, an equation between **real numbers**. That is `CarrierDomination.lean`'s
idiom, copied verbatim: `RegularizedVP.Aalpha`'s codomain and `CylinderL2 d d` differ by a
`MeasureSpace UnitAddCircle` instance argument, so a term identity does not typecheck while the
norm equation does. It becomes `fun _ _ => rfl` once the instance paths are unified and owes no
mathematics.
-/

open MeasureTheory CylinderFourier CoordSobolev FieldTrace Geometry MultiIndex PeriodicBox
open scoped ContDiff ENNReal

namespace LandauDamping

variable {d : ℕ}

/-! ## The domination constant -/

/-- **The constant of `lem:P14-Xast-domination`.**

`xastDomConst = (iicCard d q · 2^q · symbolDerivConst q (−r_*) s_* 0) · Ξ_br · √(card{|γ| ≤ q})`.

The tex displays `C_br(α) = Ξ_M^μ·2^{|α|}·Ξ_br`. The first factor here is the constant the
**landed** Leibniz lemma `FieldTrace.norm_iteratedCoordDerivX_weightMul_le` produces (it carries
`iicCard d q`, the number of Leibniz terms, rather than the tex's `2^{|α|}`), and the last is the
Chebyshev factor step 3 costs. Both are larger than the tex's; flag F4 of the packet disclaims
sharpness of this constant. -/
noncomputable def xastDomConst (d q : ℕ) (P : LDParameters d) (rstar sstar : ℝ) : ℝ :=
  ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
    * bridgeConst P rstar sstar * Real.sqrt ((multiIndexLeDeg d q).card : ℝ)

/-- `xastDomConst > 0`. Inherits `bridgeConst_pos`'s added `0 < sstar` (see `bridgeConst_pos`). -/
theorem xastDomConst_pos (d q : ℕ) (P : LDParameters d) (rstar sstar : ℝ) (hr : 0 < rstar)
    (hs : 0 < sstar) : 0 < xastDomConst d q P rstar sstar := by
  have hI : (0 : ℝ) < (iicCard d q : ℝ) := Nat.cast_pos.mpr (iicCard_pos d q)
  have hS : (0 : ℝ) < symbolDerivConst q (-rstar) sstar 0 := symbolDerivConst_pos q _ _ _
  have hB : (0 : ℝ) < bridgeConst P rstar sstar := bridgeConst_pos P rstar sstar hr hs
  have hN : (0 : ℝ) < ((multiIndexLeDeg d q).card : ℝ) :=
    Nat.cast_pos.mpr (card_multiIndexLeDeg_pos d q)
  rw [xastDomConst]
  exact mul_pos (mul_pos (mul_pos (mul_pos hI (by positivity)) hS) hB) (Real.sqrt_pos.mpr hN)

/-! ## The coefficient side -/

/-- **`lem:P14-Xast-domination`, coefficient side.**

`gevreyNormB P t (a α) ≤ xastDomConst · √(∑_{|γ| ≤ q} 𝓜(b γ))`, uniformly in `t ≥ 0` and in
`|α| ≤ q`, where `𝓜 = weightedCoeffSq 1` is the unweighted coefficient square — i.e. the square
of the `X_*` norm's `γ`-summand under mixed Plancherel at constant `1`.

See the module docstring for `hname`, `hmeas` and `hfin`. -/
theorem gevreyNormB_le_xastMoments (P : LDParameters d) {rstar sstar : ℝ} (hr : 0 < rstar)
    (hss : P.s < sstar) (hss1 : sstar ≤ 1) (q : ℕ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) (hvel : IsVelocityMomentFamily b)
    (hsm : ∀ k : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 k (xToEuclidean ζ)))
    (hname : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      iteratedCoordDerivX β (fun ζ : X d =>
          ((sobolevGevreyWeight 0 (-rstar) sstar k (xToEuclidean ζ) : ℝ) : ℂ)
            * b 0 k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, β i) * a β (k, xToEuclidean ζ))
    (hmeas : ∀ γ ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      AEMeasurable (b γ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ γ ∈ multiIndexLeDeg d q,
      weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ)) ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d q) :
    gevreyNormB P t (a α)
      ≤ xastDomConst d q P rstar sstar
          * Real.sqrt (∑ γ ∈ multiIndexLeDeg d q,
              (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal) := by
  have hsstpos : (0 : ℝ) < sstar := (s_pos P).trans hss
  have hXi0 : (0 : ℝ) ≤ bridgeConst P rstar sstar :=
    (bridgeConst_pos P rstar sstar hr hsstpos).le
  have hK0 : (0 : ℝ) ≤ (iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (symbolDerivConst_pos q (-rstar) sstar 0).le
  have hB0 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (0 : ℝ) ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
    fun k η => sobolevGevreyWeight_nonneg _ _ _ _ _
  -- Steps 1–2: the Leibniz bound, then the bridge, pointwise in `(k, η)`
  have hptA : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a α (k, η)‖
        ≤ ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
            * bridgeConst P rstar sstar * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ := by
    intro k η
    have hζ : xToEuclidean (euclideanToX η) = η := xToEuclidean_euclideanToX η
    have hleib := norm_iteratedCoordDerivX_weightMul_le (mu := -rstar) (p := sstar) (r := 0)
      hss1 q b hvel k (CoordSobolev.contDiff_nat_of_infty (hsm k) (q + 2)) hα (euclideanToX η)
    have hLHS : ‖iteratedCoordDerivX α (fun ζ : X d =>
          ((sobolevGevreyWeight 0 (-rstar) sstar k (xToEuclidean ζ) : ℝ) : ℂ)
            * b 0 k (xToEuclidean ζ)) (euclideanToX η)‖ = ‖a α (k, η)‖ := by
      rw [hname α k]
      simp only [hζ, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [hLHS, hζ, ← Finset.mul_sum] at hleib
    -- the bridge, in the `sobolevGevreyWeight 0 (-r_*) s_*` spelling of `μ⁻¹`
    have hbr : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
        * sobolevGevreyWeight 0 (-rstar) sstar k η ≤ bridgeConst P rstar sstar := by
      have h := symbolB_mul_muInv_le P hr hss hss1 ht k η
      rwa [sobolevGevreyWeight_inv, neg_zero] at h
    have hsum0 : (0 : ℝ) ≤ ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a α (k, η)‖
        ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
            * (((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                * (sobolevGevreyWeight 0 (-rstar) sstar k η
                    * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖)) :=
          mul_le_mul_of_nonneg_left hleib (hB0 k η)
      _ = ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
            * (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * sobolevGevreyWeight 0 (-rstar) sstar k η)
            * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ := by ring
      _ ≤ ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
            * bridgeConst P rstar sstar * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr hK0) hsum0
  -- Step 3: square and Chebyshev
  have hptB : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η ^ 2 * ‖a α (k, η)‖ ^ 2
        ≤ ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
            * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ ^ 2 := by
    intro k η
    have h2 := pow_le_pow_left₀ (mul_nonneg (hB0 k η) (norm_nonneg _)) (hptA k η) 2
    have h3 : (∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖) ^ 2
        ≤ ((multiIndexLeDeg d q).card : ℝ) * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    calc sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η ^ 2 * ‖a α (k, η)‖ ^ 2
        = (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a α (k, η)‖) ^ 2 := by ring
      _ ≤ (((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
              * bridgeConst P rstar sstar) ^ 2
            * (∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖) ^ 2 := by
          rw [← mul_pow]; exact h2
      _ ≤ (((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
              * bridgeConst P rstar sstar) ^ 2
            * (((multiIndexLeDeg d q).card : ℝ) * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
            * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ ^ 2 := by ring
  -- Step 4: `∑' k`, `∫⁻ η`
  have hcnn : (0 : ℝ) ≤ ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
      * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ)) := by positivity
  have hone : ∀ γ : Fin d → ℕ, weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))
      = ∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖b γ k η‖ₑ ^ 2 :=
    fun γ => weightedCoeffSq_one _
  have hE : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (a α)
      ≤ ENNReal.ofReal ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
            * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
          * ∑ γ ∈ multiIndexLeDeg d q,
              weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ)) := by
    have h1 : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (a α)
        ≤ ∑' k : Fin d → ℤ,
            ENNReal.ofReal ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                  * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
              * ∑ γ ∈ multiIndexLeDeg d q,
                  ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖b γ k η‖ₑ ^ 2 := by
      rw [weightedCoeffSq]
      refine ENNReal.tsum_le_tsum fun k => ?_
      have hstep : ∀ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) ^ 2
              * ‖a α (k, η)‖ₑ ^ 2
            ≤ ENNReal.ofReal ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                  * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
                * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ₑ ^ 2 := by
        intro η
        have hL : ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η) ^ 2
              * ‖a α (k, η)‖ₑ ^ 2
            = ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η ^ 2
                * ‖a α (k, η)‖ ^ 2) := by
          rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_pow (hB0 k η), ← ENNReal.ofReal_mul (sq_nonneg _)]
        have hR : ENNReal.ofReal
              ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                  * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
              * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ₑ ^ 2
            = ENNReal.ofReal
                (((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
                    * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
                  * ∑ γ ∈ multiIndexLeDeg d q, ‖b γ k η‖ ^ 2) := by
          rw [ENNReal.ofReal_mul hcnn,
            ENNReal.ofReal_sum_of_nonneg (fun γ _ => sq_nonneg _)]
          simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
        rw [hL, hR]
        exact ENNReal.ofReal_le_ofReal (hptB k η)
      refine le_trans (lintegral_mono hstep) (le_of_eq ?_)
      rw [lintegral_const_mul' _ _ (by finiteness),
        lintegral_finsetSum' _ (fun γ hγ => (((hmeas γ hγ k).enorm).pow_const 2))]
    refine h1.trans (le_of_eq ?_)
    simp only [hone]
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  -- back to `ℝ`, and the square root
  have hTfin : (∑ γ ∈ multiIndexLeDeg d q,
      weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin
  have htoReal : (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (a α)).toReal
      ≤ ((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
              * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
          * ∑ γ ∈ multiIndexLeDeg d q,
              (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal := by
    refine le_trans (ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hTfin) hE) ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcnn, ENNReal.toReal_sum hfin]
  rw [gevreyNormB_def, xastDomConst]
  calc Real.sqrt
        (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (a α)).toReal
      ≤ Real.sqrt (((((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
              * bridgeConst P rstar sstar) ^ 2 * ((multiIndexLeDeg d q).card : ℝ))
            * ∑ γ ∈ multiIndexLeDeg d q,
                (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal) :=
        Real.sqrt_le_sqrt htoReal
    _ = ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q (-rstar) sstar 0)
          * bridgeConst P rstar sstar * Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
          * Real.sqrt (∑ γ ∈ multiIndexLeDeg d q,
              (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal) := by
        rw [Real.sqrt_mul hcnn, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hK0 hXi0)]

/-! ## The carrier side -/

/-- **`lem:P14-Xast-domination`, carrier side** — the converse of
`xast_normSq_le_sum_gevreyNormB_sq`.

`gevreyNormB P t (a α) ≤ xastDomConst · ‖x‖_{X_*}`, uniformly in `t ≥ 0` and `|α| ≤ q ≤ M`.

`hF` is the `MATH-torus-instance` bridge, in `CarrierDomination.lean`'s exact shape. -/
theorem gevreyNormB_le_xastNorm (P : LDParameters d) {rstar sstar : ℝ} (hr : 0 < rstar)
    (hss : P.s < sstar) (hss1 : sstar ≤ 1) {M q : ℕ} (hqM : q ≤ M)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) (hvel : IsVelocityMomentFamily b)
    (hsm : ∀ k : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 k (xToEuclidean ζ)))
    (hname : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      iteratedCoordDerivX β (fun ζ : X d =>
          ((sobolevGevreyWeight 0 (-rstar) sstar k (xToEuclidean ζ) : ℝ) : ℂ)
            * b 0 k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, β i) * a β (k, xToEuclidean ζ))
    (hmeas : ∀ γ ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      AEMeasurable (b γ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x : Lp ℂ 2 (RegularizedVP.muXast d M)) (F : (Fin d → ℕ) → CylinderL2 d d)
    (hF : ∀ γ ∈ RegularizedVP.Aindex d M, ‖RegularizedVP.Aalpha d M γ x‖ = ‖F γ‖)
    (hbF : ∀ γ, b γ = coeffFieldOf (F γ))
    {t : ℝ} (ht : 0 ≤ t) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d q) :
    gevreyNormB P t (a α) ≤ xastDomConst d q P rstar sstar * ‖x‖ := by
  have hsstpos : (0 : ℝ) < sstar := (s_pos P).trans hss
  -- mixed Plancherel at constant `1`: each coefficient square is a cylinder norm square
  have hsq : ∀ γ : Fin d → ℕ,
      weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ)) = ‖F γ‖ₑ ^ 2 := by
    intro γ
    rw [hbF γ]
    exact parseval_mixed (F γ)
  have hfin : ∀ γ ∈ multiIndexLeDeg d q,
      weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ)) ≠ ⊤ := by
    intro γ _
    rw [hsq γ]
    finiteness
  have htoRealEq : ∀ γ : Fin d → ℕ,
      (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal = ‖F γ‖ ^ 2 := by
    intro γ
    rw [hsq γ, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.toReal_ofReal (by positivity)]
  -- `q ≤ M` makes the moment sum a sub-collection of the carrier's own decomposition
  have hsub : multiIndexLeDeg d q ⊆ RegularizedVP.Aindex d M := fun γ hγ =>
    RegularizedVP.mem_Aindex.mpr ((mem_multiIndexLeDeg.mp hγ).trans hqM)
  have hsum : ∑ γ ∈ multiIndexLeDeg d q,
      (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal ≤ ‖x‖ ^ 2 := by
    have hEq : ∀ γ ∈ multiIndexLeDeg d q,
        (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal
          = ‖RegularizedVP.Aalpha d M γ x‖ ^ 2 := by
      intro γ hγ
      rw [htoRealEq γ, ← hF γ (hsub hγ)]
    rw [RegularizedVP.norm_sq_eq_sum_norm_Aalpha_sq, Finset.sum_congr rfl hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  refine le_trans
    (gevreyNormB_le_xastMoments P hr hss hss1 q b a hvel hsm hname hmeas hfin ht hα) ?_
  refine mul_le_mul_of_nonneg_left ?_ (xastDomConst_pos d q P rstar sstar hr hsstpos).le
  calc Real.sqrt (∑ γ ∈ multiIndexLeDeg d q,
        (weightedCoeffSq (1 : MixedWeight d d) (mixedCoeffUncurry (b γ))).toReal)
      ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

/-- **`P16a` item 8b — `gevreyNormB_le_xastNorm` with the instance-diamond hypothesis gone.**

The moment family is the carrier element's own graph images, `b := fun γ => coeffFieldOf
(Aalpha d M γ x)`, at which both bridging inputs `hF` and `hbF` are `rfl`. Before `P16a` item 1
that instantiation did not typecheck at all: `Aalpha`'s codomain and `CylinderL2 d d` differed
by a `MeasureSpace UnitAddCircle` instance argument (`MATH-torus-instance`, now closed). What
remains — `hvel`, `hsm`, `hname`, `hmeas` — is the genuine naming/regularity content of
`lem:P14-Xast-domination` and is untouched. -/
theorem gevreyNormB_le_xastNorm_of_carrier (P : LDParameters d) {rstar sstar : ℝ}
    (hr : 0 < rstar) (hss : P.s < sstar) (hss1 : sstar ≤ 1) {M q : ℕ} (hqM : q ≤ M)
    (x : Lp ℂ 2 (RegularizedVP.muXast d M))
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hvel : IsVelocityMomentFamily (fun γ => coeffFieldOf (RegularizedVP.Aalpha d M γ x)))
    (hsm : ∀ k : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d =>
      coeffFieldOf (RegularizedVP.Aalpha d M 0 x) k (xToEuclidean ζ)))
    (hname : ∀ (β : Fin d → ℕ) (k : LatticeVec d),
      iteratedCoordDerivX β (fun ζ : X d =>
          ((sobolevGevreyWeight 0 (-rstar) sstar k (xToEuclidean ζ) : ℝ) : ℂ)
            * coeffFieldOf (RegularizedVP.Aalpha d M 0 x) k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, β i) * a β (k, xToEuclidean ζ))
    (hmeas : ∀ γ ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      AEMeasurable (coeffFieldOf (RegularizedVP.Aalpha d M γ x) k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {t : ℝ} (ht : 0 ≤ t) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d q) :
    gevreyNormB P t (a α) ≤ xastDomConst d q P rstar sstar * ‖x‖ :=
  gevreyNormB_le_xastNorm P hr hss hss1 hqM
    (fun γ => coeffFieldOf (RegularizedVP.Aalpha d M γ x)) a hvel hsm hname hmeas x
    (fun γ => RegularizedVP.Aalpha d M γ x) (fun _ _ => rfl) (fun _ => rfl) ht hα

end LandauDamping
