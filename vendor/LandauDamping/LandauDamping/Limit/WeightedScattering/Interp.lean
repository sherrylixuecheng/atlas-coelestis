import LandauDamping.Limit.WeightedScattering.RadiusGap
import LandauDamping.Limit.Scattering

/-!
# R6 Stage 3b — the radius-gap split run at a `ScatteringData` bundle

`WeightedScattering/RadiusGap.lean` proves the split abstractly, at an arbitrary field and an
arbitrary pair of radii. This module runs it at the two objects R6 actually has:

* the **coarse** side is `Limit.scattering`'s difference `f(t) − f_∞`, in the landed unweighted
  `xscatNorm`;
* the **fine** side is `ScatteringData.enerPointwise`, the uniform-in-`t` bound
  `∑_{|α|≤⌊m⌋} gevreyNormB P t (f(t,α)) ≤ 2K_Eε₀` at Sobolev order `σ+1` and radius `λ†(t)`.

The one thing that has to be checked before the two fit together is the **radius hierarchy**:
`enerPointwise` lives at the *moving* radius `λ†(t)`, and the split needs a *fixed* radius above
`λ₂`. `lamInf_le_lam` supplies it — `λ†(t) = λ_∞ + (aδ)·(nonnegative tail integral) ≥ λ_∞` at
every real `t` — and `ass:P01-params`' field `hlam2inf : λ₂ < λ_∞` is exactly the gap the split
spends. Note that **no relation between `λ₁` and `λ_∞` beyond the standing hierarchy is used**,
and in particular the `λ₁ > (3/2)λ₂` of the retired `Limit.damping_modewise` route does not
appear.

## Where the `f_∞` hypotheses come from

`hgevInfFin` and `hgevInf` are the statement that the scattering profile **inherits** the uniform
Gevrey bound. They are hypotheses here and are discharged in
`WeightedScattering/Inherit.lean` by lower semicontinuity of `weightedCoeffSq` along an
a.e.-convergent subsequence of `f(t_n) → f_∞`; the `ℝ≥0∞` convergence clause that that argument
consumes is the one R6 added to `Limit.scattering`.

## Interval and regime

Every `t ≥ 0` and **every** real `R` — the split is available at each, and choosing `R` is the
rate question, settled in `WeightedScattering/Rate.lean`. The cutoff obeys the bundle's standing
`hNscat : N_scat + 1 ≤ ⌊m⌋`.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause; `_formalization/r6_scoping.md` staged
sketch steps 3-4. Register entry `_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`.

## Main theorems

* `Limit.lamInf_le_lam` — `λ_∞ ≤ λ†(t)`, the radius hierarchy the split needs.
* `Limit.gevreyNormBAt_lamInf_le` — each retained moment obeys the uniform bound at the fixed
  radius `λ_∞`.
* `Limit.xscatGevNorm_le_interp` — the split at the bundle, with both sides named.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox

open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The radius hierarchy -/

/-- **`λ_∞ ≤ λ†(t)`, at every real `t`.**

The derivative-first radius is `λ_∞` plus `aδ` times a tail integral of a positive integrand, so
it never falls below `λ_∞`. Same proof as `lam_pos`, kept here rather than in `Parameters.lean`
so that adding it does not force a rebuild of the whole tree; it is a `Parameters`-level fact and
belongs there whenever that file is next touched. -/
theorem lamInf_le_lam (P : LDParameters d) (t : ℝ) : P.lamInf ≤ lam P t := by
  have hterm : 0 ≤ P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) :=
    mul_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (integral_jbr_rpow_Ioi_nonneg P t)
  rw [lam_def]
  linarith

/-- `λ₂ ≤ λ_∞`, the gap the radius split spends. -/
theorem lam2_le_lamInf (P : LDParameters d) : P.lam2 ≤ P.lamInf := P.hlam2inf.le

/-! ## Degree-cutoff monotonicity -/

/-- The admissible multi-index set grows with the degree cutoff. -/
theorem multiIndexLeDeg_subset_of_le (d : ℕ) {N M : ℕ} (h : N ≤ M) :
    multiIndexLeDeg d N ⊆ multiIndexLeDeg d M := by
  intro α hα
  exact mem_multiIndexLeDeg.mpr (le_trans (mem_multiIndexLeDeg.mp hα) h)

/-! ## Finiteness bookkeeping -/

/-- Finiteness of a difference, from finiteness of both terms — `weightedCoeffSq_add_le`'s crude
constant `4` is all that is needed, since only `≠ ⊤` is claimed.

**Bare** coefficient fields, where `CauchyRepair/DiffFamily.lean`'s `weightedCoeffSq_sub_ne_top`
is the same statement for curried `MixedCoeffField`s; the two live in one namespace, so the names
must differ. This is the general one and travels with `PROM-R6-weighted-lsc`. -/
theorem weightedCoeffSq_sub_ne_top_bare {V : MixedWeight d d} (hV : ∀ k, Measurable (V k))
    {a b : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hb : AEStronglyMeasurable b (coeffMeasure d d))
    (hat : weightedCoeffSq V a ≠ ⊤) (hbt : weightedCoeffSq V b ≠ ⊤) :
    weightedCoeffSq V (a - b) ≠ ⊤ := by
  have hle : weightedCoeffSq V (a - b) ≤ 4 * (weightedCoeffSq V a + weightedCoeffSq V b) := by
    have h := weightedCoeffSq_add_le hV ha hb.neg
    rw [weightedCoeffSq_neg] at h
    rw [sub_eq_add_neg]
    exact h
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.mul_ne_top (by finiteness) (ENNReal.add_ne_top.mpr ⟨hat, hbt⟩)

/-- The bare `L²` functional of a `MemLp` field is finite. -/
theorem weightedCoeffSq_zero_ne_top_of_memLp {c : CoeffIndex d d → ℂ}
    (hc : MemLp c 2 (coeffMeasure d d)) :
    weightedCoeffSq (sobolevWeight (0 : ℝ)) c ≠ ⊤ := by
  rw [weightedCoeffSq_zero_eq_eLpNorm_sq hc.aestronglyMeasurable]
  exact ENNReal.pow_ne_top hc.eLpNorm_ne_top

/-- The bundle's Gevrey finiteness `hfinB`, transported down from the moving radius `λ†(t)` to
the fixed radius `λ_∞`. -/
theorem scatteringData_gev_lamInf_ne_top
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) (t : ℝ) (α : Fin d → ℕ) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s)
      (mixedCoeffUncurry (SD.f t α)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (SD.hfinB t α) ?_
  exact weightedCoeffSq_mono_weight
    (fun k η => sobolevGevreyWeight_mono_lam (lamInf_le_lam P t) (P.sigma + 1) P.s k η) _

/-! ## Subadditivity of the fine norm -/

/-- **Subadditivity of `gevreyNormBAt` on a difference**, with the sharp constant `1`. Both
finiteness hypotheses sit on the dominating side. -/
theorem gevreyNormBAt_sub_le (P : LDParameters d) (lam : ℝ) {a b : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hb : AEStronglyMeasurable b (coeffMeasure d d))
    (hat : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lam P.s) a ≠ ⊤)
    (hbt : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lam P.s) b ≠ ⊤) :
    gevreyNormBAt P lam (a - b) ≤ gevreyNormBAt P lam a + gevreyNormBAt P lam b := by
  have hnegt : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lam P.s) (-b) ≠ ⊤ := by
    rwa [weightedCoeffSq_neg]
  have h := coeffNorm_add_le (W := sobolevGevreyWeight (P.sigma + 1) lam P.s)
    (measurable_sobolevGevreyWeight (P.sigma + 1) lam P.s)
    (fun k η => (sobolevGevreyWeight_pos (P.sigma + 1) lam P.s k η).le) ha hb.neg hat hnegt
  rw [gevreyNormBAt_def, gevreyNormBAt_def, gevreyNormBAt_def, sub_eq_add_neg]
  rw [weightedCoeffSq_neg] at h
  exact h

/-! ## The uniform Gevrey bound at the fixed radius -/

/-- **Each retained moment obeys `eq:P15-limit-bounds` individually, at the fixed radius `λ_∞`.**

Two steps from the bundle field `enerPointwise`: a single nonnegative summand is at most the
whole sum (the cutoff `N_scat ≤ ⌊m⌋` is `hNscat`), and `gevreyNormBAt` is monotone in the radius,
with `λ_∞ ≤ λ†(t)`. -/
theorem gevreyNormBAt_lamInf_le
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 ≤ t) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d Nscat) :
    gevreyNormBAt P P.lamInf (mixedCoeffUncurry (SD.f t α)) ≤ 2 * KEner * eps0 := by
  have hsub : multiIndexLeDeg d Nscat ⊆ multiIndexLeDeg d (Nat.floor P.m) :=
    multiIndexLeDeg_subset_of_le d (le_trans (Nat.le_succ Nscat) SD.hNscat)
  have hαm : α ∈ multiIndexLeDeg d (Nat.floor P.m) := hsub hα
  have hone : gevreyNormB P t (mixedCoeffUncurry (SD.f t α))
      ≤ EnergyBootstrap.enerFun P (fun s β => mixedCoeffUncurry (SD.f s β)) t := by
    rw [EnergyBootstrap.enerFun]
    exact Finset.single_le_sum
      (f := fun β => gevreyNormB P t (mixedCoeffUncurry (SD.f t β)))
      (fun β _ => gevreyNormB_nonneg P t _) hαm
  have hmono : gevreyNormBAt P P.lamInf (mixedCoeffUncurry (SD.f t α))
      ≤ gevreyNormBAt P (lam P t) (mixedCoeffUncurry (SD.f t α)) :=
    gevreyNormBAt_mono_lam P (lamInf_le_lam P t) _ (SD.hfinB t α)
  have hB : gevreyNormBAt P (lam P t) (mixedCoeffUncurry (SD.f t α))
      = gevreyNormB P t (mixedCoeffUncurry (SD.f t α)) :=
    (gevreyNormB_eq_gevreyNormBAt P t _).symm
  have := SD.enerPointwise t ht
  rw [hB] at hmono
  linarith

/-! ## The split at the bundle -/

/-- **R6's interpolation, at a `ScatteringData` bundle and a scattering profile.**

    ‖f(t) − f_∞‖_{X_scat,λ₂} ≤ e^{λ₂R}‖f(t) − f_∞‖_{X_scat}
                              + e^{−(λ_∞−λ₂)R}·#{|α|≤N_scat}·(4K_Eε₀)

for **every** real `R`. The first term is what `Limit.scattering` makes small; the second is the
radius-gap tail, with the uniform Gevrey bound of `enerPointwise` (for `f(t)`) and its inherited
counterpart (for `f_∞`) both spent at the fixed radius `λ_∞`.

The cardinality factor is the price of summing a per-index bound; `C` is existentially bound
downstream, so it costs nothing. -/
theorem xscatGevNorm_le_interp
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ} (R : ℝ)
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤)
    (hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
    {t : ℝ} (ht : 0 ≤ t) :
    xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
      ≤ Real.exp (P.lam2 * R)
          * xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        + Real.exp (-((P.lamInf - P.lam2) * R))
          * ((multiIndexLeDeg d Nscat).card * (4 * KEner * eps0)) := by
  classical
  set u : (Fin d → ℕ) → CoeffIndex d d → ℂ :=
    fun α => mixedCoeffUncurry (SD.f t α) - finf α with hudef
  have hmeasu : ∀ α ∈ multiIndexLeDeg d Nscat, AEStronglyMeasurable (u α) (coeffMeasure d d) :=
    fun α _ => (SD.hmeas t α).sub (hmemInf α).aestronglyMeasurable
  have h0 : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevWeight (0 : ℝ)) (u α) ≠ ⊤ := by
    intro α _
    exact weightedCoeffSq_sub_ne_top_bare (measurable_sobolevWeight (0 : ℝ))
      (SD.hmeas t α) (hmemInf α).aestronglyMeasurable (SD.hfin t α)
      (weightedCoeffSq_zero_ne_top_of_memLp (hmemInf α))
  -- the fine functional is finite on the retained range, and junk (but finite) off it
  have h1 : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (u α) ≠ ⊤ := by
    intro α hα
    exact weightedCoeffSq_sub_ne_top_bare
      (measurable_sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s)
      (SD.hmeas t α) (hmemInf α).aestronglyMeasurable
      (scatteringData_gev_lamInf_ne_top SD t α) (hgevInfFin α hα)
  -- per-index bound on the fine norm of the difference
  have hfine : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (u α) ≤ 4 * KEner * eps0 := by
    intro α hα
    have hsub := gevreyNormBAt_sub_le P P.lamInf (SD.hmeas t α)
      (hmemInf α).aestronglyMeasurable (scatteringData_gev_lamInf_ne_top SD t α)
      (hgevInfFin α hα)
    have h₁ := gevreyNormBAt_lamInf_le SD ht hα
    have h₂ := hgevInf α hα
    rw [hudef]
    linarith
  have hsum : ∑ α ∈ multiIndexLeDeg d Nscat, gevreyNormBAt P P.lamInf (u α)
      ≤ (multiIndexLeDeg d Nscat).card * (4 * KEner * eps0) := by
    refine le_trans (Finset.sum_le_sum hfine) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  -- the abstract split, at `λ_hi = λ_∞`
  have hsplit := xscatGevNorm_le_radius_gap (R := R) P (lam2_le_lamInf P) Nscat
    (a := u) hmeasu h0 h1
  refine le_trans hsplit ?_
  have hc : (0 : ℝ) ≤ Real.exp (-((P.lamInf - P.lam2) * R)) := (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left hsum hc
  linarith

end Limit

end LandauDamping
