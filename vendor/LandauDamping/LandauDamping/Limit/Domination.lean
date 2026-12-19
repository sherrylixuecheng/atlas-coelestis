import LandauDamping.Limit.Classes
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.Interp
import AnalysisBase.FunctionSpaces.FinsetInterpolation

/-!
# `rem:P15-Xlow-domination` and `lem:P15-interp-lowhigh`

Two comparisons between the P15 classes and the Gevrey energy `𝓔_t`:

* **domination** (`eq:P15-Xlow-dom`): `‖h‖_{X_low} ≤ 𝓔_t(h)`, because `⟨k,η⟩^{q_0} ≤ B(t,k,η)`
  pointwise as soon as `q_0 ≤ σ+1` (the Gevrey exponential is `≥ 1`, since `λ(t) > 0`);
* **interpolation** (`eq:P15-interp-lowhigh`): `‖h‖_{X_mid} ≤ ‖h‖_{X_low}^{1−θ} 𝓔_t(h)^θ` at
  `θ = (p_mid − q_0)/(σ+1−q_0)`, with **constant `1`**.

## Where the constant `1` comes from

The source's own proof bounds the `α`-summand of `𝓔_t` by the whole sum and then applies Hölder
on the index set a second time, which produces an uncontrolled factor `(#{α : |α| ≤ ⌊m⌋})^θ`.
Keeping both families varying and applying Hölder on the index set **once** — that is
`FunctionSpaces.sum_rpow_interp_le` — gives the stated constant `1` on the nose. The
per-multi-index half is `CylinderFourier.weightedCoeffSq_interp_of_mul`, also at constant `1`.

The interpolant weight is `⟨k,η⟩^{p_mid}e^{θλ(t)⟨k,η⟩^s}`, **not** `⟨k,η⟩^{p_mid}`: the geometric
mean of `⟨k,η⟩^{q_0}` and `B(t,k,η)` carries the exponential to the power `θ`. The bare Sobolev
weight `X_mid` actually uses is dominated by it, which is the one inequality in the chain that is
not an identity.

## The finiteness hypotheses

`gevreyNormB` and `sobolevNormQ` both take the junk value `0` when their `ℝ≥0∞` functional is
infinite, so a comparison whose *dominating* side is infinite is false as stated in `ℝ`. Both
results therefore carry `weightedCoeffSq (sobolevGevreyWeight (σ+1) (lam P t) P.s) (h α) ≠ ⊤` for
every admissible `α` — the standing finiteness that `Ener_ε` is only meaningful under, and which
`GlobalData`'s `hfinA` supplies at every real datum.

## Interval and regime

Both statements are at a single frozen time `t`, for **every** real `t`: `lam_pos` is
unconditional, so no `0 ≤ t` is needed. Consumers apply them on `[0,T]`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## The pointwise weight comparison -/

/-- `⟨k,η⟩^{q} ≤ B(t,k,η) = ⟨k,η⟩^{σ+1}e^{λ(t)⟨k,η⟩^s}` whenever `q ≤ σ+1`.

Two steps: monotonicity of `⟨k,η⟩^{(·)}` in the exponent (the bracket is `≥ 1`), then `e^{x} ≥ 1`
for `x ≥ 0`, which holds because `λ(t) > 0` unconditionally (`lam_pos`). -/
theorem sobolevWeight_le_sobolevGevreyWeight (P : LDParameters d) (t : ℝ) {q : ℝ}
    (hq : q ≤ P.sigma + 1) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q k η ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
  have hstep : mixedBracket k η ^ q ≤ mixedBracket k η ^ (P.sigma + 1) :=
    mixedBracket_rpow_le_rpow hq k η
  have hz : (0 : ℝ) ≤ lam P t * mixedBracket k η ^ P.s :=
    mul_nonneg (lam_pos P t).le (Real.rpow_nonneg (mixedBracket_nonneg k η) _)
  have hexp : (1 : ℝ) ≤ Real.exp (lam P t * mixedBracket k η ^ P.s) := by
    simpa using Real.exp_le_exp.mpr hz
  have hbase : (0 : ℝ) ≤ mixedBracket k η ^ (P.sigma + 1) :=
    Real.rpow_nonneg (mixedBracket_nonneg k η) _
  calc sobolevWeight q k η = mixedBracket k η ^ q := rfl
    _ ≤ mixedBracket k η ^ (P.sigma + 1) := hstep
    _ ≤ mixedBracket k η ^ (P.sigma + 1) * Real.exp (lam P t * mixedBracket k η ^ P.s) :=
        le_mul_of_one_le_right hbase hexp
    _ = sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := rfl

/-! ## `rem:P15-Xlow-domination` -/

/-- The single-multi-index half of `eq:P15-Xlow-dom`. -/
theorem sobolevNormQ_le_gevreyNormB (P : LDParameters d) (t : ℝ) {q : ℝ}
    (hq : q ≤ P.sigma + 1) {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a ≠ ⊤) :
    sobolevNormQ q a ≤ gevreyNormB P t a := by
  rw [sobolevNormQ, gevreyNormB]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  exact weightedCoeffSq_mono_weight
    (fun k η => sobolevWeight_le_sobolevGevreyWeight P t hq k η) a

/-- **`rem:P15-Xlow-domination`, `eq:P15-Xlow-dom`:** `‖h(t)‖_{X_low} ≤ 𝓔_t(h)`.

Termwise from `sobolevNormQ_le_gevreyNormB`; the two sums run over the same index set, so no
combinatorial factor appears. -/
theorem xlowNorm_le_enerFun {P : LDParameters d} {q0 : ℝ} (hq0 : q0Admissible P q0)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (fcoeff t α) ≠ ⊤) :
    xlowNorm P q0 (fcoeff t) ≤ EnergyBootstrap.enerFun P fcoeff t :=
  Finset.sum_le_sum fun α hα => sobolevNormQ_le_gevreyNormB P t hq0.2.le (hfin α hα)

/-! ## `eq:P15-interp-lowhigh` — the interpolation exponent -/

/-- **The interpolation exponent** `θ := (p_mid − q_0)/(σ + 1 − q_0)` of
`lem:P15-interp-lowhigh`. -/
noncomputable def thetaOf (P : LDParameters d) (q0 : ℝ) : ℝ :=
  (pmidOf q0 d - q0) / (P.sigma + 1 - q0)

/-- `θ ∈ (0,1)`, from `pmidAdmissible`: the numerator `p_mid − q_0 = d+1` is positive, and
`θ < 1` is exactly `p_mid < σ + 1`. -/
theorem thetaOf_mem_Ioo {P : LDParameters d} {q0 : ℝ} (hpm : pmidAdmissible P q0) :
    thetaOf P q0 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < P.sigma + 1 - q0 := by
    have := hpm.1.2
    linarith
  have hnum : (0 : ℝ) < pmidOf q0 d - q0 := by
    have := q0_lt_pmidOf q0 d
    linarith
  refine ⟨div_pos hnum hden, ?_⟩
  rw [thetaOf, div_lt_one hden]
  have := hpm.2
  linarith

theorem thetaOf_pos {P : LDParameters d} {q0 : ℝ} (hpm : pmidAdmissible P q0) :
    0 < thetaOf P q0 := (thetaOf_mem_Ioo hpm).1

theorem thetaOf_lt_one {P : LDParameters d} {q0 : ℝ} (hpm : pmidAdmissible P q0) :
    thetaOf P q0 < 1 := (thetaOf_mem_Ioo hpm).2

/-- **The exponent identity** `(1−θ)q_0 + θ(σ+1) = p_mid`, the content of the source's item S1. -/
theorem thetaOf_exponent {P : LDParameters d} {q0 : ℝ} (hpm : pmidAdmissible P q0) :
    q0 * (1 - thetaOf P q0) + (P.sigma + 1) * thetaOf P q0 = pmidOf q0 d := by
  have hden : (P.sigma + 1 - q0) ≠ 0 := by
    have := hpm.1.2
    intro h
    apply absurd h
    intro hh
    linarith [hpm.1.2]
  rw [thetaOf]
  field_simp
  ring

/-! ## `lem:P15-interp-lowhigh` -/

/-- The single-multi-index half of `eq:P15-interp-lowhigh`, at constant `1`.

The interpolant weight is `⟨k,η⟩^{p_mid}e^{θλ(t)⟨k,η⟩^s}`; the bare `X_mid` weight is dominated
by it, and the interpolant is *exactly* the geometric mean of the `X_low` and `𝓔_t` weights. -/
theorem sobolevNormQ_pmid_interp (P : LDParameters d) (t : ℝ) {q0 : ℝ}
    (hpm : pmidAdmissible P q0) {a : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a ≠ ⊤) :
    sobolevNormQ (pmidOf q0 d) a
      ≤ sobolevNormQ q0 a ^ (1 - thetaOf P q0) * gevreyNormB P t a ^ thetaOf P q0 := by
  set θ : ℝ := thetaOf P q0 with hθdef
  have hθ0 : 0 < θ := thetaOf_pos hpm
  have hθ1 : θ < 1 := thetaOf_lt_one hpm
  have h1θ : (0 : ℝ) ≤ 1 - θ := by linarith
  have hL : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  -- the interpolant weight, and the identity that makes it one
  have hmul : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight (pmidOf q0 d) (θ * lam P t) P.s k η
        = sobolevWeight q0 k η ^ (1 - θ)
            * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η ^ θ := by
    intro k η
    have hB : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
    have hBs : (0 : ℝ) ≤ mixedBracket k η ^ P.s := Real.rpow_nonneg hB.le _
    have hpow : (0 : ℝ) ≤ mixedBracket k η ^ (P.sigma + 1) := Real.rpow_nonneg hB.le _
    have hexp : (0 : ℝ) ≤ Real.exp (lam P t * mixedBracket k η ^ P.s) := (Real.exp_pos _).le
    rw [sobolevGevreyWeight, sobolevGevreyWeight, sobolevWeight_apply,
      Real.mul_rpow hpow hexp, ← Real.rpow_mul hB.le, ← Real.rpow_mul hB.le,
      ← Real.exp_mul]
    have hexpo : q0 * (1 - θ) + (P.sigma + 1) * θ = pmidOf q0 d := thetaOf_exponent hpm
    rw [show lam P t * mixedBracket k η ^ P.s * θ
        = θ * lam P t * mixedBracket k η ^ P.s from by ring,
      ← mul_assoc, ← Real.rpow_add hB, hexpo]
  -- the bare `X_mid` weight is dominated by the interpolant
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevWeight (pmidOf q0 d) k η
        ≤ sobolevGevreyWeight (pmidOf q0 d) (θ * lam P t) P.s k η := by
    intro k η
    have hz : (0 : ℝ) ≤ θ * lam P t * mixedBracket k η ^ P.s := by
      have : (0 : ℝ) ≤ mixedBracket k η ^ P.s := Real.rpow_nonneg (mixedBracket_nonneg k η) _
      positivity
    have hexp : (1 : ℝ) ≤ Real.exp (θ * lam P t * mixedBracket k η ^ P.s) := by
      simpa using Real.exp_le_exp.mpr hz
    have hbase : (0 : ℝ) ≤ mixedBracket k η ^ pmidOf q0 d :=
      Real.rpow_nonneg (mixedBracket_nonneg k η) _
    exact le_mul_of_one_le_right hbase hexp
  -- interpolate the functional
  set X : ℝ≥0∞ := weightedCoeffSq (sobolevWeight q0) a with hX
  set Y : ℝ≥0∞ := weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a with hY
  have hXY : X ≤ Y :=
    weightedCoeffSq_mono_weight
      (fun k η => sobolevWeight_le_sobolevGevreyWeight P t hpm.1.2.le k η) a
  have hXtop : X ≠ ⊤ := ne_top_of_le_ne_top hfin hXY
  have hstep : weightedCoeffSq (sobolevWeight (pmidOf q0 d)) a ≤ X ^ (1 - θ) * Y ^ θ := by
    refine le_trans (weightedCoeffSq_mono_weight hdom a) ?_
    exact weightedCoeffSq_interp_of_mul hθ0.le hθ1.le
      (measurable_sobolevWeight q0)
      (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (fun k η => (sobolevWeight_pos q0 k η).le)
      (fun k η => (sobolevGevreyWeight_pos (P.sigma + 1) (lam P t) P.s k η).le)
      hmul ha
  -- pass to `ℝ`
  have hrtop : X ^ (1 - θ) * Y ^ θ ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg h1θ hXtop
    · exact ENNReal.rpow_ne_top_of_nonneg hθ0.le hfin
  have hreal : (weightedCoeffSq (sobolevWeight (pmidOf q0 d)) a).toReal
      ≤ X.toReal ^ (1 - θ) * Y.toReal ^ θ := by
    refine le_trans (ENNReal.toReal_mono hrtop hstep) ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
  -- take square roots, and distribute the square root over the geometric mean
  have hXr : (0 : ℝ) ≤ X.toReal := ENNReal.toReal_nonneg
  have hYr : (0 : ℝ) ≤ Y.toReal := ENNReal.toReal_nonneg
  have hsqrt : Real.sqrt (X.toReal ^ (1 - θ) * Y.toReal ^ θ)
      = Real.sqrt X.toReal ^ (1 - θ) * Real.sqrt Y.toReal ^ θ := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.mul_rpow (Real.rpow_nonneg hXr _) (Real.rpow_nonneg hYr _),
      ← Real.rpow_mul hXr, ← Real.rpow_mul hYr, ← Real.rpow_mul hXr, ← Real.rpow_mul hYr]
    ring_nf
  calc sobolevNormQ (pmidOf q0 d) a
      = Real.sqrt (weightedCoeffSq (sobolevWeight (pmidOf q0 d)) a).toReal := rfl
    _ ≤ Real.sqrt (X.toReal ^ (1 - θ) * Y.toReal ^ θ) := Real.sqrt_le_sqrt hreal
    _ = Real.sqrt X.toReal ^ (1 - θ) * Real.sqrt Y.toReal ^ θ := hsqrt
    _ = sobolevNormQ q0 a ^ (1 - θ) * gevreyNormB P t a ^ θ := rfl

/-- **`lem:P15-interp-lowhigh`, `eq:P15-interp-lowhigh`:**

    ‖h(t)‖_{X_mid} ≤ ‖h(t)‖_{X_low}^{1−θ} · 𝓔_t(h)^θ ,   θ = (p_mid − q_0)/(σ+1−q_0) ,

with **constant `1`** — Hölder is applied on the index set exactly once. -/
theorem xmidNorm_interp (P : LDParameters d) {q0 : ℝ} (hpm : pmidAdmissible P q0)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ)
    (hmeas : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (fcoeff t α) (coeffMeasure d d))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (fcoeff t α) ≠ ⊤) :
    xmidNorm P q0 (fcoeff t)
      ≤ xlowNorm P q0 (fcoeff t) ^ (1 - thetaOf P q0)
          * EnergyBootstrap.enerFun P fcoeff t ^ thetaOf P q0 := by
  have hθ0 : 0 < thetaOf P q0 := thetaOf_pos hpm
  have hθ1 : thetaOf P q0 < 1 := thetaOf_lt_one hpm
  calc xmidNorm P q0 (fcoeff t)
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ (pmidOf q0 d) (fcoeff t α) := rfl
    _ ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (fcoeff t α) ^ (1 - thetaOf P q0)
            * gevreyNormB P t (fcoeff t α) ^ thetaOf P q0 :=
        Finset.sum_le_sum fun α hα =>
          sobolevNormQ_pmid_interp P t hpm (hmeas α hα) (hfin α hα)
    _ ≤ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), sobolevNormQ q0 (fcoeff t α))
            ^ (1 - thetaOf P q0)
          * (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (fcoeff t α))
            ^ thetaOf P q0 :=
        FunctionSpaces.sum_rpow_interp_le _ hθ0 hθ1
          (fun α _ => sobolevNormQ_nonneg q0 (fcoeff t α))
          (fun α _ => gevreyNormB_nonneg P t (fcoeff t α))
    _ = xlowNorm P q0 (fcoeff t) ^ (1 - thetaOf P q0)
          * EnergyBootstrap.enerFun P fcoeff t ^ thetaOf P q0 := rfl

end Limit

end LandauDamping
