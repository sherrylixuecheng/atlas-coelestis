import LandauDamping.Limit.Classes
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.FrequencySplit

/-!
# R6 Stage 1 — the Gevrey-weighted scattering carrier

`cleanLD.tex`'s scattering conclusion (`:146-152`) is stated in the norm

    ∑_{|α| ≤ m-1} ‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α u)‖_{L²_{z,v}} ,

which is **not** the landed `Limit.xscatNorm` of `def:P15-Xscat`: that one is
`∑_{|α| ≤ N_scat}‖v^α u‖_{L²}`, with `sobolevWeight 0 = 1` and no Gevrey factor at all
(`Limit/Classes.lean:273`). This module builds the missing object.

## The two definitions, and why the Sobolev exponent is `0`

`xscatGevNorm` is `xscatNorm` with `sobolevWeight 0` replaced by `sobolevGevreyWeight 0 λ s`, i.e.

    W_{0,λ,s}(k,η) = ⟨k,η⟩⁰ · exp(λ⟨k,η⟩^s) = exp(λ⟨k,η⟩^s) .

The Sobolev exponent is **`0`, not `σ`**, because that is what the source displays: the printed
norm carries a Gevrey factor and nothing else. The project's landed Gevrey carriers all sit at
`σ` or `σ+1` (`gevreyNormA`, `gevreyNormB`, `gevreyNormBAt`), which are *stronger* norms; the
radius-gap argument of `WeightedScattering/RadiusGap.lean` is precisely what converts the landed
`σ+1` bound at the large radius into this `0` bound at the small radius, so the exponent mismatch
is spent there rather than hidden here.

## Junk values

`weightedCoeffSq` is `ℝ≥0∞`-valued and `toReal` sends `⊤` to `0`, exactly as for `sobolevNormQ`
and `gevreyNormB`. So every comparison lemma below carries a `≠ ⊤` hypothesis **on the dominating
side**; this is the standing convention of `Limit/Classes.lean` and is not a new weakening.

## Interval and regime

Nothing here constrains `λ`, `s`, `N` or the field: the definitions are total. The
nonnegativity hypotheses `0 ≤ λ` appear only in `sobolevNormQ_zero_le_gevL2Norm`, where the
Gevrey weight must dominate `1`.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause; `_formalization/r6_scoping.md` staged
sketch step 2. Register entry `_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`.

## Main definitions

* `Limit.gevL2Norm` — `‖e^{λ⟨k,η⟩^s} a‖_{L²(coeffMeasure d d)}`, at one moment index.
* `Limit.xscatGevNorm` — its sum over `|α| ≤ N`, i.e. the printed scattering norm.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier MeasureTheory MultiIndex

open scoped ENNReal

variable {d : ℕ}

/-! ## The single-moment Gevrey-weighted `L²` norm -/

/-- **`‖e^{λ⟨∇_{z,v}⟩^s} a‖_{L²}` at one moment index**, as `√𝓜(W_{0,λ,s}, a)`.

The Sobolev exponent of the weight is `0`, so the weight is the bare Gevrey factor
`exp(λ⟨k,η⟩^s)` — see the module docstring on why this, and not `σ`, is the source's norm.

Real-valued, with the `ℝ≥0∞`-to-`ℝ` passage by `toReal`, so it takes the junk value `0` when the
functional is infinite. -/
noncomputable def gevL2Norm (lam s : ℝ) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) a).toReal

theorem gevL2Norm_def (lam s : ℝ) (a : CoeffIndex d d → ℂ) :
    gevL2Norm lam s a
      = Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) a).toReal := rfl

theorem gevL2Norm_nonneg (lam s : ℝ) (a : CoeffIndex d d → ℂ) : 0 ≤ gevL2Norm lam s a :=
  Real.sqrt_nonneg _

@[simp]
theorem gevL2Norm_zero_field (lam s : ℝ) :
    gevL2Norm lam s (0 : CoeffIndex d d → ℂ) = 0 := by
  rw [gevL2Norm, weightedCoeffSq_zero]
  simp

@[simp]
theorem gevL2Norm_neg (lam s : ℝ) (a : CoeffIndex d d → ℂ) :
    gevL2Norm lam s (-a) = gevL2Norm lam s a := by
  rw [gevL2Norm, gevL2Norm, weightedCoeffSq_neg]

/-- The functional only sees the a.e.-class of the field. -/
theorem gevL2Norm_congr_ae {lam s : ℝ} {a b : CoeffIndex d d → ℂ}
    (h : a =ᵐ[coeffMeasure d d] b) : gevL2Norm lam s a = gevL2Norm lam s b := by
  rw [gevL2Norm, gevL2Norm, weightedCoeffSq_congr_ae _ h]

/-- **Subadditivity**, with the sharp constant `1` — `coeffNorm_add_le` at `W = W_{0,λ,s}`.

Both fields are assumed to have finite functional; without that the left-hand side could be
finite while the right-hand side collapses to the junk value `0`. -/
theorem gevL2Norm_add_le (lam s : ℝ) {a b : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hb : AEStronglyMeasurable b (coeffMeasure d d))
    (hat : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) a ≠ ⊤)
    (hbt : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) b ≠ ⊤) :
    gevL2Norm lam s (a + b) ≤ gevL2Norm lam s a + gevL2Norm lam s b :=
  coeffNorm_add_le (measurable_sobolevGevreyWeight 0 lam s)
    (fun k η => (sobolevGevreyWeight_pos 0 lam s k η).le) ha hb hat hbt

/-- The difference form of `gevL2Norm_add_le`. -/
theorem gevL2Norm_sub_le (lam s : ℝ) {a b : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hb : AEStronglyMeasurable b (coeffMeasure d d))
    (hat : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) a ≠ ⊤)
    (hbt : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) b ≠ ⊤) :
    gevL2Norm lam s (a - b) ≤ gevL2Norm lam s a + gevL2Norm lam s b := by
  have hnegt : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) (-b) ≠ ⊤ := by
    rwa [weightedCoeffSq_neg]
  have := gevL2Norm_add_le lam s ha hb.neg hat hnegt
  rwa [gevL2Norm_neg, ← sub_eq_add_neg] at this

/-- **Monotonicity in the Gevrey radius.** `hfin` sits on the dominating side and is not
optional: `ENNReal.toReal ⊤ = 0`. -/
theorem gevL2Norm_mono_lam {lam lam' : ℝ} (h : lam ≤ lam') (s : ℝ) (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam' s) a ≠ ⊤) :
    gevL2Norm lam s a ≤ gevL2Norm lam' s a := by
  rw [gevL2Norm_def, gevL2Norm_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  exact weightedCoeffSq_mono_weight (fun k η => sobolevGevreyWeight_mono_lam h 0 s k η) a

/-- **The Gevrey norm dominates the bare `L²` norm**, for a nonnegative radius: `W_{0,λ,s} ≥ 1`
whenever `λ ≥ 0`, and `sobolevWeight 0 = 1`.

This is the direction that makes the weighted conclusion of `cleanLD.tex` **stronger** than the
landed unweighted one, and it is stated here so that the upgrade is visible at the carrier. -/
theorem sobolevNormQ_zero_le_gevL2Norm {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ)
    (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) a ≠ ⊤) :
    sobolevNormQ 0 a ≤ gevL2Norm lam s a := by
  rw [sobolevNormQ_def, gevL2Norm_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  refine weightedCoeffSq_mono_weight (fun k η => ?_) a
  have h1 : sobolevWeight (0 : ℝ) k η = 1 := by
    simp [sobolevWeight, Real.rpow_zero]
  have h2 : (1 : ℝ) ≤ sobolevGevreyWeight (0 : ℝ) lam s k η :=
    one_le_sobolevGevreyWeight le_rfl hlam s k η
  rw [h1]
  exact h2

/-! ## The scattering norm -/

/-- **The Gevrey-weighted scattering norm** — `cleanLD.tex`'s

    ∑_{|α| ≤ N} ‖e^{λ⟨∇_{z,v}⟩^s}(v^α u)‖_{L²_{z,v}} ,

i.e. `xscatNorm` with the bare `L²` norm replaced by `gevL2Norm`. The source's index cutoff is
`m - 1`; the cutoff is a parameter here, and the standing hypothesis `N_scat + 1 ≤ ⌊m⌋` is
imposed at the use sites (exactly as `xscatNorm` does). -/
noncomputable def xscatGevNorm (lam s : ℝ) (N : ℕ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d N, gevL2Norm lam s (a α)

theorem xscatGevNorm_def (lam s : ℝ) (N : ℕ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xscatGevNorm lam s N a = ∑ α ∈ multiIndexLeDeg d N, gevL2Norm lam s (a α) := rfl

theorem xscatGevNorm_nonneg (lam s : ℝ) (N : ℕ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    0 ≤ xscatGevNorm lam s N a :=
  Finset.sum_nonneg fun α _ => gevL2Norm_nonneg lam s (a α)

@[simp]
theorem xscatGevNorm_zero_field (lam s : ℝ) (N : ℕ) :
    xscatGevNorm lam s N (fun _ => (0 : CoeffIndex d d → ℂ)) = 0 := by
  rw [xscatGevNorm]
  simp

theorem xscatGevNorm_sub_le (lam s : ℝ) (N : ℕ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ α, AEStronglyMeasurable (a α) (coeffMeasure d d))
    (hb : ∀ α, AEStronglyMeasurable (b α) (coeffMeasure d d))
    (hat : ∀ α, weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) (a α) ≠ ⊤)
    (hbt : ∀ α, weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) (b α) ≠ ⊤) :
    xscatGevNorm lam s N (a - b) ≤ xscatGevNorm lam s N a + xscatGevNorm lam s N b := by
  rw [xscatGevNorm, xscatGevNorm, xscatGevNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  exact gevL2Norm_sub_le lam s (ha α) (hb α) (hat α) (hbt α)

/-- **The weighted scattering norm dominates the landed unweighted one**, at a nonnegative
radius and the same cutoff. -/
theorem xscatNorm_le_xscatGevNorm {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) (N : ℕ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hfin : ∀ α, weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) lam s) (a α) ≠ ⊤) :
    xscatNorm N a ≤ xscatGevNorm lam s N a := by
  rw [xscatNorm, xscatGevNorm]
  exact Finset.sum_le_sum fun α _ =>
    sobolevNormQ_zero_le_gevL2Norm hlam s (a α) (hfin α)

end Limit

end LandauDamping
