import LandauDamping.Limit.WeightedScattering.Carrier
import LandauDamping.Gevrey.BootstrapContinuity.Modulus

/-!
# R6 Stage 3 — the radius-gap frequency split

This is the module `_formalization/r6_scoping.md` Finding 2 called the packet's principal analytic
risk: converting

* a bound in a **coarse** norm (no Gevrey weight) — `Limit.scattering`'s already-proved
  `X_scat` convergence, and
* a **uniform** bound in a **finer** norm at a **larger** radius — the landed
  `ScatteringData.enerPointwise`, i.e. `∑_{|α|≤⌊m⌋} gevreyNormBAt P (λ†(t)) ≤ 2K_Eε₀` at Sobolev
  order `σ+1` and radius `λ†(t) ≥ λ_∞`,

into a bound in the **intermediate** norm `xscatGevNorm λ₂ s` that `cleanLD.tex` actually
displays, at any radius `λ₂ < λ_∞`.

## The mechanism, in one line

At each mixed frequency `(k,η)`, write `B := ⟨k,η⟩` and split on `B^s ≤ R` versus `B^s > R`:

    e^{λ₂B^s} ≤ e^{λ₂R}                            (low frequencies)
    e^{λ₂B^s} = e^{-(λ_hi-λ₂)B^s}·e^{λ_hi B^s}
              ≤ e^{-(λ_hi-λ₂)R}·⟨k,η⟩^σ' e^{λ_hi B^s}   (high frequencies, σ' ≥ 0)

so `W_{0,λ₂,s}` is dominated, **at every frequency, by one of two majorants** — which is exactly
the hypothesis shape of `CylinderFourier.coeffNorm_le_add_of_le_or`.

## Finding: the generic split lemma exists after all, in `AnalysisBase`

`r6_scoping.md` Finding 2 reported that "no such generic interpolation lemma exists in this tree
or is obviously available off-the-shelf", and priced this module as new construction. That
finding was **searched over the `LandauDamping` tree only**; `AnalysisBase` — a sibling repo, so
invisible to a repo-scoped grep — has carried
`AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/FrequencySplit.lean` all along, whose
`weightedCoeffSq_le_add_of_le_or` / `coeffNorm_le_add_of_le_or` are precisely the needed tool,
with the sharp constant `1` and with the disjunction taken pointwise so that no indicator and no
measurable region has to be carried. The genuinely new content of this module is therefore only
the **pointwise weight inequality** `sobolevGevreyWeight_le_or_radius_gap`, and the bookkeeping
that turns the two majorants' functionals back into named project norms.

`R` is a free parameter throughout. Choosing it is the *rate* question, which belongs to the
assembly and not here: this module says only that the split is available at every `R`.

## Interval and regime

Every `R : ℝ` (including negative, where the low branch is vacuous), every `s`, every field.
The radius hypotheses are `0 ≤ λ₂ ≤ λ_hi` and `0 ≤ σ'`; the `≠ ⊤` hypotheses sit on the two
**dominating** functionals, as everywhere in this layer.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause; `_formalization/r6_scoping.md` staged
sketch step 4. Register entry `_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`.

## Main theorems

* `Limit.sobolevGevreyWeight_le_or_radius_gap` — the pointwise dichotomy.
* `Limit.gevL2Norm_le_radius_gap` — the split at one moment index.
* `Limit.xscatGevNorm_le_radius_gap` — the split at the scattering norm, against `xscatNorm` and
  the `gevreyNormBAt` sum that `ScatteringData.enerPointwise` bounds.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier MeasureTheory MultiIndex

open scoped ENNReal

variable {d : ℕ}

/-! ## The pointwise dichotomy -/

/-- **The radius-gap dichotomy, at a single frequency.**

At every `(k,η)`, the bare Gevrey weight at the small radius `λ₂` is dominated **either** by the
constant `e^{λ₂R}` (low frequencies, `⟨k,η⟩^s ≤ R`) **or** by `e^{-(λ_hi-λ₂)R}` times the
Sobolev–Gevrey weight at the large radius `λ_hi` and order `σ'` (high frequencies).

Neither branch needs `s > 0` or `R ≥ 0`: the case split is on the real number `⟨k,η⟩^s` against
the real number `R`, and the two estimates are exponential monotonicity plus `⟨k,η⟩ ≥ 1`. -/
theorem sobolevGevreyWeight_le_or_radius_gap {lam2 lamHi sig R : ℝ}
    (h2 : 0 ≤ lam2) (hgap : lam2 ≤ lamHi) (hsig : 0 ≤ sig) (s : ℝ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (0 : ℝ) lam2 s k η
        ≤ Real.exp (lam2 * R) * sobolevWeight (0 : ℝ) k η
      ∨ sobolevGevreyWeight (0 : ℝ) lam2 s k η
        ≤ Real.exp (-((lamHi - lam2) * R)) * sobolevGevreyWeight sig lamHi s k η := by
  have hB1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
  set B : ℝ := mixedBracket k η ^ s with hBdef
  have hLHS : sobolevGevreyWeight (0 : ℝ) lam2 s k η = Real.exp (lam2 * B) := by
    rw [sobolevGevreyWeight, Real.rpow_zero, one_mul, hBdef]
  rcases le_or_gt B R with hlow | hhigh
  · -- low frequencies: the weight is at most the constant `e^{λ₂R}`
    left
    have hw0 : sobolevWeight (0 : ℝ) k η = 1 := by
      rw [sobolevWeight, Real.rpow_zero]
    rw [hLHS, hw0, mul_one]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlow h2)
  · -- high frequencies: spend the radius gap
    right
    have hgap0 : (0 : ℝ) ≤ lamHi - lam2 := by linarith
    have hstep : -((lamHi - lam2) * B) ≤ -((lamHi - lam2) * R) := by
      have : (lamHi - lam2) * R ≤ (lamHi - lam2) * B :=
        mul_le_mul_of_nonneg_left hhigh.le hgap0
      linarith
    have hsigw : (1 : ℝ) ≤ mixedBracket k η ^ sig := one_le_mixedBracket_rpow hsig k η
    have hexp0 : (0 : ℝ) < Real.exp (lamHi * B) := Real.exp_pos _
    calc sobolevGevreyWeight (0 : ℝ) lam2 s k η
        = Real.exp (-((lamHi - lam2) * B)) * Real.exp (lamHi * B) := by
          rw [hLHS, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-((lamHi - lam2) * R)) * Real.exp (lamHi * B) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hstep) hexp0.le
      _ ≤ Real.exp (-((lamHi - lam2) * R))
            * (mixedBracket k η ^ sig * Real.exp (lamHi * B)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          nlinarith [hexp0]
      _ = Real.exp (-((lamHi - lam2) * R)) * sobolevGevreyWeight sig lamHi s k η := by
          rw [sobolevGevreyWeight, hBdef]

/-! ## Scaling a weight out of the norm -/

/-- `√𝓜((C·V)a) = C·√𝓜(Va)` for `C ≥ 0`: `weightedCoeffSq_weight_smul` at the square-root
scale. Hypothesis-free in `a` — `ENNReal.toReal` is multiplicative. -/
theorem sqrt_toReal_weightedCoeffSq_weight_smul {C : ℝ} (hC : 0 ≤ C)
    (V : MixedWeight d d) (a : CoeffIndex d d → ℂ) :
    Real.sqrt (weightedCoeffSq (fun k η => C * V k η) a).toReal
      = C * Real.sqrt (weightedCoeffSq V a).toReal := by
  rw [weightedCoeffSq_weight_smul hC V a, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hC, Real.sqrt_mul (by positivity), Real.sqrt_sq hC]

/-- Finiteness passes through a nonnegative constant multiple of the weight. -/
theorem weightedCoeffSq_weight_smul_ne_top {C : ℝ} (hC : 0 ≤ C)
    (V : MixedWeight d d) {a : CoeffIndex d d → ℂ} (hfin : weightedCoeffSq V a ≠ ⊤) :
    weightedCoeffSq (fun k η => C * V k η) a ≠ ⊤ := by
  rw [weightedCoeffSq_weight_smul hC V a]
  exact ENNReal.mul_ne_top (by finiteness) hfin

/-! ## The split at one moment index -/

/-- **The radius-gap split, at one moment index.**

    ‖e^{λ₂⟨∇⟩^s}a‖_{L²} ≤ e^{λ₂R}·‖a‖_{L²} + e^{-(λ_hi-λ₂)R}·‖W_{σ',λ_hi,s}a‖_{L²} .

The first term is the coarse norm the landed `Limit.scattering` controls; the second is the fine
norm at the larger radius that `ScatteringData.enerPointwise` bounds uniformly in `t`. Both
`≠ ⊤` hypotheses sit on the dominating side. -/
theorem gevL2Norm_le_radius_gap {lam2 lamHi sig R : ℝ}
    (h2 : 0 ≤ lam2) (hgap : lam2 ≤ lamHi) (hsig : 0 ≤ sig) (s : ℝ)
    {a : CoeffIndex d d → ℂ} (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (h0 : weightedCoeffSq (sobolevWeight (0 : ℝ)) a ≠ ⊤)
    (h1 : weightedCoeffSq (sobolevGevreyWeight sig lamHi s) a ≠ ⊤) :
    gevL2Norm lam2 s a
      ≤ Real.exp (lam2 * R) * sobolevNormQ 0 a
        + Real.exp (-((lamHi - lam2) * R))
            * Real.sqrt (weightedCoeffSq (sobolevGevreyWeight sig lamHi s) a).toReal := by
  have hc0 : (0 : ℝ) ≤ Real.exp (lam2 * R) := (Real.exp_pos _).le
  have hc1 : (0 : ℝ) ≤ Real.exp (-((lamHi - lam2) * R)) := (Real.exp_pos _).le
  set W₀ : MixedWeight d d :=
    fun k η => Real.exp (lam2 * R) * sobolevWeight (0 : ℝ) k η with hW₀def
  set W₁ : MixedWeight d d :=
    fun k η => Real.exp (-((lamHi - lam2) * R)) * sobolevGevreyWeight sig lamHi s k η with hW₁def
  have hmW₀ : ∀ k : Fin d → ℤ, Measurable (W₀ k) := by
    intro k
    exact (measurable_sobolevWeight (0 : ℝ) k).const_mul _
  have hmW₁ : ∀ k : Fin d → ℤ, Measurable (W₁ k) := by
    intro k
    exact (measurable_sobolevGevreyWeight sig lamHi s k).const_mul _
  have hfin₀ : weightedCoeffSq W₀ a ≠ ⊤ :=
    weightedCoeffSq_weight_smul_ne_top hc0 _ h0
  have hfin₁ : weightedCoeffSq W₁ a ≠ ⊤ :=
    weightedCoeffSq_weight_smul_ne_top hc1 _ h1
  have hsplit := coeffNorm_le_add_of_le_or
    (W := sobolevGevreyWeight (0 : ℝ) lam2 s) (W₀ := W₀) (W₁ := W₁)
    (measurable_sobolevGevreyWeight 0 lam2 s) hmW₀ hmW₁
    (fun k η => sobolevGevreyWeight_le_or_radius_gap h2 hgap hsig s k η) ha hfin₀ hfin₁
  rw [gevL2Norm_def]
  refine hsplit.trans (le_of_eq ?_)
  rw [hW₀def, hW₁def, sqrt_toReal_weightedCoeffSq_weight_smul hc0,
    sqrt_toReal_weightedCoeffSq_weight_smul hc1, sobolevNormQ_def]

/-! ## The split at the scattering norm -/

/-- **The radius-gap split, at the scattering norm, in the project's named quantities.**

    ‖u‖_{X_scat,λ₂} ≤ e^{λ₂R}·‖u‖_{X_scat} + e^{-(λ_hi-λ₂)R}·∑_{|α|≤N} gevreyNormBAt P λ_hi (u α)

with the Sobolev order of the fine norm fixed at `σ+1`, which is the order the landed
`gevreyNormB`/`Ener_ε` carrier uses. `0 ≤ σ+1` is automatic from `ass:P01-params`
(`σ > b + d + 10` and `b > 6`).

`R` is free: the assembly chooses it as a multiple of `⟨t⟩^s`. -/
theorem xscatGevNorm_le_radius_gap (P : LDParameters d) {lamHi R : ℝ}
    (hgap : P.lam2 ≤ lamHi) (N : ℕ)
    {a : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ α ∈ multiIndexLeDeg d N, AEStronglyMeasurable (a α) (coeffMeasure d d))
    (h0 : ∀ α ∈ multiIndexLeDeg d N, weightedCoeffSq (sobolevWeight (0 : ℝ)) (a α) ≠ ⊤)
    (h1 : ∀ α ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) lamHi P.s) (a α) ≠ ⊤) :
    xscatGevNorm P.lam2 P.s N a
      ≤ Real.exp (P.lam2 * R) * xscatNorm N a
        + Real.exp (-((lamHi - P.lam2) * R))
            * ∑ α ∈ multiIndexLeDeg d N, gevreyNormBAt P lamHi (a α) := by
  have h2 : (0 : ℝ) ≤ P.lam2 := P.hlam2.le
  have hsig : (0 : ℝ) ≤ P.sigma + 1 := by
    have hb := P.hb
    have hs := P.hsigma
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  rw [xscatGevNorm, xscatNorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα => ?_
  exact gevL2Norm_le_radius_gap h2 hgap hsig P.s (ha α hα) (h0 α hα) (h1 α hα)

end Limit

end LandauDamping
