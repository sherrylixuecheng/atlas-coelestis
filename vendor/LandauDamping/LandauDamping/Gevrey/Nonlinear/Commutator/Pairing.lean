import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Identities
import AnalysisBase.HarmonicAnalysis.Cylinder.Plancherel.Slice
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Pairing
import LandauDamping.Gevrey.Nonlinear.Estimates
import LandauDamping.Gevrey.Nonlinear.Interface

/-!
# P08 slice 9, item 66 (first half) — the majorant of `eq:P08-maincomm`'s integrand

`cor:P08-maincomm`'s estimate opens with *"By `lem:P08-isometry` and `eq:P08-commfourier`, then the
triangle inequality in the sum and the integral"*. This module is the Landau-damping half of that
sentence: the isometry step turns the physical pairing `⟪Bw, [B,L]w⟫` into a nonnegative
sum–integral over the coefficient side, and what is left here is the *majorant* of the resulting
integrand — the vector contraction against the `𝒟ₜ` symbol, `commutatorMajorant`, and the summand
bound — which is where the four trilinear estimates are applied.

## The isometry step itself is now `AnalysisBase`'s, and this module consumes it

**Until 2026-08-10 the four declarations `srcCoeff_sub`, `integral_conj_srcCoeff_slice`,
`plancherel_inner_sourceNormalized` and `twoPiPow_mul_enorm_inner_le_tsum_lintegral` were declared
here**, in a `CylinderFourier` namespace block above the `LandauDamping.Nonlinear` one, precisely so
that promoting them would be a move rather than a rewrite. They are now
`AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Pairing.lean`, unchanged and under the same
names, imported above; register `PROM-P08-srcplancherel`, delivered. Nothing about the statements or
the proofs changed, so every call site in `Commutator/RegionSplit.lean` and `Decomposition/L2.lean`
reads exactly as it did.

Two facts that were recorded in this docstring and must not be lost with the code.

*The normalization constant is stated, not assumed.* `lem:P08-isometry` is Plancherel *with constant
`1`* — but only in the source's own normalization, where the position variable runs over the box
`Q_d = [0,2π)^d` and the velocity frequency is the source's `η`. `CylinderL2 d n` carries mass-one
Haar on the torus and Mathlib's frequency convention, and the two differ by exactly `(2π)^n`;
`AnalysisBase.tsum_integral_norm_sq_srcCoeff` records that for the *norm*, and
`plancherel_inner_sourceNormalized` is the *inner-product* form,
`∑'_k ∫ conj(f̂(k,η))·ĝ(k,η) dη = (2π)^n·⟪f, g⟫`. At `n = d` — the only case P08 uses — the left
side is the source's `⟪f,g⟫_{L²(Q_d×ℝ^d)}`, since `boxNorm d d` squared is `(2π)^d ‖·‖²`
(`AnalysisBase.boxNorm_sq`) and this is its polarization. So the `(2π)^d` in front of `‖⟪·,·⟫‖` one
level up is **not** a fudge: it is the box normalization, and carrying it explicitly is what keeps
both sides of `eq:P08-maincomm` in one normalization — the coefficient norms `‖Bŵ‖` on the right are
source-normalized too (`eq:P08-normnotation`). ⚠️ The two powers are conceptually distinct — the
torus mass gives `(2π)^d`, the frequency dilation `(2π)^n` — and they coincide here only because
P08 runs at `n = d`.

*The majorant bound is stated against an arbitrary coefficient family.*
`twoPiPow_mul_enorm_inner_le_tsum_lintegral` takes two families `a`, `c` and only asks that they
represent the two coefficient fields a.e. on each mode. That is what lets the caller feed the
*pointwise* `srcCoeffIntegral` — the object every statement of this slice is written in, because the
shifted frequencies `η − t·ℓ` are null sets for the `Lp`-based `srcCoeff` — without proving anything
new about `Lp` representatives.

## The vector contraction

The source's own proof records one more step: `|Ê_ε(t,ℓ)·ζ| ≤ |Ê_ε(t,ℓ)||ζ|` at `ζ = i(η − tk)`,
"Cauchy–Schwarz for the Hermitian dot product on `ℂ^d`". That is `enorm_field_dot_dtSymbol_le`, and
`|i| = 1` is where the `𝒟ₜ` symbol loses its phase and leaves `|η − tk|` — the derivative factor the
two Region-I estimates and `lem:P08-T4` all carry.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `cor:P08-maincomm` (`eq:P08-maincomm`,
its proof's first display), `lem:P08-isometry` (`eq:P08-plancherel`), `eq:P08-normnotation`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier
open scoped ENNReal ComplexConjugate

variable {d : ℕ}

/-! ## The vector contraction, and the majorant of the commutator integrand -/

/-- **The source's Cauchy–Schwarz step.** `|Ê(ℓ)·i(η − tk)| ≤ |Ê(ℓ)|·|η − tk|`: the Hermitian dot
product on `ℂ^d` against the `𝒟ₜ` symbol, whose phase `i` has modulus `1`.

This is where the derivative factor of `eq:P08-T2lem`, `eq:P08-T3lem` and `eq:P08-T4lem` — the bare
`‖η − t·k‖` — comes from.

Regime: every `t`, every field vector, every `(k, η)`. -/
theorem enorm_field_dot_dtSymbol_le (t : ℝ) (E : EuclideanSpace ℂ (Fin d)) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖∑ j, E j * dtSymbol t k η j‖ₑ ≤ ‖E‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ := by
  -- the two vectors of the Hermitian dot product on `ℂ^d`
  set u : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun j => (starRingEnd ℂ) (E j)) with hu
  set v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j => dtSymbol t k η j) with hv
  have hinner : (inner ℂ u v : ℂ) = ∑ j, E j * dtSymbol t k η j := by
    rw [hu, hv, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by
      simp [RCLike.inner_apply, mul_comm]
  have hnu : ‖u‖ = ‖E‖ := by
    rw [hu, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => by simp)
  have hnv : ‖v‖ = ‖η - t • latticeToEuclidean k‖ := by
    rw [hv, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => ?_)
    change ‖dtSymbol t k η j‖ ^ 2 = ‖(η - t • latticeToEuclidean k) j‖ ^ 2
    rw [dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have hcs : ‖∑ j, E j * dtSymbol t k η j‖ ≤ ‖E‖ * ‖η - t • latticeToEuclidean k‖ := by
    rw [← hinner, ← hnu, ← hnv]
    exact norm_inner_le_norm (𝕜 := ℂ) u v
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_mul (norm_nonneg E)]
  exact ENNReal.ofReal_le_ofReal hcs

/-- **The pointwise majorant of `eq:P08-maincomm`'s integrand.** With `X = (k,η)`,
`Y = (k−ℓ, η−tℓ)` and `B = sobolevGevreyWeight (σ+1) λ s`,

`B(X)|ĥ(X)| · |Ê_ε(t,ℓ)| |η−tk| |B(X)−B(Y)| · |ĥ(Y)|`,

which is the first display of `cor:P08-maincomm`'s proof, summand by summand. It is `eq:P08-T4lem`'s
integrand without the indicator; the two Region-I estimates bound it after `|B(X)−B(Y)|` is replaced
by `B(X) + B(Y)`. -/
noncomputable def commutatorMajorant (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k l : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ennGevreyMajorant (σ + 1) lam s h k η
    * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
        * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
            - sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)|)
    * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ

/-- The majorant is measurable in the velocity frequency, mode pair by mode pair. This is what lets
the `ℓ`-sum be exchanged with the `η`-integral (`lintegral_tsum`) and what the region split spends
on `∫⁻`'s additivity. Its only input is the source's own measurability of the coefficient family. -/
theorem measurable_commutatorMajorant (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    {h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ} (hh : ∀ k, Measurable (h k))
    (k l : Fin d → ℤ) : Measurable (commutatorMajorant σ lam s t W ρ h k l) := by
  refine ((measurable_ennGevreyMajorant _ _ _ (hh k)).mul ?_).mul
    (((hh (k - l)).comp (measurable_id.sub_const _)).enorm)
  refine (measurable_const.mul ((measurable_id.sub_const _).enorm)).mul ?_
  exact ((measurable_sobolevGevreyWeight (σ + 1) lam s k).sub
    ((measurable_sobolevGevreyWeight (σ + 1) lam s (k - l)).comp
      (measurable_id.sub_const _))).abs.ennreal_ofReal

/-- **The summand bound.** The `ℓ`-summand of the pairing integrand, weighted by the first factor
`|B(X)ĥ(X)|`, is at most `commutatorMajorant`: the field vector contracts against the `𝒟ₜ` symbol by
`enorm_field_dot_dtSymbol_le`, and everything else is a rearrangement.

Regime: every `(σ, λ, s, t)`, every `(k, ℓ, η)`, every coefficient family. -/
theorem enorm_mul_enorm_summand_le (σ lam s t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k l : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * h k η‖ₑ
        * ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
            * (((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
                - ((sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l) : ℝ) : ℂ))
            * h (k - l) (η - t • latticeToEuclidean l)‖ₑ
      ≤ commutatorMajorant σ lam s t W ρ h k l η := by
  -- the first factor **is** the `(σ+1)`-majorant, by `eq:P08-normnotation`
  have h1 : ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * h k η‖ₑ
      = ennGevreyMajorant (σ + 1) lam s h k η := by
    rw [ennGevreyMajorant_symbolB, enorm_mul, ← ofReal_norm_eq_enorm
      (((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]
  -- the weight difference, as a single `ofReal`
  have h2 : ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
        - ((sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)‖ₑ
      = ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
          - sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)| := by
    rw [← Complex.ofReal_sub, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs]
  have hA := enorm_field_dot_dtSymbol_le t (fieldSymbol W ρ l) k η
  calc ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * h k η‖ₑ
        * ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
            * (((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
                - ((sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l) : ℝ) : ℂ))
            * h (k - l) (η - t • latticeToEuclidean l)‖ₑ
      = ennGevreyMajorant (σ + 1) lam s h k η
          * (‖∑ j, fieldSymbol W ρ l j * dtSymbol t k η j‖ₑ
              * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                  - sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)|)
          * ‖h (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
        rw [h1, enorm_mul, enorm_mul, h2]
        ring
    _ ≤ commutatorMajorant σ lam s t W ρ h k l η := by
        rw [commutatorMajorant]
        exact mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hA le_rfl)) le_rfl

end LandauDamping.Nonlinear
