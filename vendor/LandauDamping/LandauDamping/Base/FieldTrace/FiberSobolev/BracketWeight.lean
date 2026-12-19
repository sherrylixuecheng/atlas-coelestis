import Mathlib
import AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.LineTrace.Marginal
import LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel
import LandauDamping.Base.FieldTrace.FiberSobolev.CoordDerivE

/-!
# Bracket-weight integrability and Plancherel-for-derivatives -- P00A `M007.a`/`M007.b`

The two analytic inputs to the S3 Sobolev sup-embedding, both on
`E := EuclideanSpace ℝ (Fin d)`:

* **`M007.a`** the Japanese-bracket weight `(1+‖ξ‖²)^{-q}` is integrable once `d < 2q`, and its
  integral `Mq` is finite and strictly positive -- the `q > d/2` finiteness factor the
  Cauchy-Schwarz weight split consumes. The **half**-weight `(1+‖ξ‖²)^{-q/2}` is the actual
  `L²` function whose squared norm is `Mq`.
* **`M007.b`** the per-multi-index Plancherel-for-derivatives identity

      ∫ ‖∂^α g‖²  =  (2π)^{2|α|} ∫ |ξ^α|² ‖𝓕 g‖²,     |α| ≤ q,

  for `g` in the S3 regularity bundle `S3RegE`, matching the **coordinate** iterated partial
  `iteratedCoordDerivE`, **not** the full symmetric `iteratedFDeriv`.

## `M007.a` is half base-covered, and the half that is covered is the analysis

`AnalysisBase.CylinderFourier.C_trace m mm = ∫ (1+‖y‖²)^{-mm}` on `EuclideanSpace ℝ (Fin m)`
**is** the source's `Mq`, and the base carries both facts about it that P00A needs:
`integrable_transverse_bracket` (the `integrable_rpow_neg_one_add_norm_sq` reuse) and
`C_trace_pos` (strict positivity from a continuous, nonnegative, everywhere-nonzero integrand
against Haar `volume`). So `Mq` is **defined as `C_trace`** here and both facts are citations.

*Another correction to the Stage-5 blueprint's finding (d).* That finding said "nothing in this
block is base-covered", having checked the five names in the deliverable list. This is the
second ingredient it missed (after `mixedCoeffSquare`/`parseval_mixed` in `Plancherel.lean`).
The blueprint's own §7 risk -- "check base coverage against a `def`, not a string" -- was aimed
at over-claiming; under-claiming needs the same check applied to ingredients rather than
interfaces, and that lesson is now recorded in the staging plan.

**What is *not* covered is the half-weight.** `bracketHalfWeight`, `bracketHalfWeight_sq`,
`bracketHalfWeight_memLp` and `Mq_eq_integral_normSq` have no base analogue, and the
Cauchy-Schwarz weight split of `M007.d` needs exactly them: it splits
`(1+‖ξ‖²)^{-q} = ((1+‖ξ‖²)^{-q/2})²` and applies Cauchy-Schwarz to the two halves. So the
milestone is genuinely part-migration, part-citation.

## `M007.b` is not covered, and the near-miss is instructive

`AnalysisBase`'s `SourceNormalized/EtaDeriv.lean` has
`integral_norm_sq_etaDerivWord_srcFtCLM`, which *is* a Plancherel-for-derivatives identity.
**It is not this one**, on three counts: it is indexed by derivative **words** `Fin N → Fin n`
rather than multi-indices, it is stated for **Schwartz** functions rather than the weaker S3
bundle, and it uses the **source-normalized** transform `srcFtCLM` rather than Mathlib's `𝓕`.
Re-expressing `M007.b` against it would mean strengthening the hypothesis on the `M008` fibre
from "smooth with `L¹ ∩ L²` partials" to "Schwartz", which the fibre (a Schwartz Gaussian
convolved with an `L¹` function) does **not** satisfy. So this is a genuine 25-declaration
port, and the reason is recorded rather than left as an unexplained duplication.

Two dependencies *are* base-covered and are cited rather than ported:
`AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral`
(the `L¹ ∩ L²` coincidence of the `L²` transform with the integral transform) and Mathlib's
`Lp.norm_fourier_eq`.

## The shape of the `M007.b` argument

Iterate the single-coordinate multiplier `𝓕 (∂_j g) ξ = (2πi)(ξ j)·𝓕 g ξ` over the coordinate
fold. Two things make this work at the stated regularity:

* **Clairaut in fold form.** `coordDerivE_iteratedCoordDerivE` says applying `∂_i` to a
  fold-form derivative just increments the `i`-th index. That keeps every intermediate in fold
  form, so the S3 bundle's *coordinate*-partial hypotheses suffice and no full `iteratedFDeriv`
  bundle is needed. It rests on `foldDeriv_erase`, which pulls the `i`-derivatives of a fold to
  the front using `List.finRange`'s nodup-ness.
* **Route b1 for full-`fderiv` integrability.** Mathlib's `Real.fourier_fderiv` wants
  `Integrable (fderiv ℝ f)`, a *full* derivative, while the bundle only gives coordinate
  partials. `integrable_fderiv_iteratedCoordDerivE` bridges this with
  `‖fderiv f‖ ≤ ∑ᵢ ‖∂ᵢ f‖` (`opNorm_le_sum_coord`), so the bundle predicate stays unchanged.

`S3RegE` is stated on `EuclideanSpace`; the bridge to the packet's sup-normed `X d` surface is
`M007.g`, which the Stage-5 blueprint flags as the crux of the whole block. **Nothing in this
module touches that seam** -- the source states all of `M007.a`/`M007.b` on `E` already, so no
re-typing was required here.

## A deferred promotion question, flagged rather than decided

`coordDerivE`, `iteratedCoordDerivE`, `S3RegE` and `integral_normSq_iteratedCoordDerivE`
mention no Landau-damping object, so by decision **D1**'s test they are promotion candidates
in the same way `Base/CoordSobolev.lean` is -- they are the `EuclideanSpace`-side mirror of
that module. They are **not** split out here. The staging plan §5 names a *different* cut for
`FiberSobolev`'s promotable content ("the Sobolev sup-embedding and Gaussian-kernel
convolution-smoothness lemmas"), so deciding a per-module promotion boundary mid-stage would
fragment that cut. Recorded as a deferred task; revisit at the Stage-5 close, when the whole
of `FiberSobolev` is visible.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 208-689 (milestones
`M007.a`, `M007.b`) at TestProject tag `phase4-reference` (`d806e17`). Statements and proofs
verbatim except that `bracketWeight_integrable` and `Mq_pos` are now citations of the base and
`Mq` is defined as `C_trace`.
-/

open MeasureTheory
open CylinderFourier
open FourierTransform Complex
open scoped BigOperators ENNReal NNReal FourierTransform RealInnerProductSpace Real ContDiff

namespace FieldTrace

/-! ## `M007.a` -- the Japanese-bracket weight and its finiteness factor `Mq` -/

/-- **`M007.a`.** The Japanese-bracket `L²`-square integrand `(1+‖ξ‖²)^{-q}` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def bracketWeight (d q : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (-(q : ℝ))

/-- **`M007.a`.** The half-weight `(1+‖ξ‖²)^{-q/2}`: the actual `L²` function whose squared
`L²`-norm is `Mq`.

**This is the part `AnalysisBase` does not have**, and the Cauchy-Schwarz weight split of
`M007.d` needs exactly it -- the split is `(1+‖ξ‖²)^{-q} = (half-weight)²`. -/
noncomputable def bracketHalfWeight (d q : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (-(q : ℝ) / 2)

theorem bracketWeight_nonneg (d q : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bracketWeight d q ξ :=
  Real.rpow_nonneg (by positivity) _

theorem bracketWeight_continuous (d q : ℕ) : Continuous (bracketWeight d q) := by
  unfold bracketWeight
  apply Continuous.rpow_const
  · exact continuous_const.add (continuous_norm.pow 2)
  · intro x; exact Or.inl (by positivity)

theorem bracketHalfWeight_continuous (d q : ℕ) : Continuous (bracketHalfWeight d q) := by
  unfold bracketHalfWeight
  apply Continuous.rpow_const
  · exact continuous_const.add (continuous_norm.pow 2)
  · intro x; exact Or.inl (by positivity)

/-- **`M007.a`.** The half-weight squared is the weight. The identity the `M007.d`
Cauchy-Schwarz split turns on. -/
theorem bracketHalfWeight_sq (d q : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    bracketHalfWeight d q ξ ^ 2 = bracketWeight d q ξ := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [bracketHalfWeight, bracketWeight,
    pow_two ((1 + ‖ξ‖ ^ 2) ^ (-(q : ℝ) / 2)), ← Real.rpow_add hpos]
  congr 1
  ring

/-- **`M007.a` (integrability).** For `d < 2q` the bracket weight is integrable.

**Base citation, not a port**: `CylinderFourier.integrable_transverse_bracket`, which is the
`integrable_rpow_neg_one_add_norm_sq` reuse at `r = 2q` with
`finrank ℝ (EuclideanSpace ℝ (Fin d)) = d`. Only the `ℕ`-to-`ℝ` cast of the hypothesis is
done here. -/
theorem bracketWeight_integrable (d q : ℕ) (hq : d < 2 * q) :
    Integrable (bracketWeight d q) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  integrable_transverse_bracket d q (by exact_mod_cast hq)

/-- **`M007.a` (half-weight `∈ L²`).** For `d < 2q` the half-weight is in `L²`; its squared
`L²`-norm is `Mq`. -/
theorem bracketHalfWeight_memLp (d q : ℕ) (hq : d < 2 * q) :
    MemLp (bracketHalfWeight d q) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [memLp_two_iff_integrable_sq_norm
    (bracketHalfWeight_continuous d q).aestronglyMeasurable]
  refine (bracketWeight_integrable d q hq).congr ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, sq_abs, bracketHalfWeight_sq]

/-- **`M007.a` (the finiteness factor).** `Mq d q = ∫ (1+‖ξ‖²)^{-q}`, **defined as the base's
`C_trace`** rather than re-declared: the two are the same integral. The only facts consumers
use are `Mq_pos` and the `L²`-square interpretation `Mq_eq_integral_normSq`. -/
noncomputable def Mq (d q : ℕ) : ℝ :=
  C_trace d q

theorem Mq_def (d q : ℕ) :
    Mq d q = ∫ ξ, bracketWeight d q ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  rfl

/-- **`M007.a`.** `Mq` is the squared `L²`-norm of the half-weight. -/
theorem Mq_eq_integral_normSq (d q : ℕ) :
    Mq d q
      = ∫ ξ, ‖bracketHalfWeight d q ξ‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [Mq_def]
  refine integral_congr_ae (ae_of_all _ (fun ξ => ?_))
  change bracketWeight d q ξ = ‖bracketHalfWeight d q ξ‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, bracketHalfWeight_sq]

/-- **`M007.a` (strict positivity).** For `d < 2q`, `0 < Mq d q`. **Base citation**:
`CylinderFourier.C_trace_pos`. -/
theorem Mq_pos (d q : ℕ) (hq : d < 2 * q) : 0 < Mq d q :=
  C_trace_pos d q (by exact_mod_cast hq)

/-! ## `M007.b` -- Plancherel for coordinate-iterated derivatives on `EuclideanSpace` -/

section M007b

variable {d : ℕ}


/-- **The single-coordinate Fourier multiplier -- the atom the induction iterates.**
`𝓕 (∂_j g) ξ = (2πi)(ξ j) · 𝓕 g ξ`.

Note the hypothesis `Integrable (fderiv ℝ g)`: Mathlib's `Real.fourier_fderiv` wants the
**full** derivative integrable, which is why `integrable_fderiv_iteratedCoordDerivE` exists
below. -/
theorem fourier_coordDerivE (j : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hg : Integrable g) (hg' : Differentiable ℝ g) (hfd : Integrable (fderiv ℝ g)) (ξ) :
    𝓕 (coordDerivE j g) ξ = (2 * π * I) * (ξ j : ℂ) * 𝓕 g ξ := by
  have hcomm : (𝓕 (fderiv ℝ g) ξ) (EuclideanSpace.single j (1 : ℝ)) = 𝓕 (coordDerivE j g) ξ :=
    Real.fourierIntegral_continuousLinearMap_apply' (L := innerSL ℝ) hfd
  have hcoord : ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ = ξ j := by
    simpa using EuclideanSpace.inner_single_right j (1 : ℝ) ξ
  have hinner : ((-innerSL ℝ) ξ) (EuclideanSpace.single j (1 : ℝ)) = -(ξ j) := by
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, innerSL_apply_apply]
    exact congrArg Neg.neg hcoord
  have hfinal :
      -(2 * (Real.pi : ℂ) * Complex.I)
          • (((-innerSL ℝ) ξ) (EuclideanSpace.single j (1 : ℝ)) • 𝓕 g ξ)
        = (2 * Real.pi * Complex.I) * (ξ j : ℂ) * 𝓕 g ξ := by
    rw [hinner]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [← hcomm, Real.fourier_fderiv hg hg' hfd, VectorFourier.fourierSMulRight_apply]
  exact hfinal

/-- On `EuclideanSpace`, the operator norm of a functional is bounded by the sum of the norms
of its values on the coordinate basis vectors. **The bridge from coordinate partials to the
full `fderiv`**, hence what makes route b1 work. -/
theorem opNorm_le_sum_coord (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have hx : (∑ i, (x i) • EuclideanSpace.single i (1 : ℝ)) = x := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h
  have habs : ∀ i, ‖x i‖ ≤ ‖x‖ := by
    intro i
    rw [EuclideanSpace.norm_eq,
      show ‖x i‖ = Real.sqrt (‖x i‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ => sq_nonneg (‖x j‖)) (Finset.mem_univ i))
  calc ‖L x‖ = ‖L (∑ i, (x i) • EuclideanSpace.single i (1 : ℝ))‖ := by rw [hx]
    _ = ‖∑ i, (x i) • L (EuclideanSpace.single i (1 : ℝ))‖ := by
        rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i, ‖(x i) • L (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.real_smul, norm_mul, Complex.norm_real]
    _ ≤ ∑ i, ‖x‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (habs i) (norm_nonneg _))
    _ = (∑ i, ‖L (EuclideanSpace.single i (1 : ℝ))‖) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- **The `E`-side S3 regularity bundle**: `C^{q+2}`, plus `L¹` and `L²` of every
coordinate-iterated partial of order `≤ q`.

**Deliberately weaker than Schwartz**, and that is the point: the `M008` fibre is a Schwartz
Gaussian convolved with an `L¹` function, which satisfies every clause here but is *not*
Schwartz. This is why the base's Schwartz-based Plancherel-for-derivatives cannot serve (see
the module docstring). The bridge to the packet's `X d` surface is `M007.g`.

**The first clause is finite, and `q + 2` is exactly what the clauses below are proved from.**
It used to read `ContDiff ℝ ∞`. That was strictly stronger than anything any consumer uses, and
it made the bundle *unsatisfiable* at the `ε` limit, where the fibre's `η`-derivatives are the
retained velocity moments and the retained range is finite by design (`GATE P20-B` branch
(B-γ)); see `MATH-R9-limit-class-membership`. The `+2` over the differentiation range `q` is
Mathlib's Clairaut budget for the fold identity `coordDerivE_iteratedCoordDerivE_of_le`, read at
`|β| + 1 ≤ q`, and is documented in `FiberSobolev/CoordDerivE.lean`. -/
def S3RegE (q : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) g
  ∧ (∀ β : Fin d → ℕ, (∑ i, β i) ≤ q → Integrable (iteratedCoordDerivE β g))
  ∧ (∀ β : Fin d → ℕ, (∑ i, β i) ≤ q → MemLp (iteratedCoordDerivE β g) 2)

/-- **Route b1.** Full-`fderiv` integrability of an intermediate derivative, from the
coordinate-partial bundle alone -- so `S3RegE` needs no extra clause.

`‖fderiv f‖ ≤ ∑ᵢ ‖∂ᵢ f‖` dominates, and each `∂ᵢ` of a fold-form derivative is recast to fold
form by the add-one lemma, landing back inside the bundle at total degree `|β| + 1 ≤ q`. -/
theorem integrable_fderiv_iteratedCoordDerivE (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) (β : Fin d → ℕ) (hβ : (∑ i, β i) + 1 ≤ q) :
    Integrable (fderiv ℝ (iteratedCoordDerivE β g)) := by
  have hcontfd : Continuous (fderiv ℝ (iteratedCoordDerivE β g)) :=
    (contDiff_iteratedCoordDerivE_of_le β (n := 1) hg.1 (by omega)).continuous_fderiv
      (by norm_num)
  have hdom : Integrable (fun ξ => ∑ i, ‖coordDerivE i (iteratedCoordDerivE β g) ξ‖) := by
    refine integrable_finsetSum _ (fun i _ => ?_)
    have heq : coordDerivE i (iteratedCoordDerivE β g)
        = iteratedCoordDerivE (Function.update β i (β i + 1)) g :=
      coordDerivE_iteratedCoordDerivE_of_le i β hg.1 (by omega)
    rw [heq]
    exact (hg.2.1 _ (by rw [sum_update_succ]; exact hβ)).norm
  refine hdom.mono' hcontfd.aestronglyMeasurable (Filter.Eventually.of_forall (fun ξ => ?_))
  calc ‖fderiv ℝ (iteratedCoordDerivE β g) ξ‖
      ≤ ∑ i, ‖fderiv ℝ (iteratedCoordDerivE β g) ξ (EuclideanSpace.single i (1 : ℝ))‖ :=
        opNorm_le_sum_coord _
    _ = ∑ i, ‖coordDerivE i (iteratedCoordDerivE β g) ξ‖ := rfl

theorem iteratedCoordDerivE_zero (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedCoordDerivE (fun _ => 0) g = g := by
  unfold iteratedCoordDerivE
  induction (List.finRange d) with
  | nil => rfl
  | cons j l ih => simp only [List.foldr_cons, Function.iterate_zero_apply]; exact ih

/-- The induction on total degree behind `fourier_iteratedCoordDerivE`. Stated with the degree
as an explicit outer parameter so that the recursion is on `ℕ` rather than on the multi-index. -/
theorem fourier_iteratedCoordDerivE_aux (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) :
    ∀ n : ℕ, ∀ β : Fin d → ℕ, (∑ i, β i) = n → (∑ i, β i) ≤ q → ∀ ξ,
      𝓕 (iteratedCoordDerivE β g) ξ
        = (∏ j, ((2 * π * I) * (ξ j : ℂ)) ^ (β j)) * 𝓕 g ξ := by
  intro n
  induction n with
  | zero =>
    intro β hsum _ ξ
    have hβ0 : β = (fun _ => 0) :=
      funext (fun i => (Finset.sum_eq_zero_iff.1 hsum) i (Finset.mem_univ i))
    subst hβ0
    rw [iteratedCoordDerivE_zero]
    simp
  | succ n ih =>
    intro β hsum hq ξ
    obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ j, β j) ≠ 0 by rw [hsum]; omega)
    have hi : 0 < β i := Nat.pos_of_ne_zero hi0
    set β' := Function.update β i (β i - 1) with hβ'def
    have hβeq : Function.update β' i (β' i + 1) = β := by
      rw [hβ'def, Function.update_self, Function.update_idem, Nat.sub_add_cancel hi,
          Function.update_eq_self]
    have hβi : β i = β' i + 1 := by rw [← hβeq, Function.update_self]
    have hsum' : (∑ j, β' j) = n := by
      have hh := sum_update_succ β' i
      rw [hβeq] at hh
      omega
    have hq' : (∑ j, β' j) ≤ q := by omega
    have hsplit : iteratedCoordDerivE β g = coordDerivE i (iteratedCoordDerivE β' g) := by
      rw [coordDerivE_iteratedCoordDerivE_of_le i β' hg.1 (by omega), hβeq]
    have hprod : ((2 * π * I) * (ξ i : ℂ)) * (∏ j, ((2 * π * I) * (ξ j : ℂ)) ^ (β' j))
        = ∏ j, ((2 * π * I) * (ξ j : ℂ)) ^ (β j) := by
      rw [← Finset.mul_prod_erase Finset.univ
            (fun j => ((2 * π * I) * (ξ j : ℂ)) ^ (β j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun j => ((2 * π * I) * (ξ j : ℂ)) ^ (β' j)) (Finset.mem_univ i)]
      have hbe : ∀ j ∈ Finset.univ.erase i,
          ((2 * π * I) * (ξ j : ℂ)) ^ (β j) = ((2 * π * I) * (ξ j : ℂ)) ^ (β' j) := by
        intro j hj
        rw [← hβeq, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [Finset.prod_congr rfl hbe, ← mul_assoc, ← pow_succ', ← hβi]
    rw [hsplit,
        fourier_coordDerivE i (iteratedCoordDerivE β' g) (hg.2.1 β' hq')
          ((contDiff_iteratedCoordDerivE_of_le β' (n := 1) hg.1 (by omega)).differentiable
            (by norm_num))
          (integrable_fderiv_iteratedCoordDerivE q hg β' (by omega)),
        ih β' hsum' hq' ξ, ← mul_assoc, hprod]

/-- **The multi-index Fourier multiplier.**
`𝓕 (∂^α g) ξ = (∏ⱼ ((2πi)(ξ j))^{α j}) · 𝓕 g ξ`. -/
theorem fourier_iteratedCoordDerivE (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) (β : Fin d → ℕ) (hβ : (∑ i, β i) ≤ q) (ξ) :
    𝓕 (iteratedCoordDerivE β g) ξ
      = (∏ j, ((2 * π * I) * (ξ j : ℂ)) ^ (β j)) * 𝓕 g ξ :=
  fourier_iteratedCoordDerivE_aux q hg (∑ i, β i) β rfl hβ ξ

theorem norm_two_pi_I : ‖(2 * π * I : ℂ)‖ = 2 * π := by
  rw [show (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I from by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]

/-- The squared modulus of the multiplier symbol:
`‖∏ⱼ ((2πi)(ξ j))^{α j}‖² = (2π)^{2|α|} (∏ⱼ (ξ j)^{α j})²`.

**This is where the `(2π)^{2|α|}` of the `M007.b` deliverable comes from** -- it is the
modulus of the symbol, not a normalization convention. -/
theorem norm_prod_multiplier_sq (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖∏ j, ((2 * π * I) * (ξ j : ℂ)) ^ (α j)‖ ^ 2
      = (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ (α j)) ^ 2 := by
  have hnorm : ‖∏ j, ((2 * π * I) * (ξ j : ℂ)) ^ (α j)‖
      = (2 * π) ^ (∑ i, α i) * |∏ j, (ξ j : ℝ) ^ (α j)| := by
    rw [norm_prod]
    have hcj : ∀ j, ‖((2 * π * I) * (ξ j : ℂ)) ^ (α j)‖ = (2 * π) ^ (α j) * |ξ j| ^ (α j) := by
      intro j
      rw [norm_pow, norm_mul, norm_two_pi_I, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rw [Finset.prod_congr rfl (fun j _ => hcj j), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.abs_prod]
    congr 1
    exact Finset.prod_congr rfl (fun j _ => (abs_pow (ξ j) (α j)).symm)
  rw [hnorm, mul_pow, ← pow_mul, mul_comm (∑ i, α i) 2, sq_abs]

/-- **Integral-form Plancherel on `L¹ ∩ L²`.** `∫ ‖f‖² = ∫ ‖𝓕 f‖²`.

Bridges the `L²`-isometry statement (`Lp.norm_fourier_eq`) to the *integral* transform, using
the base's `L¹ ∩ L²` coincidence
`FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral`. The inner `key` step is the
routine "squared `Lp` norm equals the integral of the squared pointwise norm", done once and
reused for `f` and for `𝓕 f`. -/
theorem integral_normSq_eq_fourier {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hint : Integrable f) (hL2 : MemLp f 2) :
    ∫ ξ, ‖f ξ‖ ^ 2 = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := by
  have key : ∀ (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (h : EuclideanSpace ℝ (Fin d) → ℂ), (⇑F =ᵐ[volume] h) → ‖F‖ ^ 2 = ∫ ξ, ‖h ξ‖ ^ 2 := by
    intro F h hFh
    have hii := L2.integrable_inner (𝕜 := ℂ) F F
    have h2 : (∫ a, RCLike.re (inner ℂ (F a) (F a))) = ∫ a, ‖F a‖ ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall (fun a => inner_self_eq_norm_sq (F a)))
    calc ‖F‖ ^ 2 = RCLike.re (inner ℂ F F) := (inner_self_eq_norm_sq (𝕜 := ℂ) F).symm
      _ = ∫ a, ‖F a‖ ^ 2 := by
          rw [L2.inner_def, ← h2]
          exact (RCLike.reCLM.integral_comp_comm hii).symm
      _ = ∫ ξ, ‖h ξ‖ ^ 2 := integral_congr_ae (hFh.mono (fun a ha => by simp only [ha]))
  have hFf : ⇑(hL2.toLp f) =ᵐ[volume] f := hL2.coeFn_toLp
  have hFfourier := FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hint hL2
  calc ∫ ξ, ‖f ξ‖ ^ 2 = ‖hL2.toLp f‖ ^ 2 := (key _ f hFf).symm
    _ = ‖𝓕 (hL2.toLp f)‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ ξ, ‖𝓕 f ξ‖ ^ 2 := key _ (𝓕 f) hFfourier

/-- **The `M007.b` deliverable.** For `g` in the `E`-side S3 bundle and `|α| ≤ q`,

    ∫ ‖∂^α g‖²  =  (2π)^{2|α|} ∫ (ξ^α)² ‖𝓕 g‖²,      ξ^α = ∏ⱼ (ξ j)^{α j}.

The `EuclideanSpace` mirror of `CoordSobolev.etaSobolevNormSq`'s summands; the `X d` bridge is
`M007.g`. Matches the **coordinate** iterated partial, not the symmetric `iteratedFDeriv`. -/
theorem integral_normSq_iteratedCoordDerivE (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) (α : Fin d → ℕ) (hα : (∑ i, α i) ≤ q) :
    ∫ ξ, ‖iteratedCoordDerivE α g ξ‖ ^ 2
      = (2 * π) ^ (2 * ∑ i, α i)
        * ∫ ξ, (∏ j, (ξ j : ℝ) ^ (α j)) ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
  rw [integral_normSq_eq_fourier (hg.2.1 α hα) (hg.2.2 α hα), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  dsimp only
  rw [fourier_iteratedCoordDerivE q hg α hα ξ, norm_mul, mul_pow,
      norm_prod_multiplier_sq α ξ, mul_assoc]

end M007b

end FieldTrace
