import Mathlib
import LandauDamping.Base.CoordSobolev
import LandauDamping.Base.FieldTrace.Field

/-!
# Derivatives of a single Fourier mode -- P00A `M010.a`/`M010.b`

Everything the field series needs about one term. Two closed forms and two uniform bounds:

* `iteratedCoordDerivX_fourierMode` -- `∂_x^β e_k = (∏ⱼ (i kⱼ)^{βⱼ}) · e_k` (`M010.a`);
* `norm_iteratedCoordDerivX_fourierMode_le` -- `‖∂_x^β e_k(x)‖ ≤ (2π)^{-d/2} |k|^{|β|}`,
  **uniform in `x`**;
* `norm_iteratedFDeriv_fourierMode_le` -- `‖∂^m e_k(x)‖ ≤ (2π)^{-d/2} (√d |k|)^m` (`M010.b`),
  the Fréchet-level bound `contDiff_tsum` wants in slice 8.

The two bounds are not redundant. The coordinate one is what the `W^{N,∞}` statement is phrased
against; the Fréchet one is what Mathlib's termwise-differentiation API consumes, and it pays a
dimension factor `√d` per order that the coordinate bound does not, because a Fréchet derivative on
the **sup-normed** `X d` is tested against the whole unit ball rather than one axis.

## The frequency functional, hoisted

`realDotCLM k : X d →L[ℝ] ℝ` realizes `x ↦ k·x` as a continuous linear map. The source introduces
it only in `M010.b`, where the operator-norm bound needs it; it is hoisted to the top here because
`fourierMode` *is* `e^{i·(realDotCLM k)}` up to a constant, which makes both the smoothness and the
single coordinate derivative one-line compositions. Its operator norm carries the dimension
constant

    ‖realDotCLM k‖ ≤ Cdim d * latticeNorm k,      Cdim d = √d,

by Cauchy-Schwarz `∑ⱼ|kⱼ| ≤ √d √(∑ⱼkⱼ²)` together with `|yⱼ| ≤ ‖y‖`, the latter being where the
sup norm on `X d` enters.

## The one dependency the source has that this repo refused

The source proves `coordDerivX_fourierMode` by citing
`FourierModeCalculus.hasDerivAt_fourierMode_coordinate` -- and `FourierModeCalculus` is one of the
two modules (548 lines) that slice 1 **declined to port** as a duplicate periodic-Fourier layer.

**Slice 1's docstring overstated the case**, saying "nothing in `FieldTrace` needs them (checked:
no reference anywhere in the block)". There is exactly one reference, this one, at
`FieldBound.lean:255`; the check behind that sentence was run against the *periodicity* and
*orthogonality* consumers and did not cover it. Corrected in `Base/FieldTrace/Field.lean`.

The refusal still stands, because the dependency is not needed: the derivative is
`fderiv ℝ (fun y => fourierMode k y) x = (e_k(x) · i) • ofRealCLM ∘ realDotCLM k`, obtained by
`HasFDerivAt.const_mul` + `.cexp` on the linear map above, and `coordDerivX` is that applied to
`Pi.single j 1`, where `realDotCLM k (Pi.single j 1) = kⱼ`. **Two `have`s replace a 250-line
module** -- the source routed through a one-dimensional line derivative because its `FourierModes`
layer had the line-derivative lemma already, not because the Fréchet route is harder.

## Migration notes

* **`fourierModeNormalization_nonneg` is not re-proved.** Slice 1 relocated it from the source's
  `private` copy in this file to `Base/FieldTrace/Field.lean`, next to its definition.
* **`|k| = latticeNorm k`** throughout, in place of the source's `Real.sqrt (latticeFreqSq k)`;
  `abs_intCast_le_latticeNorm` is the re-typed `abs_intCast_le_sqrt_latticeFreqSq`, and its proof
  is now `latticeNorm_sq` plus `Finset.single_le_sum` with no `Real.sqrt` manipulation.
* **`ContDiff ℝ ∞`, not `ContDiff ℝ ⊤`.** In current Mathlib `⊤ : WithTop ℕ∞` is `ω`
  (analyticity), a strictly stronger claim than the `C^∞` the source's docstring makes. The
  character is in fact analytic, but stating `∞` keeps the file honest about what is used and
  matches the rest of this block. `⊤` survives in one internal place, for the character on `ℝ`,
  where it is only a convenience for `le_top`.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 187-473 at TestProject tag
`phase4-reference` (`d806e17`). Statements verbatim modulo the `latticeNorm` re-typing, the
`ContDiff` order, and the `realDotCLM` re-proof of `coordDerivX_fourierMode`.
-/

open Geometry
open PeriodicBox
open CylinderFourier
open CoordSobolev
open PeriodicSynthesis
open scoped BigOperators ContDiff

namespace FieldTrace

noncomputable section

variable {d : ℕ}

/-! ## The frequency functional `x ↦ k·x` as a continuous linear map -/

/-- The dimension constant `Cdim d = √d`, the Cauchy-Schwarz factor in the operator norm of the
frequency functional on the **sup-normed** cover `X d`. It is `1` in dimension `1` and grows, which
is the honest price of measuring `X d` by `sup` rather than `ℓ²`. -/
noncomputable def Cdim (d : ℕ) : ℝ := Real.sqrt (d : ℝ)

theorem Cdim_nonneg (d : ℕ) : 0 ≤ Cdim d := Real.sqrt_nonneg _

/-- The `ℝ`-linear frequency functional `x ↦ k·x = ∑ⱼ kⱼxⱼ` as a continuous linear map
`X d →L[ℝ] ℝ`, built from the coordinate projections. -/
noncomputable def realDotCLM (k : LatticeVec d) : X d →L[ℝ] ℝ :=
  ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i

theorem realDotCLM_apply (k : LatticeVec d) (y : X d) :
    realDotCLM k y = mixedIntRealDot k y := by
  rw [realDotCLM, ContinuousLinearMap.sum_apply, mixedIntRealDot_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Pairing a frequency with the `j`-th coordinate direction returns `kⱼ`. This is the whole
content of the coordinate derivative of a Fourier mode. (A fact about slice 1's
`mixedIntRealDot`; kept here rather than in `Base/FieldTrace/Field.lean` because this is its only
consumer.) -/
theorem mixedIntRealDot_single (k : LatticeVec d) (j : Fin d) :
    mixedIntRealDot k (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
  rw [mixedIntRealDot_def, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem realDotCLM_single (k : LatticeVec d) (j : Fin d) :
    realDotCLM k (Pi.single j (1 : ℝ)) = (k j : ℝ) := by
  rw [realDotCLM_apply, mixedIntRealDot_single]

/-- The operator norm of the frequency functional: `‖Lₖ‖ ≤ √d · |k|`.

Cauchy-Schwarz gives `∑ⱼ|kⱼ| ≤ √d · √(∑ⱼkⱼ²) = √d · |k|`, and `|yⱼ| ≤ ‖y‖` holds because `X d`
carries the **sup** norm -- the one place in this file where that matters. -/
theorem norm_realDotCLM_le (k : LatticeVec d) :
    ‖realDotCLM k‖ ≤ Cdim d * latticeNorm k := by
  refine ContinuousLinearMap.opNorm_le_bound (realDotCLM k)
    (mul_nonneg (Cdim_nonneg d) (latticeNorm_nonneg k)) (fun y => ?_)
  rw [realDotCLM_apply, Real.norm_eq_abs, mixedIntRealDot_def]
  have hsum_le : (∑ i, |(k i : ℝ)|) ≤ Cdim d * latticeNorm k := by
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun i => |(k i : ℝ)|) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow] at hCS
    have habs : (∑ i : Fin d, |(k i : ℝ)| ^ 2) = ∑ i : Fin d, ((k i : ℝ)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs _)
    have hcard : (∑ _i : Fin d, (1 : ℝ)) = (d : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [habs, hcard, ← latticeNorm_eq_sqrt_sum] at hCS
    rw [Cdim, mul_comm (Real.sqrt (d : ℝ)) (latticeNorm k)]
    exact hCS
  calc |∑ i, (k i : ℝ) * y i|
      ≤ ∑ i, |(k i : ℝ) * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |(k i : ℝ)| * |y i| := Finset.sum_congr rfl (fun i _ => abs_mul _ _)
    _ ≤ ∑ i, |(k i : ℝ)| * ‖y‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm y i
    _ = (∑ i, |(k i : ℝ)|) * ‖y‖ := by rw [Finset.sum_mul]
    _ ≤ Cdim d * latticeNorm k * ‖y‖ :=
        mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)

/-! ## `M010.a` -- smoothness and the coordinate-derivative closed form -/

/-- The Fourier mode has constant modulus `‖e_k(x)‖ = (2π)^{-d/2}`: the exponential factor
`e^{i·(real)}` is unimodular. -/
theorem norm_fourierMode (k : LatticeVec d) (x : X d) :
    ‖fourierMode k x‖ = fourierModeNormalization d := by
  rw [fourierMode_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fourierModeNormalization_nonneg d),
    show Complex.I * (mixedIntRealDot k x : ℂ) = (mixedIntRealDot k x : ℂ) * Complex.I from
      mul_comm _ _, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The complexified frequency functional, as a continuous linear map `X d →L[ℝ] ℂ`. Introduced so
that both the smoothness and the derivative of `fourierMode` are compositions with a *linear* map
rather than hand-rolled sums. -/
noncomputable abbrev realDotCLMC (k : LatticeVec d) : X d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (realDotCLM k)

theorem realDotCLMC_apply (k : LatticeVec d) (y : X d) :
    realDotCLMC k y = ((mixedIntRealDot k y : ℝ) : ℂ) := by
  rw [realDotCLMC, ContinuousLinearMap.comp_apply, realDotCLM_apply, Complex.ofRealCLM_apply]

/-- **`M010.a.1`.** Each normalized Fourier mode is `C^∞` on `X d`: the exponential of a
continuous linear functional, scaled by a constant. -/
theorem fourierMode_contDiff (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun x : X d => fourierMode k x) := by
  have hdot : ContDiff ℝ ∞ (fun x : X d => realDotCLMC k x) := (realDotCLMC k).contDiff
  have hfun : (fun x : X d => fourierMode k x)
      = fun x : X d => (fourierModeNormalization d : ℂ)
          * Complex.exp (Complex.I * realDotCLMC k x) := by
    funext x
    rw [fourierMode_def, realDotCLMC_apply]
  rw [hfun]
  exact contDiff_const.mul ((contDiff_const.mul hdot).cexp)

theorem fourierMode_differentiable (k : LatticeVec d) :
    Differentiable ℝ (fun x : X d => fourierMode k x) :=
  (fourierMode_contDiff k).differentiable (by simp)

/-- The Fréchet derivative of a Fourier mode in closed form:
`D e_k(x) = (e_k(x) · i) • (ofRealCLM ∘ Lₖ)`.

**This is what replaces the source's `FourierModeCalculus` dependency** (see the module docstring):
`HasFDerivAt.const_mul` on the linear map, then `.cexp`, then the outer constant. -/
theorem hasFDerivAt_fourierMode (k : LatticeVec d) (x : X d) :
    HasFDerivAt (fun y : X d => fourierMode k y)
      ((fourierModeNormalization d : ℂ) •
        (Complex.exp (Complex.I * realDotCLMC k x) • (Complex.I • realDotCLMC k))) x := by
  have hfun : (fun y : X d => fourierMode k y)
      = fun y : X d => (fourierModeNormalization d : ℂ)
          * Complex.exp (Complex.I * realDotCLMC k y) := by
    funext y
    rw [fourierMode_def, realDotCLMC_apply]
  rw [hfun]
  exact (((realDotCLMC k).hasFDerivAt.const_mul Complex.I).cexp).const_mul _

/-- **`M010.a.2`.** The single coordinate derivative pulls down the factor `i kⱼ`:
`∂_{xⱼ} e_k = (i kⱼ) e_k`. -/
theorem coordDerivX_fourierMode (k : LatticeVec d) (j : Fin d) :
    coordDerivX j (fun x : X d => fourierMode k x)
      = fun x : X d => Complex.I * (k j : ℂ) * fourierMode k x := by
  funext x
  rw [coordDerivX_def, (hasFDerivAt_fourierMode k x).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, realDotCLMC, fourierMode_def,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, realDotCLM_apply,
    mixedIntRealDot_single]
  push_cast
  ring

/-- Linearity of the coordinate derivative in a constant complex factor. General; kept here rather
than in `Base/CoordSobolev.lean`, which is written to a promotion standard (noted in the promotion
ledger against `M4`). **Public since slice 8**, whose `Termwise` module differentiates a
constant multiple of a mode and so needs it across a file boundary. -/
theorem coordDerivX_const_mul (j : Fin d) (c : ℂ) {g : X d → ℂ}
    (hg : Differentiable ℝ g) :
    coordDerivX j (fun x => c * g x) = fun x => c * coordDerivX j g x := by
  funext x
  rw [coordDerivX_def, coordDerivX_def]
  have h : HasFDerivAt (fun y : X d => c * g y) (c • fderiv ℝ g x) x :=
    ((hg x).hasFDerivAt).const_mul c
  have h2 := DFunLike.congr_fun h.fderiv (Pi.single j (1 : ℝ))
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul] at h2
  exact h2

/-- Iterating the `j`-th coordinate derivative `n` times on `c·e_k` pulls down `(i kⱼ)^n`. -/
private theorem coordDerivX_iterate_fourierMode (k : LatticeVec d) (j : Fin d) (c : ℂ) (n : ℕ) :
    (coordDerivX j)^[n] (fun x : X d => c * fourierMode k x)
      = fun x : X d => c * (Complex.I * (k j : ℂ)) ^ n * fourierMode k x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih,
      coordDerivX_const_mul j (c * (Complex.I * (k j : ℂ)) ^ n) (fourierMode_differentiable k),
      coordDerivX_fourierMode]
    funext x
    simp only [pow_succ]
    ring

/-- Folding the multi-index derivative over a list of axes produces the running product of the
per-axis factors `(i kⱼ)^{βⱼ}`. -/
private theorem foldr_coordDerivX_fourierMode (k : LatticeVec d) (β : Fin d → ℕ) (c : ℂ)
    (L : List (Fin d)) :
    L.foldr (fun j g => (coordDerivX j)^[β j] g) (fun x : X d => c * fourierMode k x)
      = fun x : X d => (c * (L.map (fun j => (Complex.I * (k j : ℂ)) ^ β j)).prod)
          * fourierMode k x := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.foldr_cons, ih, coordDerivX_iterate_fourierMode]
    simp only [List.map_cons, List.prod_cons]
    funext x
    ring

/-- **`M010.a.3`.** The iterated coordinate-derivative closed form:

    ∂_x^β e_k(x) = (∏ⱼ (i kⱼ)^{βⱼ}) · e_k(x).

Exact, not an estimate; the fold order of `iteratedCoordDerivX` is immaterial because the factors
commute. -/
theorem iteratedCoordDerivX_fourierMode (β : Fin d → ℕ) (k : LatticeVec d) (x : X d) :
    iteratedCoordDerivX β (fun x : X d => fourierMode k x) x
      = (∏ j, (Complex.I * (k j : ℂ)) ^ β j) * fourierMode k x := by
  have hfun : (fun x : X d => fourierMode k x)
      = (fun x : X d => (1 : ℂ) * fourierMode k x) := by
    funext y; rw [one_mul]
  rw [iteratedCoordDerivX_def, hfun, foldr_coordDerivX_fourierMode k β 1 (List.finRange d)]
  simp only [one_mul]
  rw [Fin.prod_univ_def]

/-- `|kⱼ| ≤ |k|`: a single coordinate is dominated by the `ℓ²` norm, since `kⱼ² ≤ ∑ᵢkᵢ² = |k|²`.
The source's `abs_intCast_le_sqrt_latticeFreqSq`, re-typed -- `latticeNorm_sq` removes the
`Real.sqrt` bookkeeping entirely. -/
theorem abs_intCast_le_latticeNorm (k : LatticeVec d) (j : Fin d) :
    |(k j : ℝ)| ≤ latticeNorm k := by
  rw [← Real.sqrt_sq_eq_abs, latticeNorm_eq_sqrt_sum]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => ((k i : ℝ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

/-- **`M010.a.4`.** The coordinate-derivative bound, **uniform in `x`**:

    ‖∂_x^β e_k(x)‖ ≤ (2π)^{-d/2} · |k|^{|β|}.

The mode has constant modulus, so the only content is `‖∏ⱼ(i kⱼ)^{βⱼ}‖ ≤ |k|^{∑ⱼβⱼ}`, factorwise
from `|kⱼ| ≤ |k|`. **No dimension constant here** -- contrast `M010.b`. -/
theorem norm_iteratedCoordDerivX_fourierMode_le (β : Fin d → ℕ) (k : LatticeVec d) (x : X d) :
    ‖iteratedCoordDerivX β (fun x : X d => fourierMode k x) x‖
      ≤ fourierModeNormalization d * latticeNorm k ^ (∑ i, β i) := by
  rw [iteratedCoordDerivX_fourierMode, norm_mul, norm_fourierMode]
  have hN : 0 ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hbound : ‖∏ j, (Complex.I * (k j : ℂ)) ^ β j‖ ≤ latticeNorm k ^ (∑ i, β i) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
    rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_intCast_le_latticeNorm k i) (β i)
  calc ‖∏ j, (Complex.I * (k j : ℂ)) ^ β j‖ * fourierModeNormalization d
      ≤ latticeNorm k ^ (∑ i, β i) * fourierModeNormalization d :=
        mul_le_mul_of_nonneg_right hbound hN
    _ = fourierModeNormalization d * latticeNorm k ^ (∑ i, β i) := by ring

/-! ## `M010.b` -- the uniform iterated-Fréchet bound

`contDiff_tsum` (slice 8) needs a bound on `‖iteratedFDeriv ℝ m e_k x‖` that is **uniform in `x`**.
Writing `e_k = (2π)^{-d/2} • (ψ ∘ Lₖ)` for the character `ψ t = e^{it}` on `ℝ` reduces the iterated
Fréchet derivative to the one-dimensional `iteratedDeriv` of `ψ`, which is `iᵐ e^{it}` and so has
unit modulus, while the composition costs `‖Lₖ‖^m`. Keeping `ψ`'s domain on `ℝ` is what lets
`norm_iteratedFDeriv_eq_norm_iteratedDeriv` apply with no scalar restriction.
-/

/-- The one-dimensional iterated derivative of the character `t ↦ e^{it}`: `(d/dt)^m e^{it} =
i^m e^{it}`. -/
private theorem iteratedDeriv_expChar (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ))) t
      = Complex.I ^ m * Complex.exp (Complex.I * (t : ℂ)) := by
  have hbase : ∀ s : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
      (Complex.exp (Complex.I * (s : ℂ)) * Complex.I) s := by
    intro s
    have hlin : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).const_mul Complex.I
    simpa using hlin.cexp.comp_ofReal
  induction m generalizing t with
  | zero => rw [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have hd : HasDerivAt (fun s : ℝ => Complex.I ^ n * Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I ^ n * (Complex.exp (Complex.I * (t : ℂ)) * Complex.I)) t :=
      (hbase t).const_mul (Complex.I ^ n)
    rw [hd.deriv]
    ring

/-- The iterated `ℝ`-Fréchet derivative of the character has unit norm: `‖∂^m ψ(t)‖ = 1`. -/
private theorem norm_iteratedFDeriv_expChar (m : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ m (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ))) t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expChar, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, mul_comm Complex.I (t : ℂ)]
  exact Complex.norm_exp_ofReal_mul_I t

/-- **`M010.b`.** The Fréchet bound, **uniform in `x`**:

    ‖∂^m e_k(x)‖ ≤ (2π)^{-d/2} · (√d · |k|)^m.

The `√d` per order is `norm_realDotCLM_le`'s Cauchy-Schwarz factor and is **not** an artefact of
the proof: on the sup-normed `X d` the functional `x ↦ k·x` genuinely has operator norm `∑ⱼ|kⱼ|`,
which exceeds `|k|`. Feeds `contDiff_tsum` in slice 8. -/
theorem norm_iteratedFDeriv_fourierMode_le (m : ℕ) (k : LatticeVec d) (x : X d) :
    ‖iteratedFDeriv ℝ m (fun x : X d => fourierMode k x) x‖
      ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) ^ m := by
  set ψ : ℝ → ℂ := fun y => Complex.exp (Complex.I * (y : ℂ)) with hψ
  have hψ_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) ψ := by
    rw [hψ]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hgcdAt : ContDiffAt ℝ (m : WithTop ℕ∞) (ψ ∘ realDotCLM k) x :=
    (hψ_cd.comp (realDotCLM k).contDiff).contDiffAt.of_le le_top
  have hfun : (fun x : X d => fourierMode k x)
      = fun x => (fourierModeNormalization d : ℂ) • (ψ ∘ realDotCLM k) x := by
    funext y
    simp only [Function.comp_apply, hψ, realDotCLM_apply, smul_eq_mul, fourierMode_def]
  have hcomp : iteratedFDeriv ℝ m (ψ ∘ realDotCLM k) x
      = (iteratedFDeriv ℝ m ψ (realDotCLM k x)).compContinuousLinearMap
          (fun _ => realDotCLM k) :=
    (realDotCLM k).iteratedFDeriv_comp_right hψ_cd x le_top
  calc ‖iteratedFDeriv ℝ m (fun x : X d => fourierMode k x) x‖
      = ‖(fourierModeNormalization d : ℂ) • iteratedFDeriv ℝ m (ψ ∘ realDotCLM k) x‖ := by
        rw [hfun, iteratedFDeriv_const_smul_apply' hgcdAt]
    _ = fourierModeNormalization d * ‖iteratedFDeriv ℝ m (ψ ∘ realDotCLM k) x‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (fourierModeNormalization_nonneg d)]
    _ ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (fourierModeNormalization_nonneg d)
        rw [hcomp]
        calc ‖(iteratedFDeriv ℝ m ψ (realDotCLM k x)).compContinuousLinearMap
                (fun _ => realDotCLM k)‖
            ≤ ‖iteratedFDeriv ℝ m ψ (realDotCLM k x)‖ * ∏ _i : Fin m, ‖realDotCLM k‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ = ‖iteratedFDeriv ℝ m ψ (realDotCLM k x)‖ * ‖realDotCLM k‖ ^ m := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ‖realDotCLM k‖ ^ m := by rw [hψ, norm_iteratedFDeriv_expChar, one_mul]
          _ ≤ (Cdim d * latticeNorm k) ^ m :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_realDotCLM_le k) m

end

end FieldTrace
