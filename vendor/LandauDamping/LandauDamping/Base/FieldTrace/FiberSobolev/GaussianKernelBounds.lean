import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound

/-!
# The Gaussian kernel `ϑ̂_ε`: smoothness, `L¹`/`L²`, and derivative `L¹` norms -- P00A `M008.b`

The convolution kernel of `J_ε` is `ϑ̂_ε(η) = (π/ε²)^{d/2} e^{-‖η‖²/(4ε²)}`. This module
establishes everything the convolution-smoothness argument of `M008.d` needs about it:
`C^∞`, `L¹`, `L²`, and **integrability of every iterated coordinate derivative**, together
with the aggregate `L¹`-derivative bookkeeping (`thetaDerivL1`, `youngConst`) that `M008.e`
consumes.

## The one structural idea: the kernel is a coordinate product

    ↑ϑ̂_ε(η) = ∏ᵢ gfac_ε(ηᵢ),        gfac_ε(t) = (π/ε²)^{1/2} e^{-t²/(4ε²)}

(`key_eq`). Everything follows:

* multi-index derivatives factor coordinatewise (`iteratedCoordDerivX_prodCoordFun`), so a
  `d`-dimensional derivative question becomes `d` one-dimensional ones;
* each 1-D factor `deriv^[m] gfac_ε` is `(polynomial)·Gaussian` -- the Hermite closure
  `(P e^{-at²})' = (P' - 2at P) e^{-at²}` (`iterate_deriv_constGauss`) -- hence integrable
  (`integrable_polyGauss`);
* the product of integrable 1-D factors is integrable on the product measure
  (`Integrable.fintype_prod`).

## Why this module works on `X d`, and why that is not a regression

**It is stated on the sup-normed `X d = Fin d → ℝ`, not on `EuclideanSpace`**, which is where
Stage 4 put the velocity frequency. That is deliberate, and it is the point at which the
Stage-5 velocity re-typing is settled for the whole of `M008`.

The reason is the last bullet above: `volume_pi` and `Integrable.fintype_prod` need the
**literal `Pi` structure** of `Fin d → ℝ`. `EuclideanSpace ℝ (Fin d)` is `WithLp 2 (Fin d → ℝ)`
and its volume is *defined through* the re-norming, so working there would mean re-deriving the
coordinate product rule against `EuclideanSpace` projections and re-deriving the product
integrability -- for no gain, since slice 3's `M007.g` already transfers both directions for
free.

So the adopted route is: **do the derivative work on `X d` for the pulled-back kernel
`thetaepsFourierX`, and transfer with `M007.g` where an `E`-side statement is wanted.** In
particular `S3RegE_of_S3RegX` at `g := fibre ∘ xToEuclidean` yields `S3RegE q fibre`, so the
bridge ported in slice 3 is load-bearing rather than decorative. `SymbolBound`'s docstring
records the same decision from the `E` side.

`thetaepsFourierX ε η := thetaepsFourier ε (xToEuclidean η)` is the pullback, and
`normSq_xToEuclidean` is the one-line identity `‖xToEuclidean η‖² = ∑ᵢ ηᵢ²` that makes the
Gaussian factor. Under the Stage-4 re-typing this replaces the source's `etaFreqSq`, whose
*definition* was that sum.

## Constants stay opaque

`thetaDerivL1 ε α` and `youngConst ε q` are named and only their sign is exported
(`thetaDerivL1_nonneg`, `youngConst_pos`). No downstream consumer reads a value; `youngConst`'s
positivity comes from the `α = 0` term being `‖ϑ̂_ε‖_{L¹} > 0`, which needs `0 < ε`.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1562-1898 (milestone
`M008.b`) at TestProject tag `phase4-reference` (`d806e17`). The coordinate-product and 1-D
Gaussian machinery is verbatim -- it was already on `X d`. The kernel-specific lemmas are
restated for the pullback `thetaepsFourierX`, with `etaFreqSq η` becoming `∑ᵢ ηᵢ²`.
-/

open MeasureTheory
open CylinderFourier
open CoordSobolev
open Geometry
open MultiIndex
open scoped BigOperators ENNReal NNReal ContDiff

namespace FieldTrace

variable {d : ℕ} {ε : ℝ}

/-! ## The pullback of the kernel to `X d` -/

/-- `‖xToEuclidean η‖² = ∑ᵢ ηᵢ²`: the re-norming does not change coordinates, so the Euclidean
norm of the image is the `ℓ²` norm of the original tuple. Replaces the source's `etaFreqSq`. -/
theorem normSq_xToEuclidean (η : X d) : ‖xToEuclidean η‖ ^ 2 = ∑ i, (η i) ^ 2 :=
  normSq_eq_sum _

/-- The Gaussian kernel `ϑ̂_ε` pulled back to the sup-normed `X d`, where the coordinate-product
factorization below is available. See the module docstring. -/
noncomputable def thetaepsFourierX (ε : ℝ) (η : X d) : ℝ :=
  thetaepsFourier ε (xToEuclidean η)

theorem thetaepsFourierX_pos (hε : 0 < ε) (η : X d) : 0 < thetaepsFourierX ε η :=
  thetaepsFourier_pos hε _

theorem thetaepsFourierX_nonneg (hε : 0 < ε) (η : X d) : 0 ≤ thetaepsFourierX ε η :=
  (thetaepsFourierX_pos hε η).le

/-! ## The per-coordinate Gaussian -/

/-- Gaussian rate `1/(4ε²)` -- the `η`-exponent coefficient of `ϑ̂_ε`. -/
noncomputable def thetaGaussRate (ε : ℝ) : ℝ := 1 / (4 * ε ^ 2)

/-- Per-coordinate constant `(π/ε²)^{1/2}`, the `d`-th root of the `ϑ̂_ε` prefactor. -/
noncomputable def thetaGaussCoord (ε : ℝ) : ℝ := (Real.pi / ε ^ 2) ^ ((1 : ℝ) / 2)

/-- A single per-coordinate Gaussian factor, `ℂ`-valued. The `ℂ`-lift of `ϑ̂_ε` is the
coordinate product of these (`key_eq`). -/
noncomputable def thetaGaussFactor (ε : ℝ) : ℝ → ℂ :=
  fun t => ((thetaGaussCoord ε : ℝ) : ℂ) * (Real.exp (-(thetaGaussRate ε) * t ^ 2) : ℂ)

theorem thetaGaussRate_pos (hε : 0 < ε) : 0 < thetaGaussRate ε := by
  rw [thetaGaussRate]
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hε 2))

/-- Coordinate product `η ↦ ∏ᵢ hᵢ(ηᵢ)`. -/
noncomputable def prodCoordFun (h : Fin d → ℝ → ℂ) : X d → ℂ :=
  fun η => ∏ i, h i (η i)

/-! ## 1-D Gaussian derivative structure -/

/-- **The Hermite closure.** Each iterated derivative of `t ↦ c·e^{-a t²}` is
`(polynomial)·e^{-a t²}`, because `(P e^{-at²})' = (P' - 2at P) e^{-at²}` keeps the shape. -/
theorem iterate_deriv_constGauss (c : ℂ) (a : ℝ) (m : ℕ) :
    ∃ p : Polynomial ℂ,
      deriv^[m] (fun t : ℝ => c * (Real.exp (-a * t ^ 2) : ℂ))
        = fun t : ℝ => Polynomial.eval (↑t : ℂ) p * (Real.exp (-a * t ^ 2) : ℂ) := by
  induction m with
  | zero => exact ⟨Polynomial.C c, by funext t; simp⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p + Polynomial.C (-(2 * (a : ℂ))) * (Polynomial.X * p), ?_⟩
    funext t
    rw [Function.iterate_succ_apply', hp]
    have hu : HasDerivAt (fun s : ℝ => Polynomial.eval (↑s : ℂ) p)
        (Polynomial.eval (↑t : ℂ) (Polynomial.derivative p)) t := by
      have h1 := Polynomial.hasDerivAt p (↑t : ℂ)
      have h2 : HasDerivAt (fun s : ℝ => (↑s : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      simpa only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using!
        (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
    have hs2 := (hasDerivAt_pow 2 t).const_mul (-a)
    have hE := hs2.exp
    have hEc := hE.ofReal_comp
    have hmul : HasDerivAt
        (fun y : ℝ => Polynomial.eval (↑y : ℂ) p * (Real.exp (-a * y ^ 2) : ℂ)) _ t := hu.mul hEc
    rw [hmul.deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring

/-- `(polynomial)·e^{-a t²}` is integrable on `ℝ` for `a > 0`: a finite sum of monomial
Gaussians, each `integrable_rpow_mul_exp_neg_mul_sq`. -/
theorem integrable_polyGauss (p : Polynomial ℂ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => Polynomial.eval (↑t : ℂ) p * (Real.exp (-a * t ^ 2) : ℂ)) := by
  have key : (fun t : ℝ => Polynomial.eval (↑t : ℂ) p * (Real.exp (-a * t ^ 2) : ℂ))
      = fun t : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * ((↑t : ℂ) ^ i * (Real.exp (-a * t ^ 2) : ℂ)) := by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [key]
  apply MeasureTheory.integrable_finsetSum
  intro i _
  apply Integrable.const_mul
  have hreal : Integrable (fun t : ℝ => t ^ i * Real.exp (-a * t ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha
      (show (-1 : ℝ) < (i : ℝ) by have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith)
    refine h.congr (Filter.Eventually.of_forall (fun t => ?_))
    simp [Real.rpow_natCast]
  refine hreal.ofReal.congr (Filter.Eventually.of_forall (fun t => ?_))
  change (↑(t ^ i * Real.exp (-a * t ^ 2)) : ℂ) = (↑t : ℂ) ^ i * (Real.exp (-a * t ^ 2) : ℂ)
  push_cast; ring

/-! ## Multi-index derivatives of a coordinate product -/

/-- `∂_{x_j} ∏ᵢ hᵢ(xᵢ)` differentiates only the `j`-th factor. The product rule
(`HasFDerivAt.finset_prod`) followed by the observation that `Pi.single j 1` kills every term
of the resulting sum but the `j`-th. -/
theorem coordDerivX_prodCoordFun (j : Fin d) (h : Fin d → ℝ → ℂ)
    (hd : ∀ i, Differentiable ℝ (h i)) :
    coordDerivX j (prodCoordFun h) = prodCoordFun (Function.update h j (deriv (h j))) := by
  funext η
  have hfac : ∀ i, HasFDerivAt (fun x : X d => h i (x i))
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (h i) (η i))).comp
          (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ))) η := by
    intro i
    have hinner : HasFDerivAt (h i)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (h i) (η i))) (η i) :=
      (hd i (η i)).hasDerivAt.hasFDerivAt
    exact hinner.comp η (hasFDerivAt_apply i η)
  have hprod : HasFDerivAt (prodCoordFun h)
      (∑ i, (∏ l ∈ Finset.univ.erase i, h l (η l)) •
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (h i) (η i))).comp
          (ContinuousLinearMap.proj i : X d →L[ℝ] ℝ))) η :=
    HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hfac i)
  rw [coordDerivX_def, hprod.fderiv, ContinuousLinearMap.sum_apply, Finset.sum_eq_single j]
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, one_smul, smul_eq_mul]
    unfold prodCoordFun
    rw [← Finset.prod_erase_mul Finset.univ
        (fun i => Function.update h j (deriv (h j)) i (η i)) (Finset.mem_univ j),
      Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · intro i _ hij
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hij, zero_smul, smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Iterating `∂_{x_j}` applies `deriv^[m]` to the `j`-th factor. -/
theorem iterate_coordDerivX_prodCoordFun (j : Fin d) (m : ℕ) (h : Fin d → ℝ → ℂ)
    (hsm : ∀ i, ContDiff ℝ ∞ (h i)) :
    (coordDerivX j)^[m] (prodCoordFun h)
      = prodCoordFun (Function.update h j (deriv^[m] (h j))) := by
  induction m generalizing h with
  | zero => simp [Function.update_eq_self]
  | succ m ih =>
    have hd' : ∀ i, Differentiable ℝ (Function.update h j (deriv^[m] (h j)) i) := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        exact (ContDiff.iterate_deriv m (hsm i)).differentiable (by simp)
      · rw [Function.update_of_ne hij]
        exact (hsm i).differentiable (by simp)
    rw [Function.iterate_succ_apply' deriv m (h j), Function.iterate_succ_apply', ih h hsm,
      coordDerivX_prodCoordFun j (Function.update h j (deriv^[m] (h j))) hd',
      Function.update_self, Function.update_idem]

/-- **The factorization of multi-index derivatives**:
`∂_x^α ∏ᵢ hᵢ(xᵢ) = ∏ᵢ (deriv^[αᵢ] hᵢ)(xᵢ)`.

The induction tracks *which coordinates have already been differentiated*, and needs
`List.finRange`'s nodup-ness so that no coordinate is visited twice. -/
theorem iteratedCoordDerivX_prodCoordFun (α : Fin d → ℕ) (h : Fin d → ℝ → ℂ)
    (hsm : ∀ i, ContDiff ℝ ∞ (h i)) :
    iteratedCoordDerivX α (prodCoordFun h)
      = prodCoordFun (fun i => deriv^[α i] (h i)) := by
  have hfold : ∀ (l : List (Fin d)), l.Nodup →
      l.foldr (fun j g => (coordDerivX j)^[α j] g) (prodCoordFun h)
        = prodCoordFun (fun i => if i ∈ l then deriv^[α i] (h i) else h i) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨hat, ht⟩ := hl
      have hcd : ∀ i, ContDiff ℝ ∞ ((fun i => if i ∈ t then deriv^[α i] (h i) else h i) i) := by
        intro i
        by_cases hit : i ∈ t
        · simpa [hit] using ContDiff.iterate_deriv (α i) (hsm i)
        · simpa [hit] using hsm i
      rw [List.foldr_cons, ih ht,
        iterate_coordDerivX_prodCoordFun a (α a)
          (fun i => if i ∈ t then deriv^[α i] (h i) else h i) hcd]
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia; simp [Function.update_self, hat]
      · simp [List.mem_cons, hia]
  rw [iteratedCoordDerivX, hfold (List.finRange d) (List.nodup_finRange d)]
  congr 1
  funext i
  rw [if_pos (List.mem_finRange i)]

/-! ## The Gaussian product representation -/

theorem htheta_form (η : X d) :
    thetaepsFourierX ε η
      = (Real.pi / ε ^ 2) ^ ((d : ℝ) / 2)
        * Real.exp (-(thetaGaussRate ε) * ∑ i, (η i) ^ 2) := by
  rw [thetaepsFourierX, thetaepsFourier_def, normSq_xToEuclidean, thetaGaussRate]
  congr 1
  congr 1
  ring

theorem thetaGaussCoord_pow_eq :
    (Real.pi / ε ^ 2) ^ ((d : ℝ) / 2) = (thetaGaussCoord ε) ^ d := by
  rw [thetaGaussCoord, ← Real.rpow_natCast ((Real.pi / ε ^ 2) ^ ((1 : ℝ) / 2)) d,
    ← Real.rpow_mul (div_nonneg Real.pi_pos.le (sq_nonneg ε))]
  congr 1
  ring

theorem thetaGauss_prod (η : X d) :
    thetaepsFourierX ε η
      = ∏ i, (thetaGaussCoord ε * Real.exp (-(thetaGaussRate ε) * (η i) ^ 2)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, htheta_form, ← thetaGaussCoord_pow_eq]

/-- **The coordinate-product representation.** Everything in this module follows from it. -/
theorem key_eq :
    (fun η : X d => (thetaepsFourierX ε η : ℂ))
      = prodCoordFun (fun _ : Fin d => thetaGaussFactor ε) := by
  funext η
  unfold prodCoordFun
  rw [thetaGauss_prod, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.ofReal_mul]
  rfl

theorem contDiff_thetaGaussFactor : ContDiff ℝ ∞ (thetaGaussFactor ε) := by
  unfold thetaGaussFactor
  refine contDiff_const.mul ?_
  exact Complex.ofRealCLM.contDiff.comp (ContDiff.exp (contDiff_const.mul (contDiff_id.pow 2)))

/-! ## The `M008.b` deliverables -/

/-- **`M008.b`.** The `ℂ`-lift of `ϑ̂_ε` is `C^∞`. -/
theorem contDiff_thetaepsFourierC :
    ContDiff ℝ ∞ (fun η : X d => (thetaepsFourierX ε η : ℂ)) := by
  have hsum : ContDiff ℝ ∞ (fun η : X d => ∑ i, (η i) ^ 2) :=
    ContDiff.sum (fun i _ => (contDiff_pi.mp contDiff_id i).pow 2)
  have hcontReal : ContDiff ℝ ∞ (fun η : X d => thetaepsFourierX ε η) := by
    have hform : (fun η : X d => thetaepsFourierX ε η)
        = fun η : X d => (Real.pi / ε ^ 2) ^ ((d : ℝ) / 2)
            * Real.exp (-(thetaGaussRate ε) * ∑ i, (η i) ^ 2) := by
      funext η; exact htheta_form η
    rw [hform]
    exact contDiff_const.mul (ContDiff.exp (contDiff_const.mul hsum))
  exact Complex.ofRealCLM.contDiff.comp hcontReal

/-- **`M008.b` (Gaussian integrability on `X d`).** The multivariate Gaussian is integrable.

**Note how much cheaper this is than its `E`-side twin** (`SymbolBound`'s
`integrable_gaussian_normSq`): here `volume_pi` applies directly, because `X d` *is* the `Pi`
type. That asymmetry is the whole reason this module lives on `X d`. -/
theorem integrable_gaussian_sumSq {c : ℝ} (hc : 0 < c) :
    Integrable (fun η : X d => Real.exp (-c * ∑ i, (η i) ^ 2)) volume := by
  have hfac : (fun η : X d => Real.exp (-c * ∑ i, (η i) ^ 2))
      = fun η : X d => ∏ i, Real.exp (-c * (η i) ^ 2) := by
    funext η
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hfac, volume_pi]
  exact Integrable.fintype_prod (f := fun _ : Fin d => fun t : ℝ => Real.exp (-c * t ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_mul_sq hc)

/-- **`M008.b`.** `ϑ̂_ε` (real-valued) is integrable. -/
theorem integrable_thetaepsFourier_real (hε : 0 < ε) :
    Integrable (fun η : X d => thetaepsFourierX ε η) := by
  have hg := (integrable_gaussian_sumSq (d := d) (thetaGaussRate_pos hε)).const_mul
    ((Real.pi / ε ^ 2) ^ ((d : ℝ) / 2))
  refine hg.congr (Filter.Eventually.of_forall (fun η => ?_))
  change (Real.pi / ε ^ 2) ^ ((d : ℝ) / 2)
      * Real.exp (-(thetaGaussRate ε) * ∑ i, (η i) ^ 2) = thetaepsFourierX ε η
  rw [htheta_form]

/-- **`M008.b`.** The `ℂ`-lift is integrable. -/
theorem integrable_thetaepsFourierC (hε : 0 < ε) :
    Integrable (fun η : X d => (thetaepsFourierX ε η : ℂ)) :=
  (integrable_thetaepsFourier_real hε).ofReal

/-- **`M008.b`.** The `ℂ`-lift is `L²`: its square is the Gaussian at twice the rate. -/
theorem memLp_thetaepsFourierC (hε : 0 < ε) :
    MemLp (fun η : X d => (thetaepsFourierX ε η : ℂ)) 2 volume := by
  have hcont : Continuous (fun η : X d => (thetaepsFourierX ε η : ℂ)) :=
    contDiff_thetaepsFourierC.continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hrate2 : (0 : ℝ) < 2 * thetaGaussRate ε := mul_pos (by norm_num) (thetaGaussRate_pos hε)
  have hsq : Integrable (fun η : X d => (thetaepsFourierX ε η) ^ 2) := by
    have hg := (integrable_gaussian_sumSq (d := d) hrate2).const_mul
      (((Real.pi / ε ^ 2) ^ ((d : ℝ) / 2)) ^ 2)
    refine hg.congr (Filter.Eventually.of_forall (fun η => ?_))
    change ((Real.pi / ε ^ 2) ^ ((d : ℝ) / 2)) ^ 2
        * Real.exp (-(2 * thetaGaussRate ε) * ∑ i, (η i) ^ 2) = thetaepsFourierX ε η ^ 2
    rw [htheta_form, mul_pow]
    congr 1
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine hsq.congr (Filter.Eventually.of_forall (fun η => ?_))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Each 1-D iterated derivative of the per-coordinate factor is integrable. -/
theorem integrable_iterate_deriv_thetaGaussFactor (hε : 0 < ε) (m : ℕ) :
    Integrable (deriv^[m] (thetaGaussFactor ε)) := by
  obtain ⟨p, hp⟩ := iterate_deriv_constGauss (↑(thetaGaussCoord ε)) (thetaGaussRate ε) m
  have hpf : deriv^[m] (thetaGaussFactor ε)
      = fun t : ℝ => Polynomial.eval (↑t : ℂ) p
          * (Real.exp (-(thetaGaussRate ε) * t ^ 2) : ℂ) := hp
  rw [hpf]
  exact integrable_polyGauss p (thetaGaussRate_pos hε)

/-- **`M008.b`, the deliverable that `M008.d` needs.** For **every** multi-index `α`, the
iterated coordinate derivative `∂_η^α (↑ϑ̂_ε)` is integrable.

`α` is unrestricted -- no `|α| ≤ q` -- which is what lets the convolution-smoothness argument
differentiate under the integral to arbitrary order. -/
theorem integrable_iteratedCoordDerivX_thetaepsFourierC (hε : 0 < ε) (α : Fin d → ℕ) :
    Integrable (iteratedCoordDerivX α (fun η : X d => (thetaepsFourierX ε η : ℂ))) := by
  rw [key_eq, iteratedCoordDerivX_prodCoordFun α (fun _ => thetaGaussFactor ε)
    (fun _ => contDiff_thetaGaussFactor)]
  unfold prodCoordFun
  rw [volume_pi]
  exact Integrable.fintype_prod (fun i => integrable_iterate_deriv_thetaGaussFactor hε (α i))

/-- **`M008.b`.** The per-multi-index `L¹` norm `‖∂^α ϑ̂_ε‖_{L¹}`. Opaque; only its sign is
exported. -/
noncomputable def thetaDerivL1 (ε : ℝ) (α : Fin d → ℕ) : ℝ :=
  ∫ η : X d, ‖iteratedCoordDerivX α (fun η' => (thetaepsFourierX ε η' : ℂ)) η‖

theorem thetaDerivL1_nonneg (α : Fin d → ℕ) : 0 ≤ thetaDerivL1 ε α :=
  integral_nonneg (fun _ => norm_nonneg _)

/-- **`M008.b`.** The aggregate Young constant `√(∑_{|α|≤q} ‖∂^α ϑ̂_ε‖_{L¹}²)`. -/
noncomputable def youngConst (ε : ℝ) (q : ℕ) : ℝ :=
  Real.sqrt (∑ α ∈ multiIndexLeDeg d q, (thetaDerivL1 ε α) ^ 2)

/-- **`M008.b`.** `youngConst ε q > 0`, from the `α = 0` term alone: it is `‖ϑ̂_ε‖_{L¹}`, and the
kernel is everywhere strictly positive. **This is the only place `0 < ε` is needed for the
constant** -- at `ε = 0` the kernel degenerates. -/
theorem youngConst_pos (hε : 0 < ε) (q : ℕ) : 0 < youngConst (d := d) ε q := by
  rw [youngConst, Real.sqrt_pos]
  have h0mem : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d q := mem_multiIndexLeDeg.mpr (by simp)
  have hval : thetaDerivL1 ε (0 : Fin d → ℕ) = ∫ η : X d, thetaepsFourierX ε η := by
    rw [thetaDerivL1]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun η => ?_))
    have hz : iteratedCoordDerivX (0 : Fin d → ℕ) (fun η' => (thetaepsFourierX ε η' : ℂ))
        = fun η' => (thetaepsFourierX ε η' : ℂ) := by
      change iteratedCoordDerivX (fun _ : Fin d => (0 : ℕ)) _ = _
      exact iteratedCoordDerivX_zero (fun η' : X d => (thetaepsFourierX ε η' : ℂ))
    rw [hz]
    simp only [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (thetaepsFourierX_nonneg hε η)]
  have hpos0 : 0 < thetaDerivL1 ε (0 : Fin d → ℕ) := by
    rw [hval, integral_pos_iff_support_of_nonneg (fun η => thetaepsFourierX_nonneg hε η)
      (integrable_thetaepsFourier_real hε)]
    have hsupp : Function.support (fun η : X d => thetaepsFourierX ε η) = Set.univ :=
      Set.eq_univ_of_forall (fun η => ne_of_gt (thetaepsFourierX_pos hε η))
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  exact lt_of_lt_of_le (pow_pos hpos0 2)
    (Finset.single_le_sum (f := fun α => (thetaDerivL1 ε α) ^ 2)
      (fun α _ => sq_nonneg _) h0mem)

end FieldTrace
