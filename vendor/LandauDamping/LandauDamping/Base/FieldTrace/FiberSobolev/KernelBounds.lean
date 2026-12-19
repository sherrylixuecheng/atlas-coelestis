import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.GaussianKernelBounds

/-!
# Global bounds on the Gaussian kernel's derivatives -- P00A `M008.d`, chunk A (`P1`)

The hypothesis the convolution-smoothness argument runs on: **every iterated Frechet derivative
of the kernel `theta-hat_eps` is globally sup-bounded** (`kernelBounded_thetaepsFourierC`).

`KernelBounded` is the reusable predicate -- `C^infinity` plus a global bound at every order --
and it is what replaces compact support. `theta-hat_eps` has no compact support, so the standard
"differentiate under the integral with a compactly supported kernel" route is unavailable; a
uniform bound at each order is exactly the substitute that makes the dominated-convergence
argument of chunk B go through, with dominator `M * ||S||`.

## How the bound is assembled

Three steps, each cheap on its own:

1. **1-D.** Every derivative of the per-coordinate factor is `(polynomial) * Gaussian`
   (`iterate_deriv_constGauss`, from `M008.b`), which is *continuous and vanishes at both
   infinities*, hence globally bounded. `exists_sup_of_tendsto_zero_cocompact` is the general
   form of that step and is the only genuinely topological lemma here.
2. **One coordinate, `d` dimensions.** Transport the 1-D bound through the coordinate projection
   with `ContinuousLinearMap.iteratedFDeriv_comp_right`. **The projection has operator norm
   `<= 1` for the sup norm of `X N`**, so the transport costs nothing -- `norm_le_pi_norm` is
   what makes that true, and it is the second place in Phase 4 where `X N` carrying the *sup*
   norm rather than the Euclidean one is a positive.
3. **The product.** `norm_iteratedFDeriv_prod_le` -- the Leibniz estimate -- turns the `d`
   per-coordinate bounds into one bound for the product, with a combinatorial constant summed
   over `Finset.sym` (the multiset of derivative orders assigned to the factors).

The constant is explicit but never read: only its existence matters, which is why `KernelBounded`
quantifies it away.

## Why the kernel is the pulled-back `thetaepsFourierX`

Same reason as `GaussianKernelBounds`: the bound is assembled from the coordinate product, which
needs the literal `Pi` structure of `X N`. See that module's docstring for the full statement of
the decision, and `SymbolBound`'s for the correction it replaced.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2171-2333 (milestone
`M008.d`, chunk A) at TestProject tag `phase4-reference` (`d806e17`). Verbatim except that the
kernel is `thetaepsFourierX`.
-/

open MeasureTheory
open Geometry
open Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace FieldTrace

noncomputable section

/-- A continuous map `ℝ → F` that vanishes at infinity (cocompact filter) is globally bounded. -/
private lemma exists_sup_of_tendsto_zero_cocompact {F : Type*} [NormedAddCommGroup F]
    {g : ℝ → F} (hcont : Continuous g) (htend : Tendsto g (cocompact ℝ) (𝓝 0)) :
    ∃ M : ℝ, ∀ t : ℝ, ‖g t‖ ≤ M := by
  have hev : ∀ᶠ t in cocompact ℝ, ‖g t‖ < 1 := by
    have hb : ∀ᶠ y in 𝓝 (0 : F), ‖y‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : F) one_pos] with y hy
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact htend.eventually hb
  obtain ⟨K, hKcomp, hKsub⟩ := mem_cocompact.mp hev
  obtain ⟨C, hC⟩ := hKcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  by_cases ht : t ∈ K
  · exact le_trans (hC t ht) (le_max_left _ _)
  · exact le_trans (le_of_lt (hKsub ht)) (le_max_right _ _)

/-- `x ↦ -(1/2) x` tends to `-∞`. -/
private lemma tendsto_neg_half_atBot : Tendsto (fun x : ℝ => -(1 / 2) * x) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => (1 / 2) * x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have h2 : Tendsto (fun x : ℝ => -((1 / 2) * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h1
  exact h2.congr (fun x => by ring)

/-- The monomial-times-Gaussian `t ↦ tⁱ e^{-b t²}` tends to `0` at `+∞`. -/
private lemma tendsto_pow_mul_gaussian_atTop {b : ℝ} (hb : 0 < b) (i : ℕ) :
    Tendsto (fun t : ℝ => t ^ i * Real.exp (-b * t ^ 2)) atTop (𝓝 0) := by
  have hlit := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (i : ℝ)
  have hv : Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_half_atBot
  have h0 : Tendsto (fun x : ℝ => x ^ (i : ℝ) * Real.exp (-b * x ^ 2)) atTop (𝓝 0) :=
    hlit.tendsto_zero_of_tendsto hv
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_natCast]

/-- `t ↦ |t|ⁱ e^{-b t²}` is globally bounded for `b > 0`.

**Not `private`**, unlike its two neighbours: P08's `lem:P08-sigma-deriv` needs exactly this
scalar fact (at `b = 1/2`) to bound `|H_β(y)|·e^{-|y|²/2}`, and the P08 blueprint's reuse table
listed it as available. It was `private` until then, which would have forced a duplicate. -/
lemma exists_sup_abs_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (i : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, |t| ^ i * Real.exp (-b * t ^ 2) ≤ M := by
  set g : ℝ → ℝ := fun t => |t| ^ i * Real.exp (-b * t ^ 2) with hg
  have hcont : Continuous g := by
    refine (continuous_abs.pow i).mul ?_
    exact Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)))
  have heven : ∀ t : ℝ, g (-t) = g t := by
    intro t; simp only [hg, abs_neg, neg_sq]
  have htop : Tendsto g atTop (𝓝 0) := by
    refine (tendsto_pow_mul_gaussian_atTop hb i).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change t ^ i * Real.exp (-b * t ^ 2) = |t| ^ i * Real.exp (-b * t ^ 2)
    rw [abs_of_nonneg ht]
  have hbot : Tendsto g atBot (𝓝 0) := by
    have : Tendsto (fun t => g (-t)) atBot (𝓝 0) :=
      htop.comp tendsto_neg_atBot_atTop
    exact this.congr (fun t => heven t)
  have htend : Tendsto g (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨hbot, htop⟩
  obtain ⟨M, hM⟩ := exists_sup_of_tendsto_zero_cocompact hcont htend
  refine ⟨M, fun t => ?_⟩
  have := hM t
  rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this

/-- Every iterated 1-D derivative of the per-coordinate Gaussian factor is globally bounded. -/
private lemma exists_sup_iterate_deriv_thetaGaussFactor {ε : ℝ} (hε : 0 < ε) (c : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, ‖deriv^[c] (thetaGaussFactor ε) t‖ ≤ M := by
  obtain ⟨p, hp⟩ := iterate_deriv_constGauss (↑(thetaGaussCoord ε)) (thetaGaussRate ε) c
  have hpf : deriv^[c] (thetaGaussFactor ε)
      = fun t : ℝ => Polynomial.eval (↑t : ℂ) p * (Real.exp (-(thetaGaussRate ε) * t ^ 2) : ℂ) :=
    hp
  -- per-monomial Gaussian bounds
  have hrate : 0 < thetaGaussRate ε := thetaGaussRate_pos hε
  choose Mi hMi using fun i => exists_sup_abs_pow_mul_gaussian hrate i
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * Mi i, fun t => ?_⟩
  rw [hpf]
  have hnorm : ‖Polynomial.eval (↑t : ℂ) p * (Real.exp (-(thetaGaussRate ε) * t ^ 2) : ℂ)‖
      = ‖Polynomial.eval (↑t : ℂ) p‖ * Real.exp (-(thetaGaussRate ε) * t ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  rw [hnorm]
  have hpoly : ‖Polynomial.eval (↑t : ℂ) p‖
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * |t| ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc ‖Polynomial.eval (↑t : ℂ) p‖ * Real.exp (-(thetaGaussRate ε) * t ^ 2)
      ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * |t| ^ i)
          * Real.exp (-(thetaGaussRate ε) * t ^ 2) := by
        exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = ∑ i ∈ Finset.range (p.natDegree + 1),
          ‖p.coeff i‖ * (|t| ^ i * Real.exp (-(thetaGaussRate ε) * t ^ 2)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ * Mi i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact mul_le_mul_of_nonneg_left (hMi i t) (norm_nonneg _)

/-- **Kernel-boundedness predicate.**  `H : X N → G` is `C^∞` with every iterated Fréchet
derivative globally sup-bounded.  This is the reusable hypothesis for the non-compact-support
convolution-smoothness lemma. -/
structure KernelBounded {N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : X N → G) : Prop where
  contDiff : ContDiff ℝ ∞ H
  bdd : ∀ m : ℕ, ∃ M : ℝ, ∀ x : X N, ‖iteratedFDeriv ℝ m H x‖ ≤ M

/-- Each iterated Fréchet derivative of a single-coordinate Gaussian factor `η ↦ ϑ(η_j)` is
globally bounded (the `1-D` derivative bound transported through the coordinate projection). -/
private lemma exists_sup_iteratedFDeriv_coordGauss {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (j : Fin N) (c : ℕ) :
    ∃ M : ℝ, ∀ x : X N, ‖iteratedFDeriv ℝ c (fun η : X N => thetaGaussFactor ε (η j)) x‖ ≤ M := by
  obtain ⟨M0, hM0⟩ := exists_sup_iterate_deriv_thetaGaussFactor hε c
  refine ⟨M0, fun x => ?_⟩
  have hfun : (fun η : X N => thetaGaussFactor ε (η j))
      = (thetaGaussFactor ε) ∘ (ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) := by
    funext η; rfl
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right
        (ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) contDiff_thetaGaussFactor x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgnorm : ‖iteratedFDeriv ℝ c (thetaGaussFactor ε)
        ((ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) x)‖ ≤ M0 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
    exact hM0 _
  have hprojle : ‖(ContinuousLinearMap.proj j : X N →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
    rw [one_mul]; exact norm_le_pi_norm x j
  calc ‖iteratedFDeriv ℝ c (thetaGaussFactor ε) ((ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) x)‖
        * ∏ _i : Fin c, ‖(ContinuousLinearMap.proj j : X N →L[ℝ] ℝ)‖
      = ‖iteratedFDeriv ℝ c (thetaGaussFactor ε) ((ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) x)‖
          * ‖(ContinuousLinearMap.proj j : X N →L[ℝ] ℝ)‖ ^ c := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ‖iteratedFDeriv ℝ c (thetaGaussFactor ε)
            ((ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) x)‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact pow_le_one₀ (norm_nonneg _) hprojle
    _ = ‖iteratedFDeriv ℝ c (thetaGaussFactor ε)
            ((ContinuousLinearMap.proj j : X N →L[ℝ] ℝ) x)‖ := mul_one _
    _ ≤ M0 := hgnorm

/-- **P1.**  The `ℂ`-lift of the multivariate Gaussian kernel `ϑ̂_ε` is `KernelBounded`: `C^∞`
(M008.b) with every iterated Fréchet derivative globally bounded (assembled from the per-coordinate
`1-D` bounds via the coordinate-product Leibniz estimate). -/
theorem kernelBounded_thetaepsFourierC {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    KernelBounded (fun η : X N => (thetaepsFourierX ε η : ℂ)) := by
  refine ⟨contDiff_thetaepsFourierC, fun m => ?_⟩
  have hKprod : (fun η : X N => (thetaepsFourierX ε η : ℂ))
      = fun η : X N => ∏ j ∈ Finset.univ, thetaGaussFactor ε (η j) := by
    rw [key_eq]; rfl
  choose Mcj hMcj using fun (j : Fin N) (c : ℕ) => exists_sup_iteratedFDeriv_coordGauss hε j c
  refine ⟨∑ p ∈ (Finset.univ : Finset (Fin N)).sym m,
      ((p : Multiset (Fin N)).countPerms : ℝ)
        * ∏ j ∈ Finset.univ, Mcj j ((p : Multiset (Fin N)).count j), fun x => ?_⟩
  rw [hKprod]
  refine (norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (A' := ℂ)
      (f := fun (j : Fin N) (η : X N) => thetaGaussFactor ε (η j)) (u := Finset.univ)
      (fun j _ => contDiff_thetaGaussFactor.comp
        (ContinuousLinearMap.proj j : X N →L[ℝ] ℝ).contDiff) (mod_cast le_top)).trans ?_
  refine Finset.sum_le_sum (fun p _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine Finset.prod_le_prod₀
    (fun j _ => norm_nonneg (iteratedFDeriv ℝ ((p : Multiset (Fin N)).count j)
        (fun η : X N => thetaGaussFactor ε (η j)) x))
    (fun j _ => hMcj j ((p : Multiset (Fin N)).count j) x)


end

end FieldTrace
