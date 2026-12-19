import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Euclidean velocity Gaussian is a Schwartz function

This module is a reusable, Mathlib-only home for the fact that the complex velocity
Gaussian
`g_τ(v) = ((4πτ)^{-d/2} · exp(-‖v‖²/(4τ)) : ℂ)`
on `EuclideanSpace ℝ (Fin d)` is an element of the Schwartz space
`SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ`.

## Import-cycle constraint (RC-1)

The repository already carries the *real* velocity Gaussian
`velocityHeatKernel τ` in `PDE/HarmonicAnalysis/RegularizedNonlinearFourier.lean`
(P02 Packet C).  That module must eventually **import** this one to consume the
Schwartz packaging, so this module **cannot** reference `velocityHeatKernel` without
creating a cycle.  We therefore state the Gaussian by the **explicit formula**, which
is *definitionally equal* to `fun v => (velocityHeatKernel τ v : ℂ)`.  The
`velocityHeatKernel`-form coercion bridge is a trivial `rfl` and lives downstream, in
`RegularizedNonlinearFourier.lean`, where `velocityHeatKernel` is in scope.

## Milestone status

* `M001` (this file, S1 / `lemma_001`): the module scaffold and `gaussianFun_contDiff`
  (`smooth'`).  The remaining Schwartz `decay'` field is assembled in later milestones
  (`M002`–`M005`).
* `M002` (this file, S2 / `lemma_002`): the single-step Fréchet-derivative recursion
  `hasFDerivAt_gaussian` / `hasFDerivAt_mul_gaussian` that drives the `iteratedFDeriv`
  induction of `M003`, keeping the `exp(-a‖v‖²)` factor.
-/

open scoped ContDiff

namespace GaussianSchwartz

variable {d : ℕ}

/-- The complex velocity Gaussian, explicit-formula form:
`g_τ(v) = ((4πτ)^{-d/2} · exp(-‖v‖²/(4τ)) : ℂ)` on `EuclideanSpace ℝ (Fin d)`.

This is definitionally equal to `fun v => (velocityHeatKernel τ v : ℂ)`; the repository
def is not referenced here to avoid an import cycle (see the module docstring, RC-1). -/
noncomputable def gaussianFun (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * τ)) : ℝ) : ℂ)

/-- **`lemma_001` / `smooth'`** — the complex velocity Gaussian is `C^∞` of every order.

Smoothness holds for all `τ`; the hypothesis `0 < τ` is kept only for interface
uniformity with the `decay'` field and the eventual Schwartz-map definition. -/
theorem gaussianFun_contDiff (τ : ℝ) (hτ : 0 < τ) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) => gaussianFun τ v) := by
  have hsq : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hexp : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-‖v‖ ^ 2 / (4 * τ))) :=
    Real.contDiff_exp.comp (hsq.neg.div_const _)
  have hreal : ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) =>
      (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * τ))) :=
    contDiff_const.mul hexp
  exact Complex.ofRealCLM.contDiff.comp hreal

/-- **`lemma_002` engine** — Fréchet derivative of the *scalar* real Gaussian
`v ↦ exp(-a‖v‖²)` on a real inner-product space, with the Gaussian factor **retained**:
`fderiv = exp(-a‖v‖²) • ((-a) • (2 • innerSL ℝ v))`, i.e. `w ↦ exp(-a‖v‖²) · (-2a)·⟪v, w⟫`.

This is the recursion driver for the `M003` `iteratedFDeriv` induction (per RC-2, no
first-class `Poly` type): differentiating a `Gaussian` reproduces a `Gaussian` times an
`innerSL` factor, so the "polynomial × Gaussian" shape is closed under `fderiv`. -/
theorem hasFDerivAt_gaussian (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) => Real.exp (-a * ‖v‖ ^ 2))
      (Real.exp (-a * ‖v‖ ^ 2) • ((-a) • (2 • innerSL ℝ v))) v := by
  have hsq : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ 2)
      (2 • innerSL ℝ v) v := (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hh : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) => -a * ‖v‖ ^ 2)
      ((-a) • (2 • innerSL ℝ v)) v := hsq.const_mul (-a)
  exact (Real.hasDerivAt_exp (-a * ‖v‖ ^ 2)).comp_hasFDerivAt v hh

/-- **`lemma_002`** — poly × Gaussian `fderiv` closure step.  If a real scalar coefficient
`p` (the "polynomial" factor, left abstract per RC-2 Option (ii)) has Fréchet derivative
`p'` at `v`, then `v ↦ p v · exp(-a‖v‖²)` has Fréchet derivative
`exp(-a‖v‖²) • (p' - (2·a·p v) • innerSL ℝ v)` at `v` — again a coefficient CLM times the
**same** `exp(-a‖v‖²)` factor.  Applied to `w`, this is
`(p' w - 2a·⟪v, w⟫·p v) · exp(-a‖v‖²)`, matching the packet's `lemma_002` recursion. -/
theorem hasFDerivAt_mul_gaussian (a : ℝ)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {p' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hp : HasFDerivAt p p' v) :
    HasFDerivAt (fun v => p v * Real.exp (-a * ‖v‖ ^ 2))
      (Real.exp (-a * ‖v‖ ^ 2) • (p' - (2 * a * p v) • innerSL ℝ v)) v := by
  have hg := hasFDerivAt_gaussian a v
  convert hp.mul hg using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

/-- **`M003.a` — fixed linear derivative coefficient.**  The (constant, `v`-independent)
continuous-linear map through which the scalar-Gaussian Fréchet derivative factors:
`fderiv ℝ (exp(-a‖·‖²)) v = exp(-a‖v‖²) • gaussianDerivCLM a v`.  Because `innerSL ℝ` is
`ℝ`-linear, `gaussianDerivCLM a = (-(2a)) • innerSL ℝ` is a genuine `→L[ℝ]`-valued CLM, so its
own iterated-derivative tower is trivial past order `1` (see
`iteratedFDeriv_gaussianDerivCLM_eq_zero`). -/
noncomputable def gaussianDerivCLM (a : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  (-(2 * a)) • innerSL ℝ

/-- **`M003.a` — apply lemma.**  Evaluating the fixed coefficient at `v` yields the *applied*
`innerSL ℝ v` (a genuine `→L[ℝ]`), scaled by `-(2a)`.  Downstream norm/`ring` reasoning uses this
form so that `ContinuousLinearMap.smul_apply` / `norm_smul` fire on an honest `→L[ℝ]` rather than
on the unapplied `ℝ`-semilinear `innerSL ℝ`. -/
theorem gaussianDerivCLM_apply (a : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (gaussianDerivCLM (d := d) a) v = (-(2 * a)) • (innerSL ℝ v) := rfl

/-- **`M003.a` — fderiv-as-smul bridge.**  The Fréchet derivative of the real scalar Gaussian
`v ↦ exp(-a‖v‖²)` is the same `exp(-a‖v‖²)` factor times the fixed linear coefficient
`gaussianDerivCLM a`.  This is the functional identity the `M003.b` `iteratedFDeriv` induction
rewrites `fderiv ℝ g_a` with before applying `norm_iteratedFDeriv_smul_le`. -/
theorem fderiv_scalarGaussian (a : ℝ) :
    fderiv ℝ (fun v : EuclideanSpace ℝ (Fin d) => Real.exp (-a * ‖v‖ ^ 2))
      = fun v => Real.exp (-a * ‖v‖ ^ 2) • (gaussianDerivCLM a v) := by
  funext v
  rw [(hasFDerivAt_gaussian a v).fderiv]
  congr 1
  rw [gaussianDerivCLM_apply]
  ext w
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- **`M003.a` — linear-tower vanishing.**  Since `gaussianDerivCLM a` is a *linear* map, all of
its iterated Fréchet derivatives of order `≥ 2` vanish. -/
theorem iteratedFDeriv_gaussianDerivCLM_eq_zero (a : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ m (fun w => (gaussianDerivCLM (d := d) a) w) v = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [ContinuousLinearMap.fderiv]
  rw [iteratedFDeriv_const_of_ne (show n ≠ 0 by omega), Function.comp_apply, Pi.zero_apply,
    LinearIsometryEquiv.map_zero]

/-- **`M003.a` — order-0 bound.**  Pointwise operator-norm bound on the linear coefficient:
`‖gaussianDerivCLM a v‖ ≤ 2a‖v‖`. -/
theorem norm_gaussianDerivCLM_apply_le (a : ℝ) (ha : 0 ≤ a)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖(gaussianDerivCLM (d := d) a) v‖ ≤ 2 * a * ‖v‖ := by
  have h : ‖(gaussianDerivCLM (d := d) a) v‖ = 2 * a * ‖v‖ := by
    rw [gaussianDerivCLM_apply, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)]
  exact h.le

/-- **`M003.a` — order-1 bound.**  The first iterated Fréchet derivative of the linear
coefficient is the coefficient itself, with `‖gaussianDerivCLM a‖ ≤ 2a` (reusing the order-0
pointwise bound through `opNorm_le_bound`). -/
theorem norm_iteratedFDeriv_one_gaussianDerivCLM_le (a : ℝ) (ha : 0 ≤ a)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 1 (fun w => (gaussianDerivCLM (d := d) a) w) v‖ ≤ 2 * a := by
  rw [norm_iteratedFDeriv_one]
  simp only [ContinuousLinearMap.fderiv]
  exact (gaussianDerivCLM (d := d) a).opNorm_le_bound
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
    (fun w => norm_gaussianDerivCLM_apply_le a ha w)

/-- A real polynomial with nonnegative coefficients evaluates to a nonnegative number at any
nonnegative point.  Bookkeeping helper for `scalarGaussian_iteratedFDeriv_bound`. -/
private theorem eval_nonneg_of_coeff_nonneg {P : Polynomial ℝ} (hP : ∀ i, 0 ≤ P.coeff i)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (pow_nonneg hx i)

/-- The product of two nonnegative-coefficient real polynomials again has nonnegative
coefficients (each coefficient is a finite sum of products of nonnegative coefficients). -/
private theorem coeff_nonneg_mul {p q : Polynomial ℝ} (hp : ∀ i, 0 ≤ p.coeff i)
    (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) : 0 ≤ (p * q).coeff i := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

/-- **`M003.b` — the induction.**  For the real scalar Gaussian `g_a(v) = exp(-a‖v‖²)`
(`a > 0`) on `EuclideanSpace ℝ (Fin d)`, every iterated Fréchet derivative is dominated by a
*polynomial with nonnegative coefficients* in `‖v‖` times the **same** Gaussian factor
`exp(-a‖v‖²)`; in particular the pointwise Gaussian decay is retained at every order.

Proved by strong induction on the order `n`.  Differentiating once produces the fixed linear
coefficient `gaussianDerivCLM a` (M003.a) via `fderiv_scalarGaussian`, and the
`norm_iteratedFDeriv_smul_le` Leibniz bound keeps only the two orders `n` and `n-1` of `g_a`
because the linear coefficient's own iterated-derivative tower vanishes past order `1`
(`iteratedFDeriv_gaussianDerivCLM_eq_zero`).  The resulting recurrence is
`P_{n+1} = (2a)·X·P_n + (2a·n)·P_{n-1}`, whose nonnegative coefficients follow from `0 < a` and
the induction hypothesis. -/
theorem scalarGaussian_iteratedFDeriv_bound (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ P : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ n (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
          ≤ P.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  rcases n with _ | n
  · -- Base case: order `0`, take `P = 1`.
    refine ⟨1, fun i => ?_, fun v => ?_⟩
    · rw [Polynomial.coeff_one]; split_ifs <;> [exact zero_le_one; exact le_refl 0]
    · rw [norm_iteratedFDeriv_zero]
      show ‖Real.exp (-a * ‖v‖ ^ 2)‖ ≤ (1 : Polynomial ℝ).eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2)
      rw [Polynomial.eval_one, one_mul]
      exact le_of_eq (Real.norm_of_nonneg (Real.exp_nonneg _))
  · -- Successor case: order `n + 1`.
    obtain ⟨Pn, hPn0, hPn⟩ := IH n (Nat.lt_succ_self n)
    obtain ⟨Pm, hPm0, hPm⟩ := IH (n - 1) (by omega)
    have h2a : (0 : ℝ) ≤ 2 * a := by positivity
    have h2an : (0 : ℝ) ≤ 2 * a * (n : ℝ) := by positivity
    have hga : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun v : EuclideanSpace ℝ (Fin d) => Real.exp (-a * ‖v‖ ^ 2)) :=
      (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
    have hL : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin d) => gaussianDerivCLM a w) :=
      (gaussianDerivCLM a).contDiff
    refine ⟨Polynomial.C (2 * a) * Polynomial.X * Pn + Polynomial.C (2 * a * (n : ℝ)) * Pm,
      fun i => ?_, fun v => ?_⟩
    · -- Nonnegative coefficients of the recurrence polynomial.
      rw [Polynomial.coeff_add]
      refine add_nonneg (coeff_nonneg_mul (coeff_nonneg_mul ?_ ?_) hPn0 i)
        (coeff_nonneg_mul ?_ hPm0 i)
      · intro j; rw [Polynomial.coeff_C]; split_ifs <;> [exact h2a; exact le_refl 0]
      · intro j; rw [Polynomial.coeff_X]; split_ifs <;> [exact zero_le_one; exact le_refl 0]
      · intro j; rw [Polynomial.coeff_C]; split_ifs <;> [exact h2an; exact le_refl 0]
    · -- The eval inequality.
      rw [← norm_iteratedFDeriv_fderiv, fderiv_scalarGaussian]
      refine le_trans (norm_iteratedFDeriv_smul_le hga hL v le_top) ?_
      have hPeval : (Polynomial.C (2 * a) * Polynomial.X * Pn
            + Polynomial.C (2 * a * (n : ℝ)) * Pm).eval ‖v‖
          = 2 * a * ‖v‖ * Pn.eval ‖v‖ + 2 * a * (n : ℝ) * Pm.eval ‖v‖ := by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      -- Lower part of the Leibniz sum: only the `i = n - 1` term survives.
      have hlow : (∑ i ∈ Finset.range n,
            (↑(n.choose i) : ℝ)
              * ‖iteratedFDeriv ℝ i (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
              * ‖iteratedFDeriv ℝ (n - i) (fun w => gaussianDerivCLM a w) v‖)
          ≤ 2 * a * (n : ℝ) * Pm.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) := by
        rcases n with _ | k
        · simp
        · rw [Finset.sum_range_succ]
          have hz : (∑ i ∈ Finset.range k,
              (↑((k + 1).choose i) : ℝ)
                * ‖iteratedFDeriv ℝ i (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
                * ‖iteratedFDeriv ℝ (k + 1 - i) (fun w => gaussianDerivCLM a w) v‖) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [iteratedFDeriv_gaussianDerivCLM_eq_zero a (by omega : 2 ≤ k + 1 - i) v,
              norm_zero, mul_zero]
          rw [hz, zero_add, Nat.choose_succ_self_right]
          have hsub : k + 1 - k = 1 := by omega
          rw [hsub]
          have hb : (0 : ℝ) ≤ Pm.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) :=
            mul_nonneg (eval_nonneg_of_coeff_nonneg hPm0 (norm_nonneg v)) (Real.exp_pos _).le
          have h1 : ‖iteratedFDeriv ℝ k (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
              ≤ Pm.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) := hPm v
          have h2 : ‖iteratedFDeriv ℝ 1
              (fun w : EuclideanSpace ℝ (Fin d) => gaussianDerivCLM a w) v‖ ≤ 2 * a :=
            norm_iteratedFDeriv_one_gaussianDerivCLM_le a ha.le v
          calc (↑(k + 1) : ℝ)
                * ‖iteratedFDeriv ℝ k (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
                * ‖iteratedFDeriv ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) => gaussianDerivCLM a w) v‖
              ≤ (↑(k + 1) : ℝ) * (Pm.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2)) * (2 * a) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
                  (mul_nonneg (by positivity) hb)
            _ = 2 * a * (↑(k + 1) : ℝ) * Pm.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) := by ring
      -- Top term of the Leibniz sum (`i = n`).
      have hhigh : (↑(n.choose n) : ℝ)
            * ‖iteratedFDeriv ℝ n (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
            * ‖iteratedFDeriv ℝ (n - n) (fun w => gaussianDerivCLM a w) v‖
          ≤ 2 * a * ‖v‖ * Pn.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) := by
        rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, norm_iteratedFDeriv_zero]
        have hb : (0 : ℝ) ≤ Pn.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) :=
          mul_nonneg (eval_nonneg_of_coeff_nonneg hPn0 (norm_nonneg v)) (Real.exp_pos _).le
        have h2 : ‖(fun w : EuclideanSpace ℝ (Fin d) => gaussianDerivCLM a w) v‖ ≤ 2 * a * ‖v‖ := by
          simpa using norm_gaussianDerivCLM_apply_le a ha.le v
        calc ‖iteratedFDeriv ℝ n (fun v => Real.exp (-a * ‖v‖ ^ 2)) v‖
              * ‖(fun w : EuclideanSpace ℝ (Fin d) => gaussianDerivCLM a w) v‖
            ≤ (Pn.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2)) * (2 * a * ‖v‖) :=
              mul_le_mul (hPn v) h2 (norm_nonneg _) hb
          _ = 2 * a * ‖v‖ * Pn.eval ‖v‖ * Real.exp (-a * ‖v‖ ^ 2) := by ring
      rw [Finset.sum_range_succ]
      exact le_trans (add_le_add hlow hhigh) (le_of_eq (by rw [hPeval]; ring))

/-- **`lemma_003`** — the complex velocity Gaussian `gaussianFun τ` (`τ > 0`) has, at every
order `n`, its iterated Fréchet derivative dominated by a *nonnegative-coefficient* polynomial
in `‖v‖` times the real Gaussian factor `exp(-(1/(4τ))‖v‖²)`.

This is the `M003` deliverable.  It lifts the real scalar bound
`scalarGaussian_iteratedFDeriv_bound` (`M003.b`, applied with `a := 1/(4τ)`) through the constant
prefactor `c := (4πτ)^{-d/2}` and the `ℝ → ℂ` coercion `Complex.ofRealCLM`.  Because
`Complex.ofRealCLM` is a linear isometry (operator norm `1`), the coercion does not enlarge the
bound; the constant `c > 0` is folded into the majorant as `Polynomial.C c * P`, whose
coefficients stay nonnegative.  This is the exact surface the Schwartz `decay'` assembly (`M005`)
consumes together with the `‖v‖^k · exp` sup bound (`M004`). -/
theorem gaussianFun_iteratedFDeriv_bound (τ : ℝ) (hτ : 0 < τ) (n : ℕ) :
    ∃ P : Polynomial ℝ, (∀ i, 0 ≤ P.coeff i) ∧
      ∀ v : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ n (fun v => gaussianFun τ v) v‖
          ≤ P.eval ‖v‖ * Real.exp (-(1 / (4 * τ)) * ‖v‖ ^ 2) := by
  have ha : (0 : ℝ) < 1 / (4 * τ) := div_pos one_pos (by linarith)
  have hbase : (0 : ℝ) < 4 * Real.pi * τ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hτ
  have hc : (0 : ℝ) < (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hbase _
  obtain ⟨P, hP0, hP⟩ := scalarGaussian_iteratedFDeriv_bound (d := d) (1 / (4 * τ)) ha n
  -- `gaussianFun τ = ofRealCLM ∘ (c • exp(-(1/(4τ))‖·‖²))`, normalizing the exponent first.
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) => gaussianFun τ v)
      = Complex.ofRealCLM ∘
          fun v => (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) • Real.exp (-(1 / (4 * τ)) * ‖v‖ ^ 2) := by
    funext v
    simp only [gaussianFun, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [show -‖v‖ ^ 2 / (4 * τ) = -(1 / (4 * τ)) * ‖v‖ ^ 2 from by ring]
  -- Smoothness of the real inner factors.
  have hgexp : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) => Real.exp (-(1 / (4 * τ)) * ‖v‖ ^ 2)) :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  have hga : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) =>
        (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) • Real.exp (-(1 / (4 * τ)) * ‖v‖ ^ 2)) :=
    hgexp.const_smul _
  refine ⟨Polynomial.C ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2)) * P, fun i => ?_, fun v => ?_⟩
  · -- Nonnegative coefficients: `c ≥ 0` times the M003.b coefficients.
    rw [Polynomial.coeff_C_mul]
    exact mul_nonneg hc.le (hP0 i)
  · -- The eval inequality: push the coercion and the constant smul through the norm.
    rw [hfun, Complex.ofRealCLM.iteratedFDeriv_comp_left hga.contDiffAt le_top]
    refine le_trans (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _) ?_
    rw [Complex.ofRealCLM_norm, one_mul,
      iteratedFDeriv_const_smul_apply' (hgexp.of_le le_top).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_pos hc, Polynomial.eval_mul, Polynomial.eval_C]
    refine le_trans (mul_le_mul_of_nonneg_left (hP v) hc.le) (le_of_eq ?_)
    ring

open Filter Topology in
/-- **`lemma_004` (S4) — "`exp` beats polynomials".**  For `a > 0`, any exponent `k : ℕ`, and any
real polynomial `P` with nonnegative coefficients, the map `r ↦ r^k · P(r) · exp(-a r²)` has a
finite uniform upper bound over `r ≥ 0`.

This is the crude sup constant (Q-LA4): no sharp `C(k,n)` and no uniformity in `k, n`.  The map is
continuous on `[0,∞)` and tends to `0` at `+∞` (standard exponential decay), hence is bounded above.
The decay is obtained by squeezing against `exp(1/(4a)) · (Q(r)/exp r)` — where `Q = X^k · P` — using
the pointwise Gaussian/linear comparison `exp(-a r²) ≤ exp(1/(4a)) · exp(-r)` (equivalent to
`(1 - 2a r)² ≥ 0`) together with `Polynomial.tendsto_div_exp_atTop`; the bulk `[0, R]` is handled by
compactness of the closed interval.

This is the sup half of the Schwartz `decay'` assembly (`M005`): composed with the `M003`
`iteratedFDeriv` bound `‖iteratedFDeriv ℝ n (gaussianFun τ) v‖ ≤ P.eval ‖v‖ · exp(-(1/(4τ))‖v‖²)`
at `r = ‖v‖` and `a = 1/(4τ)`, it yields the required constant `C` with
`‖v‖^k · ‖iteratedFDeriv ℝ n (gaussianFun τ) v‖ ≤ C`. -/
theorem exists_pow_mul_poly_mul_gaussian_bound (a : ℝ) (ha : 0 < a) (k : ℕ)
    (P : Polynomial ℝ) (hP : ∀ i, 0 ≤ P.coeff i) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ k * P.eval r * Real.exp (-a * r ^ 2) ≤ C := by
  classical
  -- The combined polynomial `Q = X^k · P`; on `r ≥ 0` it is nonnegative (nonneg coeffs).
  set Q : Polynomial ℝ := Polynomial.X ^ k * P with hQdef
  have hQeval : ∀ r : ℝ, Q.eval r = r ^ k * P.eval r := by
    intro r; rw [hQdef]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hQnonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ Q.eval r := by
    intro r hr
    rw [hQeval]
    refine mul_nonneg (pow_nonneg hr k) ?_
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (pow_nonneg hr i)
  set f : ℝ → ℝ := fun r => r ^ k * P.eval r * Real.exp (-a * r ^ 2) with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  -- `f → 0` at `+∞`, by squeezing against `exp(1/(4a)) · (Q(r)/exp r)`.
  have htend : Tendsto f atTop (𝓝 0) := by
    have hQdiv : Tendsto (fun r : ℝ => Q.eval r / Real.exp r) atTop (𝓝 0) :=
      Q.tendsto_div_exp_atTop
    have hup : Tendsto (fun r : ℝ => Real.exp (1 / (4 * a)) * (Q.eval r / Real.exp r))
        atTop (𝓝 0) := by
      simpa using hQdiv.const_mul (Real.exp (1 / (4 * a)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [hf]
      have h0 : 0 ≤ r ^ k * P.eval r := by rw [← hQeval]; exact hQnonneg r hr
      exact mul_nonneg h0 (Real.exp_nonneg _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [hf]
      have h4a : (0 : ℝ) < 4 * a := by linarith
      have hexp : Real.exp (-a * r ^ 2) ≤ Real.exp (1 / (4 * a)) * Real.exp (-r) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have key : r - a * r ^ 2 ≤ 1 / (4 * a) := by
          rw [le_div_iff₀ h4a]; nlinarith [sq_nonneg (1 - 2 * a * r)]
        linarith
      calc r ^ k * P.eval r * Real.exp (-a * r ^ 2)
          = Q.eval r * Real.exp (-a * r ^ 2) := by rw [hQeval]
        _ ≤ Q.eval r * (Real.exp (1 / (4 * a)) * Real.exp (-r)) :=
              mul_le_mul_of_nonneg_left hexp (hQnonneg r hr)
        _ = Real.exp (1 / (4 * a)) * (Q.eval r / Real.exp r) := by
              rw [Real.exp_neg, div_eq_mul_inv]; ring
  -- Tail: eventually `f r ≤ 1`.  Bulk `[0, R]`: continuous image of a compact interval.
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htend.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).bddAbove_image hcont.continuousOn
  refine ⟨max M 1, fun r hr => ?_⟩
  by_cases hrR : R ≤ r
  · exact le_trans (hR r hrR) (le_max_right _ _)
  · exact le_trans (hM ⟨r, ⟨hr, le_of_lt (not_le.mp hrR)⟩, rfl⟩) (le_max_left _ _)

/-- **`lemma_005` / R1 — the sole packet deliverable.**  The complex velocity Gaussian
`gaussianFun τ` (`τ > 0`) assembled as an element of the Schwartz space
`SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ`.

The `smooth'` field is `gaussianFun_contDiff` (`M001`).  The `decay'` field packages, for each
`(k, n)`, the `M003` iterated-derivative bound
`‖iteratedFDeriv ℝ n (gaussianFun τ) v‖ ≤ P.eval ‖v‖ · exp(-(1/(4τ))‖v‖²)` against the `M004`
uniform-sup constant for `r ↦ r^k · P(r) · exp(-a r²)` (at `a = 1/(4τ)`, `r = ‖v‖`).

Import-cycle note (RC-1): the coercion is exposed by the **explicit formula** in
`velocityGaussianSchwartz_apply`, not by `velocityHeatKernel`.  The `velocityHeatKernel`-form
bridge is a trivial `rfl` and lands downstream in `RegularizedNonlinearFourier.lean`. -/
noncomputable def velocityGaussianSchwartz (τ : ℝ) (hτ : 0 < τ) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ where
  toFun v := gaussianFun τ v
  smooth' := gaussianFun_contDiff τ hτ
  decay' k n := by
    obtain ⟨P, hP0, hP⟩ := gaussianFun_iteratedFDeriv_bound (d := d) τ hτ n
    obtain ⟨C, hC⟩ := exists_pow_mul_poly_mul_gaussian_bound (1 / (4 * τ))
      (div_pos one_pos (by linarith)) k P hP0
    refine ⟨C, fun v => ?_⟩
    calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (fun v => gaussianFun τ v) v‖
        ≤ ‖v‖ ^ k * (P.eval ‖v‖ * Real.exp (-(1 / (4 * τ)) * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hP v) (pow_nonneg (norm_nonneg v) k)
      _ = ‖v‖ ^ k * P.eval ‖v‖ * Real.exp (-(1 / (4 * τ)) * ‖v‖ ^ 2) := by ring
      _ ≤ C := hC ‖v‖ (norm_nonneg v)

/-- **`lemma_005` coercion (`@[simp]`).**  The Schwartz map `velocityGaussianSchwartz τ hτ`
evaluates to the explicit-formula complex Gaussian.  This is definitional (`rfl`); the
`velocityHeatKernel`-form restatement is deferred downstream (RC-1). -/
@[simp] theorem velocityGaussianSchwartz_apply (τ : ℝ) (hτ : 0 < τ)
    (v : EuclideanSpace ℝ (Fin d)) :
    velocityGaussianSchwartz τ hτ v =
      (((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * τ)) : ℝ) : ℂ) := rfl

end GaussianSchwartz
