/-
# `lem:P11-majorant`'s pointwise chain, Step 2 and the time dichotomy (P11 item 22)

`lem:P11-majorant` proves its bound by four steps. This file carries **Step 2**, the weight move that
transports the streaming symbol off the kinetic line and onto the integration variable, and the
**time-branch dichotomy** that Step 4's case analysis runs on.

Step 2 is `eq:P11-majorant`'s only use of item 1 (the Gevrey weight's subadditivity), at the split
`X = (k, ξ)`, `Y = (0, w)` with `ξ + w = kt`; the point of the split is that the `Y` leg's bracket is
`⟨0,w⟩ = ⟨w⟩`, a *pure velocity* bracket, which is what makes the heat kernel absorb it later.

The two time branches `I'` and `II'` of `lem:P11-time-schur-kernels` are recorded here as an
exhaustive dichotomy on `0 ≤ τ ≤ t`, separately from any estimate. That separation is deliberate: the
branch conditions are `(t ≤ 2τ ∨ t ≤ 2)` against `(2τ < t ∧ 2 < t)`, and whether those two are
genuinely exhaustive on `0 ≤ τ ≤ t` is a discrete fact independent of the analysis — exactly the kind
of step where a case-analysis slip would hide inside a long estimate.

**Scope.** Steps 1, 3 and 4 of `lem:P11-majorant`, and the headline itself, are **not** in this file;
see `MATH-P11-slice2` in the deferral register.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Easy
import LandauDamping.Base.GevreySymbol.Split

open MeasureTheory
open CylinderFourier
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Step 2 — the weight move -/

/-- **Step 2 of `lem:P11-majorant`.** For every velocity frequency `w`,

`𝒜(t; k, kt) ≤ 2^{σ/2} · 𝒜(t; k, kt − w) · e^{λ̄⟨w⟩^s} · ⟨w⟩^σ`.

Item 1 (`symbolA_add_le`) at the split `X = (k, kt − w)`, `Y = (0, w)`, whose sum is `(k, kt)`
identically; then `⟨0,w⟩ = ⟨w⟩` (`mixedBracket_zero_left`) recognises the `Y` leg as a pure velocity
bracket, and `λ(t) ≤ λ(0) = λ̄` (`lam_le_lam_zero`) freezes the exponential's radius so that the
constant does not depend on `t`.

Regime: `t ≥ 0`, every mode `k` (including `k = 0`) and every `w`. The time hypothesis was absent
until P09 Slice B (`DEC-10`) replaced `lam` by the derivative-first radius, which is decreasing on
all of `ℝ`: `λ(t) ≤ λ(0)` is now `lam_le_lam_zero`'s gated form. -/
theorem streamSymbolA_le_weight_move (P : LDParameters d) (t : ℝ) (ht : 0 ≤ t)
    (k : LatticeVec d) (w : EuclideanSpace ℝ (Fin d)) :
    streamSymbolA P t k
      ≤ 2 ^ (P.sigma / 2) * symbolA P t k (t • latticeToEuclidean k - w)
          * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma := by
  have hsplit := symbolA_add_le P t k 0 (t • latticeToEuclidean k - w) w
  rw [add_zero, sub_add_cancel, mixedBracket_zero_left] at hsplit
  rw [streamSymbolA]
  refine le_trans hsplit ?_
  have hjbr : (0 : ℝ) ≤ jbr w ^ P.s := Real.rpow_nonneg (jbr_pos w).le _
  have hexp : Real.exp (lam P t * jbr w ^ P.s) ≤ Real.exp (lam P 0 * jbr w ^ P.s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (lam_le_lam_zero P ht) hjbr)
  have hA0 : (0 : ℝ) ≤ 2 ^ (P.sigma / 2) * symbolA P t k (t • latticeToEuclidean k - w) := by
    have h1 : (0 : ℝ) < 2 ^ (P.sigma / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < symbolA P t k (t • latticeToEuclidean k - w) := symbolA_pos P t k _
    positivity
  have hjbrsig : (0 : ℝ) ≤ jbr w ^ P.sigma := Real.rpow_nonneg (jbr_pos w).le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hA0) hjbrsig

/-! ## The two time branches of `lem:P11-time-schur-kernels` -/

/-- **The branch conditions of `N₁` and `N₂` are exhaustive on `0 ≤ τ ≤ t`.**

`I' = (t ≤ 2τ ∨ t ≤ 2)` and `II' = (2τ < t ∧ 2 < t)`. Given `0 ≤ τ ≤ t`, if `t ≤ 2τ` the first
holds; otherwise `2τ < t`, and then either `t ≤ 2` (first again) or `2 < t` (second). Stated as the
literal `if`-conditions of `timeKernel1` and `timeKernel2` so that Step 4's case split can `rcases`
it directly and cannot accidentally omit a case.

Note the branches are exhaustive but **not** disjoint at `t = 2τ ≤ 2`; nothing downstream needs
disjointness, because `muw` adds the two kernels rather than selecting one. -/
theorem time_branch_dichotomy {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t) :
    (0 ≤ tau ∧ tau ≤ t ∧ (t ≤ 2 * tau ∨ t ≤ 2)) ∨ (0 ≤ tau ∧ 2 * tau < t ∧ 2 < t) := by
  rcases le_or_gt t (2 * tau) with h | h
  · exact Or.inl ⟨h0, hle, Or.inl h⟩
  · rcases le_or_gt t 2 with h2 | h2
    · exact Or.inl ⟨h0, hle, Or.inr h2⟩
    · exact Or.inr ⟨h0, h, h2⟩

/-- `μ_w ≥ 0`, from the nonnegativity of both kernels. Needed wherever `eq:P11-mu` is multiplied
against an `ℝ≥0∞` quantity, i.e. everywhere in `lem:P11-majorant`'s right-hand side. -/
theorem muw_nonneg (P : LDParameters d) (has : P.a < P.s) (w : EuclideanSpace ℝ (Fin d))
    (t tau : ℝ) : 0 ≤ muw P w t tau := by
  rw [muw]
  have h1 : (0 : ℝ) ≤ timeKernel1 P t tau := timeKernel1_nonneg P t tau
  have h2 : (0 : ℝ) ≤ timeKernel2 P w t tau := timeKernel2_nonneg P has w t tau
  have h3 : (0 : ℝ) < jbr tau ^ (nuP P) := Real.rpow_pos_of_pos (jbr_pos tau) _
  positivity

/-! ## Step 4 — the two time branches, as one bound on `⟨t⟩^b·e^{−θ_sΔ}` -/

/-- **Step 4 of `lem:P11-majorant`.** The retained Gevrey gain, paid for in `μ_w`:

`⟨t⟩^b · e^{−θ_s(λ(τ)−λ(t))⟨k, kt−w⟩^s} ≤ μ_w(t,τ) · ⟨τ⟩^b`,   `0 ≤ τ ≤ t`.

The two branches of `time_branch_dichotomy` are paid for differently, and this is the only place both
kernels are used. On `I'` the exponential is `≤ 1` — the gap `λ(τ)−λ(t)` is nonnegative because `λ` is
antitone on `[0,∞)`, so the exponent is `≤ 0` — and `⟨t⟩ ≤ √5⟨τ⟩`, which is `N₁`'s `5^{b/2}`. On `II'`
the exponential is spent through item 18 (`jbr_rpow_mul_exp_gap_le`), giving `N₂`'s
`C_gap⟨w⟩^{sα}⟨t⟩^{−2}`, and there `⟨τ⟩^b ≥ 1` absorbs the leftover.

`μ_w`'s `⟨τ⟩^{ν}` cancels the `⟨τ⟩^{−ν}` carried by **both** kernels, which is the whole purpose of
that factor in `eq:P11-mu`: it hands the `⟨τ⟩^{−ν}` to the `ℓ`-sum instead. -/
theorem jbr_rpow_mul_exp_gap_le_muw (P : LDParameters d) (has : P.a < P.s) {t tau : ℝ}
    (h0 : 0 ≤ tau) (hle : tau ≤ t) {k : LatticeVec d} (hk : k ≠ 0)
    (w : EuclideanSpace ℝ (Fin d)) :
    jbr t ^ P.b
        * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
            * mixedBracket k (t • latticeToEuclidean k - w) ^ P.s))
      ≤ muw P w t tau * jbr tau ^ P.b := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have ht0 : (0 : ℝ) ≤ t := le_trans h0 hle
  have hjt : (0 : ℝ) < jbr t := jbr_pos t
  have hjtau : (0 : ℝ) < jbr tau := jbr_pos tau
  have hjtb : (0 : ℝ) < jbr t ^ P.b := Real.rpow_pos_of_pos hjt _
  have hjtaub : (0 : ℝ) < jbr tau ^ P.b := Real.rpow_pos_of_pos hjtau _
  have hnucancel : jbr tau ^ (nuP P) * jbr tau ^ (-(nuP P)) = 1 := by
    rw [← Real.rpow_add hjtau]
    norm_num
  have hnu0 : (0 : ℝ) < jbr tau ^ (nuP P) := Real.rpow_pos_of_pos hjtau _
  rcases time_branch_dichotomy h0 hle with hI | hII
  · have hgap : lam P t ≤ lam P tau :=
      antitoneOn_lam P (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr ht0) hle
    have hE1 : Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
        * mixedBracket k (t • latticeToEuclidean k - w) ^ P.s)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (-P.s) := Real.rpow_pos_of_pos (by norm_num) _
      have hbr : (0 : ℝ) < mixedBracket k (t • latticeToEuclidean k - w) ^ P.s :=
        Real.rpow_pos_of_pos (mixedBracket_pos _ _) _
      have hsub : (0 : ℝ) ≤ lam P tau - lam P t := by linarith
      have hprod : (0 : ℝ) ≤ (3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
          * mixedBracket k (t • latticeToEuclidean k - w) ^ P.s := by positivity
      linarith
    have hsq : jbr t ^ 2 ≤ (Real.sqrt 5 * jbr tau) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), jbr_real, jbr_real,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      rcases hI.2.2 with h | h
      · nlinarith [h0, h]
      · nlinarith [h, ht0]
    have hroot : jbr t ≤ Real.sqrt 5 * jbr tau := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hjt.le, Real.sqrt_sq (by positivity)] at h
    have hpow : jbr t ^ P.b ≤ 5 ^ (P.b / 2) * jbr tau ^ P.b := by
      have h1 : jbr t ^ P.b ≤ (Real.sqrt 5 * jbr tau) ^ P.b :=
        Real.rpow_le_rpow hjt.le hroot hb0
      rw [Real.mul_rpow (Real.sqrt_nonneg 5) hjtau.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
        show (1 : ℝ) / 2 * P.b = P.b / 2 by ring] at h1
      exact h1
    have hk1 : timeKernel1 P t tau = 5 ^ (P.b / 2) * jbr tau ^ (-(nuP P)) := by
      rw [timeKernel1, if_pos hI]
    have hmuw : (5 : ℝ) ^ (P.b / 2) ≤ muw P w t tau := by
      rw [muw, hk1]
      have h2 : (0 : ℝ) ≤ timeKernel2 P w t tau := timeKernel2_nonneg P has w t tau
      have hexp : jbr tau ^ (nuP P) * ((5 : ℝ) ^ (P.b / 2) * jbr tau ^ (-(nuP P)))
          = (5 : ℝ) ^ (P.b / 2) := by
        rw [show jbr tau ^ (nuP P) * ((5 : ℝ) ^ (P.b / 2) * jbr tau ^ (-(nuP P)))
            = (5 : ℝ) ^ (P.b / 2) * (jbr tau ^ (nuP P) * jbr tau ^ (-(nuP P))) by ring,
          hnucancel, mul_one]
      nlinarith [hnu0, hexp, mul_nonneg hnu0.le h2]
    calc jbr t ^ P.b * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
            * mixedBracket k (t • latticeToEuclidean k - w) ^ P.s))
        ≤ jbr t ^ P.b * 1 := mul_le_mul_of_nonneg_left hE1 hjtb.le
      _ = jbr t ^ P.b := mul_one _
      _ ≤ 5 ^ (P.b / 2) * jbr tau ^ P.b := hpow
      _ ≤ muw P w t tau * jbr tau ^ P.b := mul_le_mul_of_nonneg_right hmuw hjtaub.le
  · have hhalf : tau < t / 2 := by linarith [hII.2.1]
    have h18 := jbr_rpow_mul_exp_gap_le P has hII.2.2 h0 hhalf hk w
    have hk2 : timeKernel2 P w t tau
        = Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) * jbr tau ^ (-(nuP P)) := by
      rw [timeKernel2, if_pos hII]
    have hmuw : Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) ≤ muw P w t tau := by
      rw [muw, hk2]
      have h1 : (0 : ℝ) ≤ timeKernel1 P t tau := timeKernel1_nonneg P t tau
      have hexp : jbr tau ^ (nuP P)
          * (Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) * jbr tau ^ (-(nuP P)))
          = Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) := by
        rw [show jbr tau ^ (nuP P)
            * (Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) * jbr tau ^ (-(nuP P)))
            = (Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ))
                * (jbr tau ^ (nuP P) * jbr tau ^ (-(nuP P))) by ring, hnucancel, mul_one]
      nlinarith [hnu0, hexp, mul_nonneg hnu0.le h1]
    have hone : (1 : ℝ) ≤ jbr tau ^ P.b := by
      have h := Real.rpow_le_rpow zero_le_one (one_le_jbr tau) hb0
      rwa [Real.one_rpow] at h
    calc jbr t ^ P.b * Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
            * mixedBracket k (t • latticeToEuclidean k - w) ^ P.s))
        ≤ Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) := h18
      _ ≤ muw P w t tau := hmuw
      _ = muw P w t tau * 1 := (mul_one _).symm
      _ ≤ muw P w t tau * jbr tau ^ P.b :=
          mul_le_mul_of_nonneg_left hone (muw_nonneg P has w t tau)

/-! ## Steps 2–4 composed — the pointwise core of `lem:P11-majorant` -/

/-- **Steps 2, 3 and 4 of `lem:P11-majorant`, composed.** With `ξ = kt − w`, `L = (ℓ,ℓτ)` and
`M = (k−ℓ, ξ−ℓτ)`, for `k ≠ 0`, `0 ≤ τ ≤ t` and outside the reaction region `HL`:

`⟨t⟩^b·𝒜(t;k,kt)·⟨L⟩·⟨M⟩ ≤ 2^{σ/2}3^σ·e^{λ̄⟨w⟩^s}⟨w⟩^σ·μ_w(t,τ)·⟨L⟩^{1−σ}(⟨τ⟩^b𝒜(τ;ℓ,ℓτ))𝖡(τ;M)`.

Every factor on the right is one factor of `eq:P11-majorant`'s integrand: the `w`-block is what the
heat kernel absorbs, `μ_w` is `eq:P11-mu`, and the last bracket is exactly what `ϱ(τ,ℓ)` and
`Φ^♯(τ,k−ℓ)` are built from once the two norms `‖ρ̂(τ,ℓ)‖` and `‖â(τ,k−ℓ)‖` are multiplied back in.

The bookkeeping closes with nothing left over in either direction: item 16's `⟨L⟩^{−σ}` against item
17's `⟨L⟩` gives `⟨L⟩^{1−σ}`; item 17's `⟨M⟩` against `𝒜(τ;M)` gives `𝖡(τ;M)`; and `μ_w`'s `⟨τ⟩^{ν}`
cancels both kernels' `⟨τ⟩^{−ν}`. -/
theorem pointwise_majorant_core (P : LDParameters d) (has : P.a < P.s) {t tau : ℝ}
    (h0 : 0 ≤ tau) (hle : tau ≤ t) {k : LatticeVec d} (hk : k ≠ 0) (l : LatticeVec d)
    (w : EuclideanSpace ℝ (Fin d))
    (hreg : ¬ HLregion k l tau (t • latticeToEuclidean k - w)) :
    jbr t ^ P.b * streamSymbolA P t k
        * (mixedBracket l (tau • latticeToEuclidean l)
            * mixedBracket (k - l)
                (t • latticeToEuclidean k - w - tau • latticeToEuclidean l))
      ≤ 2 ^ (P.sigma / 2) * 3 ^ P.sigma
          * (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * muw P w t tau
          * (mixedBracket l (tau • latticeToEuclidean l) ^ (1 - P.sigma)
              * (jbr tau ^ P.b * streamSymbolA P tau l)
              * symbolB P tau (k - l)
                  (t • latticeToEuclidean k - w - tau • latticeToEuclidean l)) := by
  set xi : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean k - w with hxi
  set L : ℝ := mixedBracket l (tau • latticeToEuclidean l) with hL
  set M : ℝ := mixedBracket (k - l) (xi - tau • latticeToEuclidean l) with hM
  set E : ℝ := Real.exp (-((3 : ℝ) ^ (-P.s) * (lam P tau - lam P t)
    * mixedBracket k xi ^ P.s)) with hE
  set Wb : ℝ := Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma with hWb
  have hL0 : (0 : ℝ) < L := mixedBracket_pos _ _
  have hM0 : (0 : ℝ) < M := mixedBracket_pos _ _
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hjtb : (0 : ℝ) < jbr t ^ P.b := Real.rpow_pos_of_pos (jbr_pos t) _
  have hW0 : (0 : ℝ) < Wb := by
    rw [hWb]
    have h1 : (0 : ℝ) < Real.exp (lam P 0 * jbr w ^ P.s) := Real.exp_pos _
    have h2 : (0 : ℝ) < jbr w ^ P.sigma := Real.rpow_pos_of_pos (jbr_pos w) _
    positivity
  have h2s : (0 : ℝ) < (2 : ℝ) ^ (P.sigma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h3s : (0 : ℝ) < (3 : ℝ) ^ P.sigma := Real.rpow_pos_of_pos (by norm_num) _
  have hAtau : (0 : ℝ) < symbolA P tau l (tau • latticeToEuclidean l) := symbolA_pos _ _ _ _
  have hAM : (0 : ℝ) < symbolA P tau (k - l) (xi - tau • latticeToEuclidean l) :=
    symbolA_pos _ _ _ _
  have hLsig : (0 : ℝ) < L ^ P.sigma := Real.rpow_pos_of_pos hL0 _
  have hLid : L ^ (1 - P.sigma) = L / L ^ P.sigma := by
    rw [Real.rpow_sub hL0, Real.rpow_one]
  have hBid : symbolB P tau (k - l) (xi - tau • latticeToEuclidean l)
      = M * symbolA P tau (k - l) (xi - tau • latticeToEuclidean l) := by
    rw [symbolB, hM]
  set Cof : ℝ := 2 ^ (P.sigma / 2) * 3 ^ P.sigma * Wb
    * (L ^ (1 - P.sigma) * symbolA P tau l (tau • latticeToEuclidean l)
        * symbolB P tau (k - l) (xi - tau • latticeToEuclidean l)) with hCof
  have hCof0 : (0 : ℝ) ≤ Cof := by
    rw [hCof]
    have hB0 : (0 : ℝ) < symbolB P tau (k - l) (xi - tau • latticeToEuclidean l) := by
      rw [hBid]; positivity
    have hL1 : (0 : ℝ) < L ^ (1 - P.sigma) := Real.rpow_pos_of_pos hL0 _
    positivity
  -- Steps 2 and 3, both against nonnegative cofactors
  have hinner : streamSymbolA P t k
      ≤ 2 ^ (P.sigma / 2)
          * (3 ^ P.sigma * (symbolA P tau l (tau • latticeToEuclidean l) / L ^ P.sigma)
              * symbolA P tau (k - l) (xi - tau • latticeToEuclidean l) * E) * Wb := by
    have h1 : symbolA P t k xi
        ≤ 3 ^ P.sigma * (symbolA P tau l (tau • latticeToEuclidean l) / L ^ P.sigma)
            * symbolA P tau (k - l) (xi - tau • latticeToEuclidean l) * E :=
      symbolA_le_of_not_HL P h0 hle k l xi hreg
    have h2 := streamSymbolA_le_weight_move P t (le_trans h0 hle) k w
    rw [← hxi] at h2
    refine le_trans h2 ?_
    calc 2 ^ (P.sigma / 2) * symbolA P t k xi
            * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma
        = (2 ^ (P.sigma / 2) * symbolA P t k xi) * Wb := by rw [hWb]; ring
      _ ≤ (2 ^ (P.sigma / 2)
            * (3 ^ P.sigma * (symbolA P tau l (tau • latticeToEuclidean l) / L ^ P.sigma)
                * symbolA P tau (k - l) (xi - tau • latticeToEuclidean l) * E)) * Wb :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2s.le) hW0.le
      _ = _ := by ring
  have hstep4 : jbr t ^ P.b * E ≤ muw P w t tau * jbr tau ^ P.b :=
    jbr_rpow_mul_exp_gap_le_muw P has h0 hle hk w
  have hmul0 : (0 : ℝ) ≤ jbr t ^ P.b * (L * M) := by positivity
  calc jbr t ^ P.b * streamSymbolA P t k * (L * M)
      = (jbr t ^ P.b * (L * M)) * streamSymbolA P t k := by ring
    _ ≤ (jbr t ^ P.b * (L * M))
          * (2 ^ (P.sigma / 2)
              * (3 ^ P.sigma * (symbolA P tau l (tau • latticeToEuclidean l) / L ^ P.sigma)
                  * symbolA P tau (k - l) (xi - tau • latticeToEuclidean l) * E) * Wb) :=
        mul_le_mul_of_nonneg_left hinner hmul0
    _ = Cof * (jbr t ^ P.b * E) := by
        rw [hCof, hLid, hBid]
        field_simp
    _ ≤ Cof * (muw P w t tau * jbr tau ^ P.b) := mul_le_mul_of_nonneg_left hstep4 hCof0
    _ = 2 ^ (P.sigma / 2) * 3 ^ P.sigma * Wb * muw P w t tau
          * (L ^ (1 - P.sigma) * (jbr tau ^ P.b * streamSymbolA P tau l)
              * symbolB P tau (k - l) (xi - tau • latticeToEuclidean l)) := by
        rw [hCof, streamSymbolA]
        ring

/-! ## `μ_w` separates in `(w, τ)`

**This is not visible from `eq:P11-mu` and it is what makes `lem:P11-majorant`'s integral interchange
cheap.** `eq:P11-mu` writes `μ_w(t,τ) = ⟨τ⟩^{ν}(N₁(t,τ) + N₂(w,t,τ))`, and the only `w`-dependence
anywhere in it is the single factor `⟨w⟩^{sα}` inside `N₂`. Pulling that factor out gives

    μ_w(t,τ) = A_μ(t,τ) + ⟨w⟩^{sα}·B_μ(t,τ),

a sum of two products of a function of `τ` alone with a function of `w` alone. Consequently the
`dτ dw` double integral of `Φ(w)·μ_w(t,τ)·V(τ)` evaluates to the **same** pair of products
`(∫Φ)(∫A_μV) + (∫Φ⟨w⟩^{sα})(∫B_μV)` in either order, with no product measure, no Tonelli theorem and
no joint measurability in `(τ,w)` — only measurability in `τ` of one summand. -/

/-- The `w`-free part of `eq:P11-mu`. -/
noncomputable def Amu (P : LDParameters d) (t tau : ℝ) : ℝ :=
  jbr tau ^ (nuP P) * timeKernel1 P t tau

/-- `N₂` with its single `w`-factor `⟨w⟩^{sα}` removed. -/
noncomputable def tk2base (P : LDParameters d) (t tau : ℝ) : ℝ :=
  if 0 ≤ tau ∧ 2 * tau < t ∧ 2 < t then
    Cgap P * jbr t ^ (-2 : ℝ) * jbr tau ^ (-(nuP P))
  else 0

/-- The coefficient of `⟨w⟩^{sα}` in `eq:P11-mu`. -/
noncomputable def Bmu (P : LDParameters d) (t tau : ℝ) : ℝ :=
  jbr tau ^ (nuP P) * tk2base P t tau

theorem tk2base_nonneg (P : LDParameters d) (has : P.a < P.s) (t tau : ℝ) :
    0 ≤ tk2base P t tau := by
  rw [tk2base]
  split
  · have h1 : (0 : ℝ) < Cgap P := Cgap_pos P has
    have h2 : (0 : ℝ) < jbr t ^ (-2 : ℝ) := Real.rpow_pos_of_pos (jbr_pos t) _
    have h3 : (0 : ℝ) < jbr tau ^ (-(nuP P)) := Real.rpow_pos_of_pos (jbr_pos tau) _
    positivity
  · exact le_refl 0

theorem Amu_nonneg (P : LDParameters d) (t tau : ℝ) : 0 ≤ Amu P t tau := by
  rw [Amu]
  have h1 : (0 : ℝ) ≤ timeKernel1 P t tau := timeKernel1_nonneg P t tau
  have h2 : (0 : ℝ) < jbr tau ^ (nuP P) := Real.rpow_pos_of_pos (jbr_pos tau) _
  positivity

theorem Bmu_nonneg (P : LDParameters d) (has : P.a < P.s) (t tau : ℝ) : 0 ≤ Bmu P t tau := by
  rw [Bmu]
  have h1 : (0 : ℝ) ≤ tk2base P t tau := tk2base_nonneg P has t tau
  have h2 : (0 : ℝ) < jbr tau ^ (nuP P) := Real.rpow_pos_of_pos (jbr_pos tau) _
  positivity

/-- `N₂` factors: its only `w`-dependence is the single power `⟨w⟩^{sα}`. -/
theorem timeKernel2_eq_base (P : LDParameters d) (w : EuclideanSpace ℝ (Fin d)) (t tau : ℝ) :
    timeKernel2 P w t tau = jbr w ^ (P.s * alphaP11 P) * tk2base P t tau := by
  rw [timeKernel2, tk2base]
  split
  · ring
  · ring

/-- **`μ_w` separates in `(w, τ)`.** -/
theorem muw_eq_separated (P : LDParameters d) (w : EuclideanSpace ℝ (Fin d)) (t tau : ℝ) :
    muw P w t tau = Amu P t tau + jbr w ^ (P.s * alphaP11 P) * Bmu P t tau := by
  rw [muw, timeKernel2_eq_base, Amu, Bmu]
  ring

/-- The separation, in `ℝ≥0∞`. -/
theorem ofReal_muw_separated (P : LDParameters d) (has : P.a < P.s)
    (w : EuclideanSpace ℝ (Fin d)) (t tau : ℝ) :
    ENNReal.ofReal (muw P w t tau)
      = ENNReal.ofReal (Amu P t tau)
        + ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)) * ENNReal.ofReal (Bmu P t tau) := by
  rw [muw_eq_separated, ENNReal.ofReal_add (Amu_nonneg P t tau)
    (mul_nonneg (Real.rpow_nonneg (jbr_pos w).le _) (Bmu_nonneg P has t tau)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos w).le _)]

/-! ## Measurability of the two `τ`-coefficients -/

theorem measurableSet_branch1 (t : ℝ) :
    MeasurableSet {tau : ℝ | 0 ≤ tau ∧ tau ≤ t ∧ (t ≤ 2 * tau ∨ t ≤ 2)} := by
  have h1 : MeasurableSet {tau : ℝ | 0 ≤ tau} := measurableSet_Ici
  have h2 : MeasurableSet {tau : ℝ | tau ≤ t} := measurableSet_Iic
  have h3 : MeasurableSet {tau : ℝ | t ≤ 2 * tau} := by
    have hset : {tau : ℝ | t ≤ 2 * tau} = Set.Ici (t / 2) := by
      ext tau
      simp only [Set.mem_setOf_eq, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact measurableSet_Ici
  have h4 : MeasurableSet {_tau : ℝ | t ≤ 2} := by
    by_cases h : t ≤ 2
    · have : {_tau : ℝ | t ≤ 2} = Set.univ := by ext tau; simp [h]
      rw [this]; exact MeasurableSet.univ
    · have : {_tau : ℝ | t ≤ 2} = (∅ : Set ℝ) := by ext tau; simp [h]
      rw [this]; exact MeasurableSet.empty
  simp only [Set.setOf_and, Set.setOf_or]
  exact h1.inter (h2.inter (h3.union h4))

theorem measurableSet_branch2 (t : ℝ) :
    MeasurableSet {tau : ℝ | 0 ≤ tau ∧ 2 * tau < t ∧ 2 < t} := by
  have h1 : MeasurableSet {tau : ℝ | 0 ≤ tau} := measurableSet_Ici
  have h2 : MeasurableSet {tau : ℝ | 2 * tau < t} := by
    have hset : {tau : ℝ | 2 * tau < t} = Set.Iio (t / 2) := by
      ext tau
      simp only [Set.mem_setOf_eq, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact measurableSet_Iio
  have h3 : MeasurableSet {_tau : ℝ | 2 < t} := by
    by_cases h : 2 < t
    · have : {_tau : ℝ | 2 < t} = Set.univ := by ext tau; simp [h]
      rw [this]; exact MeasurableSet.univ
    · have : {_tau : ℝ | 2 < t} = (∅ : Set ℝ) := by ext tau; simp [h]
      rw [this]; exact MeasurableSet.empty
  simp only [Set.setOf_and]
  exact h1.inter (h2.inter h3)

theorem measurable_jbr_rpow (c : ℝ) : Measurable fun tau : ℝ => jbr tau ^ c :=
  (FieldTrace.continuous_jbr_rpow c).measurable

theorem measurable_Amu (P : LDParameters d) (t : ℝ) : Measurable (Amu P t) := by
  have hk : Measurable (timeKernel1 P t) := by
    have hfun : timeKernel1 P t
        = fun tau : ℝ => if tau ∈ {tau : ℝ | 0 ≤ tau ∧ tau ≤ t ∧ (t ≤ 2 * tau ∨ t ≤ 2)}
            then 5 ^ (P.b / 2) * jbr tau ^ (-(nuP P)) else 0 := by
      funext tau; rw [timeKernel1]; rfl
    rw [hfun]
    exact Measurable.ite (measurableSet_branch1 t)
      (measurable_const.mul (measurable_jbr_rpow _)) measurable_const
  exact (measurable_jbr_rpow _).mul hk

theorem measurable_Bmu (P : LDParameters d) (t : ℝ) : Measurable (Bmu P t) := by
  have hk : Measurable (tk2base P t) := by
    have hfun : tk2base P t
        = fun tau : ℝ => if tau ∈ {tau : ℝ | 0 ≤ tau ∧ 2 * tau < t ∧ 2 < t}
            then Cgap P * jbr t ^ (-2 : ℝ) * jbr tau ^ (-(nuP P)) else 0 := by
      funext tau; rw [tk2base]; rfl
    rw [hfun]
    exact Measurable.ite (measurableSet_branch2 t)
      (measurable_const.mul (measurable_jbr_rpow _)) measurable_const
  exact (measurable_jbr_rpow _).mul hk

/-! ## The `dτ dw` interchange, without Tonelli

This is what the separation buys. `lem:P11-majorant`'s right-hand side puts `∫⁻ w` **outside** and
`∫⁻ τ` inside, while `hsplit` writes `T_{LH}+T_{HH}` with `dξ dτ`, i.e. `τ` outside — so the estimate
has to cross the two orders. In `ℝ≥0∞` a general interchange is `lintegral_lintegral_swap`, which
needs `AEMeasurable` of the **uncurried** integrand on a product measure. Because `μ_w` separates,
that is not needed: both orders reduce by pure `lintegral` algebra to the same pair of products

    (∫⁻ Φ)·(∫⁻ A_μ·V) + (∫⁻ Φ·⟨w⟩^{sα})·(∫⁻ B_μ·V),

and the only hypothesis is measurability **in `τ` alone** of `V`. No product measure is ever formed.
-/

/-- **The `dτ dw` interchange of `lem:P11-majorant`, via the separation of `μ_w`.**

`hV` is the one hypothesis `eq:P11-majorant` needs beyond the source's own, and it is genuinely
needed: `V` will be `τ ↦ Vsum P a ρ τ k`, a `tsum` over `kstar` whose summand contains
`Phisharp P a τ (k−ℓ) = ⨆_η …`, an **uncountable** supremum, and `varrho`'s `‖ρ̂(τ,ℓ)‖`. Neither is
measurable in `τ` without assumptions on `a` and `ρ` that the source does not state. It is the
narrowest form of the assumption: measurability in `τ` only, never joint measurability in `(τ,w)`. -/
theorem lintegral_lintegral_muw_comm (P : LDParameters d) (has : P.a < P.s) (t : ℝ)
    (Phi : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hPhi : Measurable Phi)
    (V : ℝ → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ w : EuclideanSpace ℝ (Fin d),
        Phi w * (ENNReal.ofReal (muw P w t tau) * V tau))
      = ∫⁻ w : EuclideanSpace ℝ (Fin d),
          Phi w * ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau := by
  classical
  set jw : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)) with hjw
  have hjwmeas : Measurable jw := by
    rw [hjw]
    exact ENNReal.measurable_ofReal.comp
      ((FieldTrace.continuous_jbr_rpow (P.s * alphaP11 P)).measurable)
  have hPhiMul (c : ℝ≥0∞) : Measurable (fun w => Phi w * c) :=
    hPhi.mul measurable_const
  have hPhiJw : Measurable (fun w => Phi w * jw w) := hPhi.mul hjwmeas
  set IA : ℝ≥0∞ := ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Amu P t tau) * V tau with hIA
  set IB : ℝ≥0∞ := ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Bmu P t tau) * V tau with hIB
  have hAmeas : Measurable fun tau : ℝ => ENNReal.ofReal (Amu P t tau) * V tau :=
    (ENNReal.measurable_ofReal.comp (measurable_Amu P t)).mul hV
  have hBmeas : Measurable fun tau : ℝ => ENNReal.ofReal (Bmu P t tau) * V tau :=
    (ENNReal.measurable_ofReal.comp (measurable_Bmu P t)).mul hV
  -- the common value of the two orders
  have hleft : (∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ w : EuclideanSpace ℝ (Fin d),
        Phi w * (ENNReal.ofReal (muw P w t tau) * V tau))
      = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * IA
        + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * jw w) * IB := by
    have hinner : ∀ tau : ℝ, (∫⁻ w : EuclideanSpace ℝ (Fin d),
          Phi w * (ENNReal.ofReal (muw P w t tau) * V tau))
        = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * (ENNReal.ofReal (Amu P t tau) * V tau)
          + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * jw w)
              * (ENNReal.ofReal (Bmu P t tau) * V tau) := by
      intro tau
      have hpt : ∀ w : EuclideanSpace ℝ (Fin d),
          Phi w * (ENNReal.ofReal (muw P w t tau) * V tau)
            = Phi w * (ENNReal.ofReal (Amu P t tau) * V tau)
              + (Phi w * jw w) * (ENNReal.ofReal (Bmu P t tau) * V tau) := by
        intro w
        rw [ofReal_muw_separated P has w t tau, hjw]
        ring
      rw [lintegral_congr hpt,
        lintegral_add_left (hPhiMul (ENNReal.ofReal (Amu P t tau) * V tau)) _,
        lintegral_mul_const _ hPhi, lintegral_mul_const _ hPhiJw]
    have hAOuter : Measurable (fun tau =>
        (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * (ENNReal.ofReal (Amu P t tau) * V tau)) :=
      measurable_const.mul hAmeas
    rw [lintegral_congr hinner, hIA, hIB,
      lintegral_add_left hAOuter _,
      lintegral_const_mul _ hAmeas, lintegral_const_mul _ hBmeas]
  have hright : (∫⁻ w : EuclideanSpace ℝ (Fin d),
        Phi w * ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau)
      = (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w) * IA
        + (∫⁻ w : EuclideanSpace ℝ (Fin d), Phi w * jw w) * IB := by
    have hinner : ∀ w : EuclideanSpace ℝ (Fin d),
        (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau)
          = IA + jw w * IB := by
      intro w
      have hpt : ∀ tau : ℝ, ENNReal.ofReal (muw P w t tau) * V tau
          = ENNReal.ofReal (Amu P t tau) * V tau
            + jw w * (ENNReal.ofReal (Bmu P t tau) * V tau) := by
        intro tau
        rw [ofReal_muw_separated P has w t tau, hjw]
        ring
      rw [lintegral_congr hpt, hIA, hIB,
        lintegral_add_left hAmeas _, lintegral_const_mul _ hBmeas]
    have hpt2 : ∀ w : EuclideanSpace ℝ (Fin d),
        Phi w * (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau)
          = Phi w * IA + (Phi w * jw w) * IB := by
      intro w
      rw [hinner w]
      ring
    rw [lintegral_congr hpt2, lintegral_add_left (hPhiMul IA) _,
      lintegral_mul_const _ hPhi, lintegral_mul_const _ hPhiJw]
  rw [hleft, hright]

end LandauDamping.Density
