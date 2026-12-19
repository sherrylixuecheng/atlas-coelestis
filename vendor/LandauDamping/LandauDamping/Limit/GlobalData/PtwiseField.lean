import LandauDamping.Limit.GlobalData.PtwiseDensity

/-!
# R7 — the characteristic-line field estimate, from the pointwise density bound

`cleanLD.tex`'s field endpoint (`thm:MV`, `:144`) is

    ∑_{k≠0} e^{2λ₂⟨k,tk⟩^s}‖Ê_F(t,k)‖² ≤ (Cε)² ,   uniformly in `t ≥ 0`.

This module derives it from `Limit.ptwise_density_bound`'s conclusion
`‖Aρ̂(t)‖²_{ℓ²_k} ≤ K·⟨t⟩·ε₀²` in one summation — `Limit.fieldPtSq_le`.

## Why this is now cheap, and why the `λ₁ > (3/2)λ₂` constraint is gone

`_formalization/r7_scoping.md` priced this step against the *old* input
`Limit.damping_modewise`, whose exponential rate is `(2/3)λ_∞` — a cube-root loss inherent to the
generic `FunctionSpaces.lipschitz_tail_decay_weighted` mechanism, not to R7. Summing that against
`e^{2λ₂⟨·⟩^s}` needs `2λ₂ − (4/3)λ_∞ < 0`, i.e. `λ₂ < (2/3)λ_∞`, which forces the public ratio
`λ₁ > (3/2)λ₂` that `cleanLD.tex` does not state. **That constraint was a property of the retired
route, and it is gone here.**

`Limit.rhoPtSq` carries `𝒜(t;k,kt) = e^{λ(t)⟨k,kt⟩^s}⟨k,kt⟩^σ` — the *undegraded* radius `λ(t)`.
The comparison needed is therefore only `λ₂ < λ(t)`, and `λ₂ < λ_∞ < λ(t)` is already in
`LDParameters` (`hlam2inf`, `lamInf_lt_lam`). No new hypothesis, no ratio.

The remaining question the blueprint flagged — "check explicitly whether the `⟨t⟩` polynomial
factor from Stage A is absorbed by the weight, don't assume" — is answered affirmatively and with
room to spare: `rhoPtSq`'s weight carries `⟨t⟩^{2b}` with `b > 6`, so the single `⟨t⟩` of
`lem:Ptwise` is paid out of `⟨t⟩^{2b}` and `⟨t⟩^{1−2b} ≤ 1`. The conclusion is uniform in `t`,
with no `t`-dependence left at all. Only `1 ≤ 2b` is used, so the margin is enormous.

## The three per-mode steps

At each nonzero mode, with `B = ⟨k,kt⟩`:

* `|k|·|Ŵ(k)| ≤ C_W|k|^{-1} ≤ C_W` — correction C6's symbol bound, with `|k| ≥ 1`;
* `e^{2λ₂B^s} ≤ e^{2λ(t)B^s} ≤ 𝒜(t;k,kt)²` — the radius comparison, then `B^σ ≥ 1`;
* `⟨t⟩ ≤ (⟨t⟩^b)²` — the `⟨t⟩` of `lem:Ptwise`, paid.

## Interval and regime

Every real `t` (no positivity needed: `λ₂ < λ(t)` holds on all of `ℝ`, and `⟨t⟩ ≥ 1` always).
`0 ≤ C_W`, `0 ≤ K`, `0 ≤ ε₀`.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), field clause; the input is BMM arXiv:1311.2870 `lem:Ptwise`
as ported in `LandauDamping/Limit/GlobalData/PtwiseDensity.lean`. Register entry
`_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`.

## Main theorems

* `Limit.fieldMode_sq_mul_jbr_le` — the per-mode step.
* `Limit.fieldPtSq_le` — the field endpoint, uniform in `t`.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping

namespace Limit

variable {d : ℕ}

/-- **The per-mode step of R7.**  For every nonzero mode and every real `t`,

    ⟨t⟩·e^{2λ₂⟨k,kt⟩^s}·(|k|·|Ŵ(k)|·‖ρ̂(t,k)‖)² ≤ C_W²·(⟨t⟩^b𝒜(t;k,kt)‖ρ̂(t,k)‖)² .

Three ingredients, all already landed: the symbol bound `|Ŵ(k)| ≤ C_W|k|^{-2}` with `|k| ≥ 1`;
the radius comparison `λ₂ < λ_∞ < λ(t)` (`P.hlam2inf`, `lamInf_lt_lam`) followed by `⟨k,kt⟩^σ ≥ 1`;
and `⟨t⟩ ≤ (⟨t⟩^b)²`, which is where `lem:Ptwise`'s single `⟨t⟩` is paid. -/
theorem fieldMode_sq_mul_jbr_le (P : LDParameters d) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-2 : ℝ))
    (t : ℝ) {k : LatticeVec d} (hk : k ≠ 0) :
    jbr t
        * (Real.exp (2 * P.lam2 * mixedBracket k (t • latticeToEuclidean k) ^ P.s)
          * (latticeNorm k * ‖W k‖ * ‖rho t k‖) ^ 2)
      ≤ C_W ^ 2 * Volterra.Resolvent.wAbs P rho k t ^ 2 := by
  have hk1 : (1 : ℝ) ≤ latticeNorm k := one_le_latticeNorm hk
  have hkpos : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one hk1
  have hrho0 : (0 : ℝ) ≤ ‖rho t k‖ := norm_nonneg _
  set B : ℝ := mixedBracket k (t • latticeToEuclidean k) with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mixedBracket _ _
  have hBs : (0 : ℝ) ≤ B ^ P.s := Real.rpow_nonneg (by linarith) _
  have hjt1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  -- (i) the symbol bound: `|k|·|W(k)| ≤ C_W`
  have hWk : latticeNorm k * ‖W k‖ ≤ C_W := by
    have hpow : latticeNorm k * latticeNorm k ^ (-2 : ℝ) = latticeNorm k ^ (-1 : ℝ) := by
      nth_rewrite 1 [show (latticeNorm k : ℝ) = latticeNorm k ^ (1 : ℝ) from
        (Real.rpow_one _).symm]
      rw [← Real.rpow_add hkpos]
      norm_num
    have hcancel : latticeNorm k * (C_W * latticeNorm k ^ (-2 : ℝ))
        = C_W * latticeNorm k ^ (-1 : ℝ) := by
      rw [← hpow]
      ring
    have hinv : latticeNorm k ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    have hinv0 : (0 : ℝ) ≤ latticeNorm k ^ (-1 : ℝ) := Real.rpow_nonneg hkpos.le _
    calc latticeNorm k * ‖W k‖
        ≤ latticeNorm k * (C_W * latticeNorm k ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hW k hk) hkpos.le
      _ = C_W * latticeNorm k ^ (-1 : ℝ) := hcancel
      _ ≤ C_W := by nlinarith [hCW, hinv, hinv0]
  have hWk0 : (0 : ℝ) ≤ latticeNorm k * ‖W k‖ := mul_nonneg hkpos.le (norm_nonneg _)
  -- (ii) the radius comparison, then `B^σ ≥ 1`
  have hlam2 : P.lam2 < lam P t := lt_trans P.hlam2inf (lamInf_lt_lam P t)
  have hexp : Real.exp (2 * P.lam2 * B ^ P.s) ≤ Real.exp (lam P t * B ^ P.s) ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ lam P t - P.lam2) hBs]
  have hBsig : (1 : ℝ) ≤ B ^ P.sigma := by
    have h := Real.rpow_le_rpow_of_exponent_le hB1 (sigma_nonneg P)
    rwa [Real.rpow_zero] at h
  have hA : Real.exp (lam P t * B ^ P.s) ≤ streamSymbolA P t k := by
    rw [streamSymbolA, symbolA, ← hB]
    nlinarith [hBsig, (Real.exp_pos (lam P t * B ^ P.s)).le]
  have hA0 : (0 : ℝ) < streamSymbolA P t k := streamSymbolA_pos P t k
  have hexpA : Real.exp (2 * P.lam2 * B ^ P.s) ≤ streamSymbolA P t k ^ 2 := by
    refine le_trans hexp ?_
    exact pow_le_pow_left₀ (Real.exp_pos _).le hA 2
  -- (iii) `⟨t⟩ ≤ (⟨t⟩^b)²`
  have hjb : jbr t ≤ (jbr t ^ P.b) ^ 2 := by
    have hb1 : (1 : ℝ) ≤ 2 * P.b := by linarith [P.hb]
    have h2b : (jbr t ^ P.b) ^ 2 = jbr t ^ (2 * P.b) := by
      rw [← Real.rpow_natCast (jbr t ^ P.b) 2, ← Real.rpow_mul (jbr_pos t).le]
      congr 1
      push_cast
      ring
    rw [h2b]
    calc jbr t = jbr t ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ jbr t ^ (2 * P.b) := Real.rpow_le_rpow_of_exponent_le hjt1 hb1
  have hjb0 : (0 : ℝ) ≤ (jbr t ^ P.b) ^ 2 := sq_nonneg _
  -- assemble
  have hsq : (latticeNorm k * ‖W k‖ * ‖rho t k‖) ^ 2
      ≤ C_W ^ 2 * ‖rho t k‖ ^ 2 := by
    have h := mul_le_mul hWk le_rfl hrho0 hCW
    nlinarith [h, mul_nonneg hWk0 hrho0, hrho0, hCW]
  have hwsq : Volterra.Resolvent.wAbs P rho k t ^ 2
      = (jbr t ^ P.b) ^ 2 * streamSymbolA P t k ^ 2 * ‖rho t k‖ ^ 2 := by
    rw [Volterra.Resolvent.wAbs_def]
    ring
  rw [hwsq]
  have hstep1 : jbr t * (Real.exp (2 * P.lam2 * B ^ P.s)
        * (latticeNorm k * ‖W k‖ * ‖rho t k‖) ^ 2)
      ≤ (jbr t ^ P.b) ^ 2 * (streamSymbolA P t k ^ 2 * (C_W ^ 2 * ‖rho t k‖ ^ 2)) := by
    have hinner : Real.exp (2 * P.lam2 * B ^ P.s) * (latticeNorm k * ‖W k‖ * ‖rho t k‖) ^ 2
        ≤ streamSymbolA P t k ^ 2 * (C_W ^ 2 * ‖rho t k‖ ^ 2) :=
      mul_le_mul hexpA hsq (sq_nonneg _) (sq_nonneg _)
    have hinner0 : (0 : ℝ) ≤ streamSymbolA P t k ^ 2 * (C_W ^ 2 * ‖rho t k‖ ^ 2) := by positivity
    calc jbr t * (Real.exp (2 * P.lam2 * B ^ P.s)
          * (latticeNorm k * ‖W k‖ * ‖rho t k‖) ^ 2)
        ≤ jbr t * (streamSymbolA P t k ^ 2 * (C_W ^ 2 * ‖rho t k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by linarith)
      _ ≤ (jbr t ^ P.b) ^ 2 * (streamSymbolA P t k ^ 2 * (C_W ^ 2 * ‖rho t k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hjb hinner0
  calc jbr t * (Real.exp (2 * P.lam2 * B ^ P.s)
        * (latticeNorm k * ‖W k‖ * ‖rho t k‖) ^ 2)
      ≤ (jbr t ^ P.b) ^ 2 * (streamSymbolA P t k ^ 2 * (C_W ^ 2 * ‖rho t k‖ ^ 2)) := hstep1
    _ = C_W ^ 2 * ((jbr t ^ P.b) ^ 2 * streamSymbolA P t k ^ 2 * ‖rho t k‖ ^ 2) := by ring

/-- **R7 — the characteristic-line field estimate.**

    ∑_{k≠0} e^{2λ₂⟨k,kt⟩^s}·E(k)² ≤ C_W²·K·ε₀² ,

for any field-mode modulus `E` dominated by `|k|·|Ŵ(k)|·‖ρ̂(t,k)‖` — in particular the modulus of
`Limit.bareFieldCoeff W · t k = −i·k·Ŵ(k)·ρ̂(t,k)`, whose `ℓ²(Fin d)` norm is exactly that product.

**Uniform in `t`**: the right-hand side has no `t` in it at all.  `lem:Ptwise`'s single `⟨t⟩` is
paid out of `rhoPtSq`'s own `⟨t⟩^{2b}` weight (`b > 6`, so `1 ≤ 2b` with room to spare), and the
radius comparison needs only `λ₂ < λ_∞`, which is `LDParameters.hlam2inf`.  **No relation between
`λ₁` and `λ₂` is used anywhere** — that constraint belonged to the retired `damping_modewise`
route, not to this one (module docstring).

`hrho` is exactly `Limit.ptwise_density_bound`'s conclusion, in its own shape. -/
theorem fieldPtSq_le (P : LDParameters d) {C_W K eps0 t : ℝ} (hCW : 0 ≤ C_W)
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-2 : ℝ))
    (E : LatticeVec d → ℝ) (hE0 : ∀ k : LatticeVec d, 0 ≤ E k)
    (hE : ∀ k : LatticeVec d, k ≠ 0 → E k ≤ latticeNorm k * ‖W k‖ * ‖rho t k‖)
    (hrho : rhoPtSq P rho t ≤ ENNReal.ofReal (K * jbr t * eps0 ^ 2)) :
    ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (Real.exp (2 * P.lam2
            * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2)
      ≤ ENNReal.ofReal (C_W ^ 2 * K * eps0 ^ 2) := by
  classical
  have hjt0 : (0 : ℝ) < jbr t := jbr_pos t
  have hcoef0 : (0 : ℝ) ≤ C_W ^ 2 / jbr t := by positivity
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (Real.exp (2 * P.lam2
          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2)
        ≤ ENNReal.ofReal (C_W ^ 2 / jbr t)
            * ENNReal.ofReal (Volterra.Resolvent.wAbs P rho k.1 t ^ 2) := by
    intro k
    rw [← ENNReal.ofReal_mul hcoef0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hjt0]
    have hmono : Real.exp (2 * P.lam2
          * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2
        ≤ Real.exp (2 * P.lam2 * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s)
            * (latticeNorm k.1 * ‖W k.1‖ * ‖rho t k.1‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hE0 k.1) (hE k.1 k.2) 2)
        (Real.exp_pos _).le
    have hkey := fieldMode_sq_mul_jbr_le P hCW W rho hW t k.2
    nlinarith [hmono, hkey, hjt0]
  calc ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (Real.exp (2 * P.lam2
            * mixedBracket k.1 (t • latticeToEuclidean k.1) ^ P.s) * E k.1 ^ 2)
      ≤ ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal (C_W ^ 2 / jbr t)
          * ENNReal.ofReal (Volterra.Resolvent.wAbs P rho k.1 t ^ 2) :=
        ENNReal.tsum_le_tsum hmode
    _ = ENNReal.ofReal (C_W ^ 2 / jbr t) * rhoPtSq P rho t := by
        rw [rhoPtSq, ← ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (C_W ^ 2 / jbr t) * ENNReal.ofReal (K * jbr t * eps0 ^ 2) :=
        mul_le_mul' le_rfl hrho
    _ = ENNReal.ofReal (C_W ^ 2 * K * eps0 ^ 2) := by
        rw [← ENNReal.ofReal_mul hcoef0]
        congr 1
        field_simp

end Limit

end LandauDamping
