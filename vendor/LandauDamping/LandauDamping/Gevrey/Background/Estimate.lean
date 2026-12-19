import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.EuclideanVelocity
import LandauDamping.Gevrey.Background.Field
import LandauDamping.Gevrey.Background.Equilibrium

/-!
# P07 slice 5 — Steps 2–3 of `prop:P07-bg-quantified`, and `C_⋆`

`sec:P07-proof` Steps 2 and 3 of `IntakeTex/P07_energy_linear_background_pedantic.tex`: the
pointwise majorization `eq:P07-step2`, the translation invariance `eq:P07-shear`, and the
resulting `L²` bound `eq:P07-step3` / `eq:P07-Psi-norm`

    ‖B v^α G(t)‖_{L²} ≤ C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k}.

The Cauchy–Schwarz half (Steps 4–5, `eq:P07-main`) is in `Estimate/Pairing.lean`.

## `rem:P07-quantifiers` is structural here

`Cstar` is a **`def` bound outside every `t, α, k, ρ̂, ε, T, f_ε`**: its arguments are
`(σ, C_W, d, m, Θ⁰)` and nothing else. That is not decoration — `rem:P07-quantifiers` says the
order is "for all parameters, for all `(C_W, γ_W, W)`, for all `f⁰` — *there is* `C_⋆` — such that
for all `ε, T, t, |α| ≤ m, f_ε`", and reversing it would destroy the usability of the estimate in
P09, where it is integrated in `t` and summed over `α` under a single constant. Audit item (A2):
`C_⋆` mentions no `ε`, no `T`, no `t`, no `α`.

## The hypothesis block (`rem:P07-unused-params`)

`hσ : 0 ≤ σ`, `hs0 : 0 < s`, `hs1 : s ≤ 1`, `hlam : 0 < lam`, `hlam_le : lam ≤ lam1`, `ht : 0 ≤ t`
— the sub-list `ass:P07-params` and **nothing more**. `λ` enters only through `hlam_le`; audit item
(A3). This is *more general* than `ass:P07-params`, which additionally fixes the radius as a
concrete function of `t`; `δ`, `a`, `λ_∞` never appear here. A caller holding an `LDParameters`
gets the whole block free (`sigma_nonneg`, `s_pos`, `s_le_one`, `lam_pos`, `lam_lt_lam1` -- the
last at `0 ≤ t`, which this block already has).

## Why `‖Aρ_ε(t)‖_{ℓ²_k}` appears at all

Step 3, not Cauchy–Schwarz, is where it is created: for each fixed `k` the map `η ↦ η − t·k` is a
translation of `ℝ^d` and Lebesgue measure is translation invariant, so
`∫ w_t(η − t·k)² dη = Θ_α(t)²` is **independent of `k`** and factors out of the `k`-sum. Without
the change of variables the `ξ`-integral would still depend on `k` — correction (C4) of the source,
and the reason `lem:P07-split`'s residual factor has to be `k`-free.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## `eq:P07-Cstar` -/

/-- **`eq:P07-Cstar`.** `C_⋆ = 2^{(σ+2)/2} C_W (√d + m) Θ⁰`.

Bound **outside** every `t`, `α`, `k`, `ρ̂`, `ε`, `T`, `f_ε` — see the module docstring. The
dependencies, and the step that creates each (audit item (A1)): `2^{(σ+2)/2}` from
`lem:P07-peetre` at exponent `σ+1` together with the one factor `√2` of `lem:P07-moving`;
`C_W` from `ass:P07-W`; `√d + m` from `lem:P07-Phi`; and `Θ⁰` from `ass:P07-f0`(F0b). -/
noncomputable def Cstar (σ C_W : ℝ) (d m : ℕ) (Theta0 : ℝ) : ℝ :=
  2 ^ ((σ + 2) / 2) * C_W * (Real.sqrt d + m) * Theta0

/-- `0 ≤ C_⋆`. Regime: `0 ≤ C_W`, `0 ≤ Θ⁰`; every `σ, d, m`. -/
theorem Cstar_nonneg {σ C_W : ℝ} {m : ℕ} {Theta0 : ℝ} (hC_W : 0 ≤ C_W) (hTheta0 : 0 ≤ Theta0) :
    0 ≤ Cstar σ C_W d m Theta0 := by
  rw [Cstar]
  have h2 : (0 : ℝ) ≤ 2 ^ ((σ + 2) / 2) := Real.rpow_nonneg (by norm_num) _
  have hd : (0 : ℝ) ≤ Real.sqrt d + m :=
    add_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg m)
  positivity

/-- `2^{(σ+1)/2} · √2 = 2^{(σ+2)/2}` — the arithmetic behind `eq:P07-step2`'s last line, i.e.
`lem:P07-split`'s constant times `lem:P07-field-density`'s. -/
theorem rpow_two_succ_mul_sqrt_two (σ : ℝ) :
    (2 : ℝ) ^ ((σ + 1) / 2) * Real.sqrt 2 = 2 ^ ((σ + 2) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-! ## Step 2 — `eq:P07-step2`, the pointwise majorization -/

set_option linter.unusedVariables false in
/-- **Step 2, `eq:P07-step2`.** The pointwise majorization, for **every** `k` (including `k = 0`,
where the left side vanishes because `Ê = -ikŴρ̂`):

`W_{σ+1}(k,η)·‖Ê(k)‖·‖Φ(ξ)‖ ≤ 2^{(σ+2)/2} C_W ⟨t⟩ · (W_σ(k,tk)‖ρ̂(k)‖) · (W_{σ+1}(0,ξ)‖Φ(ξ)‖)`,
with `ξ = η − t·k`.

Regime: `0 ≤ σ`, `0 ≤ s ≤ 1`, `0 ≤ λ`, `0 < C_W`, `1 ≤ γ_W`, `ass:P07-W`; every `t`, `k`, `η`.
`ht : 0 ≤ t` and `hs0/hs1` are carried because `ass:P07-params` states them; `0 ≤ t` is not
consumed (hence the linter suppression).

The tex's own order: `lem:P07-split` (`sobolevGevreyWeight_split_onLine`) first, then
`lem:P07-field-density` (`symbolB_onLine_mul_field_le`). Every factor in every line is a
nonnegative real, so multiplying the two bounds together is legitimate, and
`2^{(σ+1)/2}·2^{1/2} = 2^{(σ+2)/2}`. -/
theorem weight_mul_norm_background_le {σ s lam C_W γW : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (σ + 1) lam s k η
        * (‖fieldSymbol W ρ k‖ * ‖Φ (η - t • latticeToEuclidean k)‖)
      ≤ 2 ^ ((σ + 2) / 2) * C_W * Real.sqrt (1 + t ^ 2)
          * (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖)
          * (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) (η - t • latticeToEuclidean k)
              * ‖Φ (η - t • latticeToEuclidean k)‖) := by
  set ξ : EuclideanSpace ℝ (Fin d) := η - t • latticeToEuclidean k with hξdef
  set A : ℝ := sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) with hAdef
  set R : ℝ := sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) ξ with hRdef
  have hAnn : 0 ≤ A := sobolevGevreyWeight_nonneg _ _ _ _ _
  have hRnn : 0 ≤ R := sobolevGevreyWeight_nonneg _ _ _ _ _
  have hPhi : 0 ≤ ‖Φ ξ‖ := norm_nonneg _
  have hrho : 0 ≤ ‖ρ k‖ := norm_nonneg _
  have hjbr : 0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  have h2 : (0 : ℝ) ≤ 2 ^ ((σ + 1) / 2) := Real.rpow_nonneg (by norm_num) _
  by_cases hk : k = 0
  · -- `k = 0`: `Ê(0) = 0`, so the left side vanishes and the right side is nonnegative
    subst hk
    rw [norm_fieldSymbol, latticeNorm_zero, zero_mul, zero_mul, zero_mul, mul_zero]
    have : (0 : ℝ) ≤ 2 ^ ((σ + 2) / 2) := Real.rpow_nonneg (by norm_num) _
    positivity
  · -- `lem:P07-split`, then `lem:P07-field-density`
    have hsplit : sobolevGevreyWeight (σ + 1) lam s k η
        ≤ 2 ^ ((σ + 1) / 2) * sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k)
            * R := sobolevGevreyWeight_split_onLine hσ hs0 hs1 hlam t k η
    have hfd : sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k)
          * ‖fieldSymbol W ρ k‖
        ≤ Real.sqrt 2 * C_W * Real.sqrt (1 + t ^ 2) * (A * ‖ρ k‖) :=
      symbolB_onLine_mul_field_le hσ hlam hC_W hγW t ht hk W ρ (hW k hk)
    have hEnn : 0 ≤ ‖fieldSymbol W ρ k‖ := norm_nonneg _
    calc sobolevGevreyWeight (σ + 1) lam s k η * (‖fieldSymbol W ρ k‖ * ‖Φ ξ‖)
        ≤ (2 ^ ((σ + 1) / 2) * sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k) * R)
            * (‖fieldSymbol W ρ k‖ * ‖Φ ξ‖) :=
          mul_le_mul_of_nonneg_right hsplit (mul_nonneg hEnn hPhi)
      _ = 2 ^ ((σ + 1) / 2)
            * (sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k)
                * ‖fieldSymbol W ρ k‖) * (R * ‖Φ ξ‖) := by ring
      _ ≤ 2 ^ ((σ + 1) / 2) * (Real.sqrt 2 * C_W * Real.sqrt (1 + t ^ 2) * (A * ‖ρ k‖))
            * (R * ‖Φ ξ‖) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfd h2) ?_
          exact mul_nonneg hRnn hPhi
      _ = (2 ^ ((σ + 1) / 2) * Real.sqrt 2) * C_W * Real.sqrt (1 + t ^ 2) * (A * ‖ρ k‖)
            * (R * ‖Φ ξ‖) := by ring
      _ = 2 ^ ((σ + 2) / 2) * C_W * Real.sqrt (1 + t ^ 2) * (A * ‖ρ k‖) * (R * ‖Φ ξ‖) := by
          rw [rpow_two_succ_mul_sqrt_two]

/-! ## Step 3 — `eq:P07-shear`, translation invariance of the velocity integral -/

/-- **Step 3, `eq:P07-shear`.** For each fixed `k`, `η ↦ η − t·k` is a translation of `ℝ^d` and
Lebesgue measure is translation invariant, so

`∫ w_t(η − t·k)² dη = ∫ w_t(ξ)² dξ = Θ_α(t)²`,

**a quantity independent of `k`**. Regime: every `σ, λ, s, t, k, Φ`; no integrability hypothesis
(the identity is between `ℝ≥0∞`-valued Lebesgue integrals). This is the step correction (C4)
insists on, and the only reason `‖Aρ_ε(t)‖_{ℓ²_k}` appears in the conclusion at all. -/
theorem lintegral_velocity_shift_eq_thetaAlphaSq (σ lam s : ℝ) (c : EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) (η - c)
          * ‖Φ (η - c)‖) ^ 2))
      = thetaAlphaSq σ lam s Φ := by
  have hshift : (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) (η - c)
          * ‖Φ (η - c)‖) ^ 2))
      = ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) ξ * ‖Φ ξ‖) ^ 2) :=
    lintegral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal ((sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) ξ * ‖Φ ξ‖) ^ 2)) c
  rw [hshift, thetaAlphaSq]
  refine lintegral_congr fun ξ => ?_
  rw [mul_pow]

/-! ## Item 17 — Steps 2–3 assembled -/

set_option linter.unusedVariables false in
/-- **Steps 2–3, `ℝ≥0∞` layer.** The weighted coefficient functional of the background forcing is
bounded by `(C_⋆⟨t⟩‖Aρ_ε(t)‖_{ℓ²_k})²`:

`𝓜(W^B, a) ≤ ofReal((C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k})²)`.

Regime: the hypothesis block of the module docstring, plus `ass:P07-W`, plus
`hρ : ‖Aρ_ε(t)‖_{ℓ²_k} < ∞` (the summability half of `ass:P07-R`, needed because `streamNormA` is
a `tsum` and hence junk `0` on a non-summable family), plus `hΘ`, which is
`eq:P07-Theta-alpha`'s `Θ_α(t) ≤ (√d+m)Θ⁰` **stated on the `ℝ≥0∞` layer** so that finiteness of
`Θ_α` is carried rather than silently assumed, plus `ha`, which is `eq:P07-identity-mod`.

This is the honest layer: `weightedCoeffSq_background_le` (item 17 proper) and
`background_memLp` (item 18) both read off it, and item 18 needs the `≠ ⊤` that a
`Real.sqrt (…).toReal` statement would have thrown away. -/
theorem weightedCoeffSq_background_le_ofReal {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
    (hσ : 0 ≤ σ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 < lam) (hlam_le : lam ≤ lam1)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (Theta0 : ℝ)
    (hTheta0 : 0 ≤ Theta0)
    (hΘ : thetaAlphaSq σ lam s Φ
      ≤ ENNReal.ofReal (((Real.sqrt d + m) * Theta0) ^ 2))
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (a : CoeffIndex d d → ℂ)
    (ha : ∀ᵐ p ∂(coeffMeasure d d), ‖a p‖
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖) :
    weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a
      ≤ ENNReal.ofReal
          ((Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ) ^ 2) := by
  classical
  set K : ℝ := 2 ^ ((σ + 2) / 2) * C_W * Real.sqrt (1 + t ^ 2) with hKdef
  set T : ℝ := (Real.sqrt d + m) * Theta0 with hTdef
  set c : (Fin d → ℤ) → ℝ :=
    fun k => sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖ with hcdef
  have hcnn : ∀ k, 0 ≤ c k := fun k =>
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  have hKnn : 0 ≤ K := by
    rw [hKdef]
    have h2 : (0 : ℝ) ≤ 2 ^ ((σ + 2) / 2) := Real.rpow_nonneg (by norm_num) _
    have : (0 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
    positivity
  have hTnn : 0 ≤ T := by
    rw [hTdef]
    exact mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg m)) hTheta0
  -- unfold the weighted functional as a lattice sum of velocity integrals
  rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k η => sobolevGevreyWeight_nonneg (σ + 1) lam s k η) a]
  -- termwise: the velocity integral at fixed `k`
  have hterm : ∀ k : Fin d → ℤ,
      (∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η ^ 2 * ‖a (k, η)‖ ^ 2))
        ≤ ENNReal.ofReal ((K * c k) ^ 2) * thetaAlphaSq σ lam s Φ := by
    intro k
    have hslice := ae_slice_of_ae_coeffMeasure ha k
    have hmono : (∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η ^ 2 * ‖a (k, η)‖ ^ 2))
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ((K * c k) ^ 2
              * (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ)
                    (η - t • latticeToEuclidean k)
                  * ‖Φ (η - t • latticeToEuclidean k)‖) ^ 2) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hslice] with η hη
      refine ENNReal.ofReal_le_ofReal ?_
      have hWnn : 0 ≤ sobolevGevreyWeight (σ + 1) lam s k η :=
        sobolevGevreyWeight_nonneg _ _ _ _ _
      have hstep1 : sobolevGevreyWeight (σ + 1) lam s k η * ‖a (k, η)‖
          ≤ sobolevGevreyWeight (σ + 1) lam s k η
              * (‖fieldSymbol W ρ k‖ * ‖Φ (η - t • latticeToEuclidean k)‖) :=
        mul_le_mul_of_nonneg_left hη hWnn
      have hstep2 := weight_mul_norm_background_le hσ hs0.le hs1 hlam.le hC_W hγW t ht W ρ hW Φ k η
      have hchain : sobolevGevreyWeight (σ + 1) lam s k η * ‖a (k, η)‖
          ≤ K * c k
              * (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ)
                    (η - t • latticeToEuclidean k)
                  * ‖Φ (η - t • latticeToEuclidean k)‖) := by
        refine hstep1.trans (hstep2.trans (le_of_eq ?_))
        rw [hKdef, hcdef]
      have hlhs_nonneg : 0 ≤ sobolevGevreyWeight (σ + 1) lam s k η * ‖a (k, η)‖ :=
        mul_nonneg hWnn (norm_nonneg _)
      calc sobolevGevreyWeight (σ + 1) lam s k η ^ 2 * ‖a (k, η)‖ ^ 2
          = (sobolevGevreyWeight (σ + 1) lam s k η * ‖a (k, η)‖) ^ 2 := by ring
        _ ≤ (K * c k
              * (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ)
                    (η - t • latticeToEuclidean k)
                  * ‖Φ (η - t • latticeToEuclidean k)‖)) ^ 2 := by
              nlinarith [hlhs_nonneg, hchain]
        _ = (K * c k) ^ 2
              * (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ)
                    (η - t • latticeToEuclidean k)
                  * ‖Φ (η - t • latticeToEuclidean k)‖) ^ 2 := by ring
    refine hmono.trans (le_of_eq ?_)
    have hconst : ∀ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((K * c k) ^ 2
            * (sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) (η - t • latticeToEuclidean k)
                * ‖Φ (η - t • latticeToEuclidean k)‖) ^ 2)
          = ENNReal.ofReal ((K * c k) ^ 2)
              * ENNReal.ofReal ((sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ)
                    (η - t • latticeToEuclidean k)
                  * ‖Φ (η - t • latticeToEuclidean k)‖) ^ 2) := fun η =>
      ENNReal.ofReal_mul (sq_nonneg _)
    rw [lintegral_congr hconst,
      lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top),
      lintegral_velocity_shift_eq_thetaAlphaSq σ lam s (t • latticeToEuclidean k) Φ]
  -- sum the termwise bounds and identify the constant
  have hsumsq : Summable fun k : Fin d → ℤ => (K * c k) ^ 2 := by
    have : (fun k : Fin d → ℤ => (K * c k) ^ 2) = fun k => K ^ 2 * c k ^ 2 := by
      funext k; ring
    rw [this]
    exact hρ.mul_left (K ^ 2)
  have htsum : (∑' k : Fin d → ℤ, ENNReal.ofReal ((K * c k) ^ 2))
      = ENNReal.ofReal (K ^ 2 * streamNormA σ lam s t ρ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) hsumsq]
    congr 1
    have hsq : streamNormA σ lam s t ρ ^ 2 = ∑' k : Fin d → ℤ, c k ^ 2 := by
      rw [streamNormA, Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)]
    rw [hsq, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  calc (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η ^ 2 * ‖a (k, η)‖ ^ 2))
      ≤ ∑' k : Fin d → ℤ, ENNReal.ofReal ((K * c k) ^ 2) * thetaAlphaSq σ lam s Φ :=
        ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' k : Fin d → ℤ, ENNReal.ofReal ((K * c k) ^ 2) * ENNReal.ofReal (T ^ 2) :=
        ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl hΘ
    _ = (∑' k : Fin d → ℤ, ENNReal.ofReal ((K * c k) ^ 2)) * ENNReal.ofReal (T ^ 2) :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (K ^ 2 * streamNormA σ lam s t ρ ^ 2) * ENNReal.ofReal (T ^ 2) := by
        rw [htsum]
    _ = ENNReal.ofReal (K ^ 2 * streamNormA σ lam s t ρ ^ 2 * T ^ 2) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal
          ((Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ) ^ 2) := by
        congr 1
        rw [Cstar, hKdef, hTdef]
        ring

/-- **Item 17 — `eq:P07-step3` / `eq:P07-Psi-norm`.** Steps 2–3 of `prop:P07-bg-quantified`:

`‖B v^α G(t)‖_{L²} = √(𝓜(W^B, a)) ≤ C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k}`,

with the constant `eq:P07-Cstar` verbatim.

Regime: the module docstring's hypothesis block; `ass:P07-W`; `hρ` (the `ℓ²_k` half of
`ass:P07-R`); `hΘ` (`eq:P07-Theta-alpha` on the `ℝ≥0∞` layer); `ha` (`eq:P07-identity-mod`). The
real-valued form follows from `weightedCoeffSq_background_le_ofReal` by
`ENNReal.toReal_le_of_le_ofReal` and monotonicity of `√`. -/
theorem weightedCoeffSq_background_le {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
    (hσ : 0 ≤ σ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 < lam) (hlam_le : lam ≤ lam1)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (Theta0 : ℝ)
    (hTheta0 : 0 ≤ Theta0)
    (hΘ : thetaAlphaSq σ lam s Φ ≤ ENNReal.ofReal (((Real.sqrt d + m) * Theta0) ^ 2))
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (a : CoeffIndex d d → ℂ)
    (ha : ∀ᵐ p ∂(coeffMeasure d d), ‖a p‖
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖) :
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a).toReal
      ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ := by
  have hRnn : 0 ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ :=
    mul_nonneg (mul_nonneg (Cstar_nonneg hC_W.le hTheta0) (Real.sqrt_nonneg _))
      (streamNormA_nonneg _ _ _ _ _)
  have hbound := weightedCoeffSq_background_le_ofReal hσ hs0 hs1 hlam hlam_le hC_W hγW t ht
    W ρ hW Φ Theta0 hTheta0 hΘ hρ a ha
  have htoReal : (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a).toReal
      ≤ (Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  calc Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a).toReal
      ≤ Real.sqrt
          ((Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ) ^ 2) :=
        Real.sqrt_le_sqrt htoReal
    _ = Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ :=
        Real.sqrt_sq hRnn

/-! ## Item 18 — `∈ L²` is a conclusion, not a hypothesis -/

/-- **Item 18 — the `B v^α(F_ε·∇f⁰) ∈ L²` clause of `prop:P07-bg-quantified`.**

`\formal` item 5's ordering warning: `∈ L²` is *proved from* item 17, and Plancherel is not
invoked until `Estimate/Pairing.lean`. Nothing here opens with Plancherel.

Regime: item 17's hypotheses, plus `AEStronglyMeasurable a` (the tex's Step 1 "`Ψ` is measurable
on `ℤ^d × ℝ^d`"). The mechanism is `1 ≤ W^B` (`one_le_sobolevGevreyWeight`, needing `0 ≤ σ+1`
and `0 ≤ λ`), so the unweighted functional is below the weighted one, which item 17's `ℝ≥0∞` layer
shows to be finite. -/
theorem background_memLp {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
    (hσ : 0 ≤ σ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 < lam) (hlam_le : lam ≤ lam1)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (Theta0 : ℝ)
    (hTheta0 : 0 ≤ Theta0)
    (hΘ : thetaAlphaSq σ lam s Φ ≤ ENNReal.ofReal (((Real.sqrt d + m) * Theta0) ^ 2))
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (a : CoeffIndex d d → ℂ) (hmeas : AEStronglyMeasurable a (coeffMeasure d d))
    (ha : ∀ᵐ p ∂(coeffMeasure d d), ‖a p‖
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖) :
    MemLp a 2 (coeffMeasure d d) := by
  have hbound := weightedCoeffSq_background_le_ofReal hσ hs0 hs1 hlam hlam_le hC_W hγW t ht
    W ρ hW Φ Theta0 hTheta0 hΘ hρ a ha
  have hne : weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  refine memLp_coeffMeasure_of_tsum_lintegral_lt_top hmeas ?_
  refine ne_top_of_le_ne_top hne ?_
  rw [weightedCoeffSq]
  refine ENNReal.tsum_le_tsum fun k => lintegral_mono fun η => ?_
  have h1 : (1 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s k η :=
    one_le_sobolevGevreyWeight (by linarith) hlam.le s k η
  have h1e : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) :=
    ENNReal.one_le_ofReal.mpr h1
  have h1sq : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) ^ 2 := by
    calc (1 : ℝ≥0∞) = 1 ^ 2 := by norm_num
      _ ≤ ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) ^ 2 := by gcongr
  exact le_mul_of_one_le_left zero_le h1sq

end LandauDamping.Background
