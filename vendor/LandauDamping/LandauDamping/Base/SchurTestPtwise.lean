import Mathlib
import LandauDamping.Base.SchurTestENN

/-!
# The Schur test at a **fixed output time**: row mass × pointwise-in-time column mass

`SchurTest.lintegral_TKbarE_sq_le` is the `L²`-in-time Schur test: it bounds the *time-integrated*
energy `∫⁻ (TKbarE K G)² dν` by `A·B·∫⁻ G² dν`, where `A` bounds the row mass
`∑'_ℓ ∫⁻_τ K(t,τ,k,ℓ)dτ` and `B` bounds the **`t`-integrated** column mass
`∑'_k ∫⁻_t K(t,τ,k,ℓ)dt` (`SchurTest.ColBound`).

This module states the *other* Schur test, the one a **pointwise-in-time** estimate needs:
at one fixed output time `t`,

    ∑'_k (TKbarE K G (t,k))² ≤ A · B_pt · ∫⁻ G² dν ,

with the second factor now the **column mass at that same fixed `t`, with no time integration**,

    colSumPt K t τ ℓ = ∑'_k K(t,τ,k,ℓ) .

The two column quantities are different suprema of the same kernel and neither implies the other
(`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`).  This is the abstract half of BMM
(arXiv:1311.2870) `lem:Ptwise`'s reaction estimate (lines 1843-1850): Cauchy-Schwarz in `(τ,ℓ)`
against the row mass, then Tonelli in `k`, then the pointwise column mass; the source's own
`lem:ptwiseTimeResponse` is the concrete input for the second factor.

## Why this lives under `Base/`

Same reason as `SchurTest.lean` and `SchurTestENN.lean`: nothing here mentions a Landau-damping
object, so this module is a **promotion candidate for `AnalysisBase`** and must stay free of
domain-specific content.

## Interval and regime

Everything is unconditional on `[0,∞]`: no integrability, finiteness or positivity side conditions
beyond joint measurability of the kernel and measurability of the density.  The output time `t` is
arbitrary and fixed throughout; the source-time variable `τ` still runs over `[0,∞)`, which is where
both `TKbarE` and `rowSum` integrate it.

## Main definitions

* `SchurTest.colSumPt` — `∑'_k K(t,τ,k,ℓ)`, the column mass at a fixed output time.
* `SchurTest.ColBoundPt` — the corresponding hypothesis predicate, at a fixed `t`.

## Main theorems

* `SchurTest.TKbarE_sq_le` — MR-B (`TKbar_sq_le`) at an `ℝ≥0∞`-valued density.
* `SchurTest.tsum_TKbarE_sq_le` — the fixed-time Schur test.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace SchurTest

variable {d : ℕ}

/-! ## The pointwise-in-time column mass -/

/-- **The column mass at a fixed output time** `∑'_k K(t,τ,k,ℓ)` — BMM's
`sup_{τ ≤ t} sup_ℓ ∑_k K̄_{k,ℓ}(t,τ)` integrand (`lem:ptwiseTimeResponse`).  Unlike
`SchurTest.colSum` there is **no** `t`-integration: this is the mass of one time slice. -/
noncomputable def colSumPt (K : ℝ → ℝ → Lat d → Lat d → ℝ) (t τ : ℝ) (ℓ : Lat d) : ℝ≥0∞ :=
  ∑' k : Lat d, kernelE K t τ k ℓ

/-- The hypothesis predicate `∀ τ ℓ, colSumPt K t τ ℓ ≤ ENNReal.ofReal B` **at a fixed output
time** `t`.  The bound `B` is allowed to depend on `t` (in the Landau-damping application it grows
like `⟨t⟩`, which is the source of `lem:Ptwise`'s linear-in-`t` loss); it must not depend on `τ`
or `ℓ`. -/
def ColBoundPt (K : ℝ → ℝ → Lat d → Lat d → ℝ) (t B : ℝ) : Prop :=
  ∀ τ ℓ, colSumPt K t τ ℓ ≤ ENNReal.ofReal B

/-! ## MR-B at an `ℝ≥0∞`-valued density -/

/-- **MR-B (`TKbar_sq_le`) at an `ℝ≥0∞`-valued density.**  Under the row bound
`rowSum K t k ≤ ENNReal.ofReal A`,

    (TKbarE K G (t,k))² ≤ ENNReal.ofReal A · ∑'_ℓ ∫⁻_τ K(t,τ,k,ℓ)·G(τ,ℓ)² dτ .

The proof is `TKbar_sq_le`'s, verbatim with `(‖h q‖₊ : ℝ≥0∞)` replaced by `G q`: that proof never
uses finiteness of the density, only its measurability.  Stating it directly here (rather than
truncating `G` and passing to the limit, as `lintegral_TKbarE_sq_le` does) keeps the fixed-time
statement free of the monotone-convergence bookkeeping. -/
theorem TKbarE_sq_le {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {G : X d → ℝ≥0∞} (hG : Measurable G) {A : ℝ} (t : ℝ) (k : Lat d)
    (hrow : rowSum K t k ≤ ENNReal.ofReal A) :
    TKbarE K G (t, k) ^ 2
      ≤ ENNReal.ofReal A
        * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2 := by
  have hφ : Measurable (fun q : X d => (((t, k) : X d), q)) := measurable_prodMk_left
  have hKq : Measurable (fun q : X d => K t q.1 k q.2) := hK.comp hφ
  have hkE : Measurable (fun q : X d => kernelE K t q.1 k q.2) :=
    ENNReal.measurable_ofReal.comp hKq
  have hGfg : Measurable (fun q : X d => kernelE K t q.1 k q.2 * G q) := hkE.mul hG
  have hGh2 : Measurable (fun q : X d => kernelE K t q.1 k q.2 * G q ^ 2) :=
    hkE.mul (hG.pow_const 2)
  have hww : ∀ x : ℝ≥0∞, x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 from by norm_num, ENNReal.rpow_one]
  have hsq : ∀ x : ℝ≥0∞, (x ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 from by norm_num, ENNReal.rpow_one]
  have hsqn : ∀ x : ℝ≥0∞, (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
    intro x
    rw [pow_two, hww]
  have hpq : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  set f : X d → ℝ≥0∞ := fun q => (kernelE K t q.1 k q.2) ^ ((1 : ℝ) / 2) with hf_def
  set g : X d → ℝ≥0∞ := fun q => (kernelE K t q.1 k q.2) ^ ((1 : ℝ) / 2) * G q with hg_def
  have hf_meas : Measurable f := by
    rw [hf_def]; exact ENNReal.continuous_rpow_const.measurable.comp hkE
  have hg_meas : Measurable g := by
    rw [hg_def]; exact (ENNReal.continuous_rpow_const.measurable.comp hkE).mul hG
  have hol :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (ν d) hpq hf_meas.aemeasurable hg_meas.aemeasurable
  have eTK : TKbarE K G (t, k) = ∫⁻ q, kernelE K t q.1 k q.2 * G q ∂(ν d) := by
    unfold TKbarE
    exact tsum_setLIntegral_eq_lintegral_nu (d := d)
      (G := fun q => kernelE K t q.1 k q.2 * G q) hGfg
  have eRow : rowSum K t k = ∫⁻ q, kernelE K t q.1 k q.2 ∂(ν d) := by
    unfold rowSum
    exact tsum_setLIntegral_eq_lintegral_nu (d := d)
      (G := fun q => kernelE K t q.1 k q.2) hkE
  have eH2 : (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2)
      = ∫⁻ q, kernelE K t q.1 k q.2 * G q ^ 2 ∂(ν d) :=
    tsum_setLIntegral_eq_lintegral_nu (d := d)
      (G := fun q => kernelE K t q.1 k q.2 * G q ^ 2) hGh2
  have cfg_int : ∫⁻ a, (f * g) a ∂(ν d) = ∫⁻ q, kernelE K t q.1 k q.2 * G q ∂(ν d) := by
    refine lintegral_congr fun a => ?_
    simp only [Pi.mul_apply, hf_def, hg_def]
    rw [← mul_assoc, hww]
  have crow_int : ∫⁻ a, f a ^ (2 : ℝ) ∂(ν d) = ∫⁻ q, kernelE K t q.1 k q.2 ∂(ν d) := by
    refine lintegral_congr fun a => ?_
    simp only [hf_def]
    exact hsq _
  have ch2_int : ∫⁻ a, g a ^ (2 : ℝ) ∂(ν d)
      = ∫⁻ q, kernelE K t q.1 k q.2 * G q ^ 2 ∂(ν d) := by
    refine lintegral_congr fun a => ?_
    simp only [hg_def]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
  have key : TKbarE K G (t, k)
      ≤ (rowSum K t k) ^ ((1 : ℝ) / 2)
        * (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
            kernelE K t τ k ℓ * G (τ, ℓ) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [eTK, eRow, eH2]
    calc ∫⁻ q, kernelE K t q.1 k q.2 * G q ∂(ν d)
        = ∫⁻ a, (f * g) a ∂(ν d) := cfg_int.symm
      _ ≤ (∫⁻ a, f a ^ (2 : ℝ) ∂(ν d)) ^ ((1 : ℝ) / 2)
            * (∫⁻ a, g a ^ (2 : ℝ) ∂(ν d)) ^ ((1 : ℝ) / 2) := hol
      _ = (∫⁻ q, kernelE K t q.1 k q.2 ∂(ν d)) ^ ((1 : ℝ) / 2)
            * (∫⁻ q, kernelE K t q.1 k q.2 * G q ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) := by
          rw [crow_int, ch2_int]
  calc TKbarE K G (t, k) ^ 2
      ≤ ((rowSum K t k) ^ ((1 : ℝ) / 2)
          * (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
              kernelE K t τ k ℓ * G (τ, ℓ) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left' key 2
    _ = rowSum K t k
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2 := by
        rw [mul_pow, hsqn, hsqn]
    _ ≤ ENNReal.ofReal A
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2 := by
        gcongr

/-! ## The fixed-time Schur test -/

/-- **The Schur test at a fixed output time.**  With `A` bounding the row mass at that time and
`B` bounding the **pointwise-in-time** column mass `colSumPt K t τ ℓ` (uniformly in `τ` and `ℓ`),

    ∑'_k (TKbarE K G (t,k))² ≤ A·B·∫⁻ G² dν .

This is the `ℓ²_k`-at-fixed-`t` companion of `SchurTest.lintegral_TKbarE_sq_le`: same first factor,
different second one.  Route: `TKbarE_sq_le` per mode `k`; Tonelli (`ENNReal.tsum_comm` and
`lintegral_tsum`) to move the `k`-sum inside, where it becomes `colSumPt`; the column bound; and
the `ν`-bridge `tsum_setLIntegral_eq_lintegral_nu` on `G²`.

Unconditional on `[0,∞]` — in particular `∫⁻ G² dν = ⊤` makes the statement vacuous rather than
false. -/
theorem tsum_TKbarE_sq_le {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {G : X d → ℝ≥0∞} (hG : Measurable G) {A B : ℝ} {t : ℝ}
    (hrow : ∀ k : Lat d, rowSum K t k ≤ ENNReal.ofReal A)
    (hcol : ColBoundPt K t B) :
    (∑' k : Lat d, TKbarE K G (t, k) ^ 2)
      ≤ ENNReal.ofReal A * ENNReal.ofReal B * ∫⁻ p, G p ^ 2 ∂(ν d) := by
  classical
  -- fiberwise measurability in `τ`, for each pair of modes
  have hfib : ∀ (k ℓ : Lat d),
      Measurable (fun τ : ℝ => kernelE K t τ k ℓ * G (τ, ℓ) ^ 2) := by
    intro k ℓ
    have h1 : Measurable (fun τ : ℝ => kernelE K t τ k ℓ) :=
      ENNReal.measurable_ofReal.comp
        (hK.comp (by fun_prop : Measurable fun τ : ℝ => (((t, k), (τ, ℓ)) : X d × X d)))
    exact h1.mul ((hG.comp (by fun_prop : Measurable fun τ : ℝ => ((τ, ℓ) : X d))).pow_const 2)
  have hG2 : Measurable fun p : X d => G p ^ 2 := hG.pow_const 2
  -- Step 1: MR-B mode by mode
  have step1 : (∑' k : Lat d, TKbarE K G (t, k) ^ 2)
      ≤ ∑' k : Lat d, ENNReal.ofReal A
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2 :=
    ENNReal.tsum_le_tsum fun k => TKbarE_sq_le hK hG t k (hrow k)
  -- Step 2: pull out `A`, swap the two sums, and pull the `k`-sum inside the `τ`-integral
  have step2 : (∑' k : Lat d, ∑' ℓ : Lat d,
        ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2)
      = ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), colSumPt K t τ ℓ * G (τ, ℓ) ^ 2 := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun ℓ => ?_
    rw [← lintegral_tsum fun k : Lat d => (hfib k ℓ).aemeasurable]
    refine lintegral_congr fun τ => ?_
    rw [colSumPt, ENNReal.tsum_mul_right]
  -- Step 3: the pointwise column bound, then the `ν`-bridge
  have step3 : (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), colSumPt K t τ ℓ * G (τ, ℓ) ^ 2)
      ≤ ENNReal.ofReal B * ∫⁻ p, G p ^ 2 ∂(ν d) := by
    calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), colSumPt K t τ ℓ * G (τ, ℓ) ^ 2)
        ≤ ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal B * G (τ, ℓ) ^ 2 :=
          ENNReal.tsum_le_tsum fun ℓ =>
            lintegral_mono fun τ => mul_le_mul' (hcol τ ℓ) le_rfl
      _ = ENNReal.ofReal B * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), G (τ, ℓ) ^ 2 := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun ℓ => lintegral_const_mul _ ((hG.comp
            (by fun_prop : Measurable fun τ : ℝ => ((τ, ℓ) : X d))).pow_const 2)
      _ = ENNReal.ofReal B * ∫⁻ p, G p ^ 2 ∂(ν d) :=
          congrArg (ENNReal.ofReal B * ·)
            (tsum_setLIntegral_eq_lintegral_nu (d := d) (G := fun p => G p ^ 2) hG2)
  calc (∑' k : Lat d, TKbarE K G (t, k) ^ 2)
      ≤ ∑' k : Lat d, ENNReal.ofReal A
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2 := step1
    _ = ENNReal.ofReal A * ∑' k : Lat d, ∑' ℓ : Lat d,
          ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * G (τ, ℓ) ^ 2 := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal A
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), colSumPt K t τ ℓ * G (τ, ℓ) ^ 2 := by
        rw [step2]
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal B * ∫⁻ p, G p ^ 2 ∂(ν d)) :=
        mul_le_mul' le_rfl step3
    _ = ENNReal.ofReal A * ENNReal.ofReal B * ∫⁻ p, G p ^ 2 ∂(ν d) := by rw [mul_assoc]

/-! ## The `k`-diagonal specialization -/

/-- At the diagonal kernel the pointwise column mass collapses to the scalar kernel value: only
`k = ℓ` survives, and there is nothing left to integrate. -/
theorem colSumPt_diagKernel (N : ℝ → ℝ → ℝ) (t τ : ℝ) (ℓ : Lat d) :
    colSumPt (diagKernel N) t τ ℓ = ENNReal.ofReal (N t τ) := by
  rw [colSumPt]
  refine tsum_eq_single ℓ ?_ |>.trans ?_
  · intro k hk
    rw [kernelE, diagKernel_eq_zero (N := N) t τ hk, ENNReal.ofReal_zero]
  · rw [kernelE, diagKernel_self]

/-- **The `k`-diagonal Schur test at a fixed output time.**  For a nonnegative jointly measurable
scalar time kernel `N` with `∫⁻_τ N(t,τ)dτ ≤ A` and — this is the pointwise half —
`N(t,τ) ≤ B` for every `τ`,

    ∑'_k (∫⁻_{[0,∞)} N(t,τ)·G(τ,k) dτ)² ≤ ofReal(A·B)·∫⁻ G² dν .

The mode is a spectator and the Schur constant is the scalar one, exactly as in
`lintegral_diagKernel_sq_le`; what changes is that the second factor is now the kernel's **sup in
`τ` at the fixed `t`** rather than its `t`-integral. -/
theorem tsum_diagKernel_sq_le {N : ℝ → ℝ → ℝ}
    (hN : Measurable (Function.uncurry N)) {A B : ℝ} {t : ℝ}
    (hrow : (∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N t τ)) ≤ ENNReal.ofReal A)
    (hcol : ∀ τ : ℝ, ENNReal.ofReal (N t τ) ≤ ENNReal.ofReal B)
    {G : X d → ℝ≥0∞} (hG : Measurable G) :
    (∑' k : Lat d,
        (∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N t τ) * G (τ, k)) ^ 2)
      ≤ ENNReal.ofReal A * ENNReal.ofReal B * ∫⁻ p, G p ^ 2 ∂(ν d) := by
  have hrow' : ∀ k : Lat d, rowSum (d := d) (diagKernel N) t k ≤ ENNReal.ofReal A := fun k => by
    rw [rowSum_diagKernel]; exact hrow
  have hcol' : ColBoundPt (d := d) (diagKernel N) t B := fun τ ℓ => by
    rw [colSumPt_diagKernel]; exact hcol τ
  have h := tsum_TKbarE_sq_le (measurable_diagKernel hN) hG hrow' hcol'
  refine le_trans (le_of_eq (tsum_congr fun k => ?_)) h
  rw [TKbarE_diagKernel]

end SchurTest
