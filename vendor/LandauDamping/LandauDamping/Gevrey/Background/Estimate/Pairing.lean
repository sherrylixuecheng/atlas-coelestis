import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.MixedL2
import LandauDamping.Gevrey.Radius
import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Gevrey.Background.Estimate

/-!
# P07 slice 5, second half — Steps 4–5 of `prop:P07-bg-quantified`, and `cor:P07-P09`

`sec:P07-proof` Steps 4–5 of `IntakeTex/P07_energy_linear_background_pedantic.tex`:
Plancherel (`eq:P07-step4`) and Cauchy–Schwarz in `ℓ²(ℤ^d; L²(ℝ^d))` (`eq:P07-step5`),
assembled into `eq:P07-main`, then `cor:P07-P09` and `rem:P07-realpart`.

* `abs_inner_background_le` — `eq:P07-main`, coefficient side, free parameters.
* `abs_inner_background_le_gevreyNormB` — the same at `LDParameters`, with the two norms spelled
  `gevreyNormB P t Fc` and `streamNormA` matching `Rho_eps`' summand. **This is the item that
  makes P07 composable with `Ener_ε` for P09.**
* `sum_abs_inner_background_le` — `cor:P07-P09`, the sum over `|α| ≤ m` under the **same** `C_⋆`.
* `re_inner_background_le` — `rem:P07-realpart`.

## Ordering: `∈ L²` before Plancherel

`\formal` item 5's warning is obeyed: `background_memLp` (item 18) is proved in
`Background/Estimate.lean` *from* the Steps 2–3 bound, and Plancherel is not invoked until here,
where it consumes that conclusion as the hypothesis that `Ψ` has an `L²` realization. Nothing in
the development opens with Plancherel.

## Cauchy–Schwarz has constant `1` and no side condition

`eq:P07-step5` is `norm_inner_le_norm` in `CoeffL2 d d = L²(count ⊗ volume)`; the measure on
`ℤ^d × ℝ^d` is (counting)⊗(Lebesgue) and `coeffL2_inner_eq_tsum_integral` is the Fubini unpacking
that turns the inner product into the source's `∑_k ∫ dη`.
-/

namespace LandauDamping.Background

open CylinderFourier MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## `ass:P07-R`'s two `L²` realizations -/

/-- The weighted coefficient field `W^B · a`, whose `L²` membership is `def:P07-mult-domain`'s
"`B(∇)h` is defined". Regime: every `σ, λ, s, a`. -/
noncomputable def weightedField (σ lam s : ℝ) (a : CoeffIndex d d → ℂ) :
    CoeffIndex d d → ℂ :=
  fun p => ((sobolevGevreyWeight (σ + 1) lam s p.1 p.2 : ℝ) : ℂ) * a p

/-- `𝓜(W^B, a) = ‖W^B·a‖²_{L²(coeffMeasure)}`, the base's crux identity specialized to the
Gevrey weight. Regime: `AEStronglyMeasurable a`. -/
theorem weightedCoeffSq_eq_eLpNorm_weightedField_sq (σ lam s : ℝ) {a : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d)) :
    weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a
      = eLpNorm (weightedField σ lam s a) 2 (coeffMeasure d d) ^ 2 :=
  weightedCoeffSq_eq_eLpNorm_sq (measurable_sobolevGevreyWeight (σ + 1) lam s)
    (fun k η => sobolevGevreyWeight_nonneg (σ + 1) lam s k η) ha

/-- `√(𝓜(W^B, a).toReal) = (‖W^B·a‖_{L²}).toReal`: the real-valued Gevrey norm is the `L²` norm
of the weighted field. Regime: `AEStronglyMeasurable a`. -/
theorem sqrt_weightedCoeffSq_toReal_eq (σ lam s : ℝ) {a : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d)) :
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a).toReal
      = (eLpNorm (weightedField σ lam s a) 2 (coeffMeasure d d)).toReal := by
  rw [weightedCoeffSq_eq_eLpNorm_weightedField_sq σ lam s ha, ENNReal.toReal_pow,
    Real.sqrt_sq ENNReal.toReal_nonneg]

/-- The weighted field is a.e.-strongly measurable whenever the coefficient field is. -/
theorem aestronglyMeasurable_weightedField (σ lam s : ℝ) {a : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d)) :
    AEStronglyMeasurable (weightedField σ lam s a) (coeffMeasure d d) := by
  refine AEStronglyMeasurable.mul ?_ ha
  refine (Measurable.aestronglyMeasurable ?_)
  exact (measurable_weight_uncurry
    (measurable_sobolevGevreyWeight (σ + 1) lam s)).complex_ofReal

/-! ## Item 19 — `eq:P07-main`, `eq:P07-step4`, `eq:P07-step5` -/

/-- **Item 19 — `prop:P07-bg-quantified` (`eq:P07-main`), coefficient side.**

`|⟪B v^α f_ε(t), B v^α G(t)⟫| ≤ C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k} ‖B v^α f_ε(t)‖_{L²}`,

with the pairing written as the source's absolutely convergent sum–integral
`∑_k ∫ conj(W^B F) · (W^B a) dη` (`eq:P07-step4`) and the constant `eq:P07-Cstar` verbatim.

Regime: the hypothesis block of `Background/Estimate.lean` (`0 ≤ σ`, `0 < s ≤ 1`, `0 < λ ≤ λ₁`,
`0 ≤ t`); `ass:P07-W` (`0 < C_W`, `1 ≤ γ_W`, the mode bound); `hρ`, the `ℓ²_k` finiteness of
`ass:P07-R`; `hΘ`, `eq:P07-Theta-alpha` on the `ℝ≥0∞` layer; `ha`, `eq:P07-identity-mod`; and
`hFc`, which is the `‖B v^α f_ε(t)‖_{L²} < ∞` half of **`ass:P07-R`** — literally
`def:P07-mult-domain`'s "`B v^α f_ε(t)` is defined".

Proof: Step 4 is `coeffL2_inner_eq_tsum_integral`, Step 5 is `norm_inner_le_norm` in
`CoeffL2 d d` (constant `1`, no side condition), and the `Ψ`-factor is
`weightedCoeffSq_background_le` (item 17). Item 18 (`background_memLp`) is what makes the `Ψ`
side of the pairing an `L²` element at all. -/
theorem abs_inner_background_le {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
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
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
    (Fc : CoeffIndex d d → ℂ) (hFcmeas : AEStronglyMeasurable Fc (coeffMeasure d d))
    (hFc : MemLp (weightedField σ lam s Fc) 2 (coeffMeasure d d)) :
    ‖∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (weightedField σ lam s Fc (k, η)) * weightedField σ lam s a (k, η)‖
      ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ
          * Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) Fc).toReal := by
  classical
  -- the `Ψ`-side is in `L²`, by item 18's mechanism applied to the weighted field
  have hbound := weightedCoeffSq_background_le_ofReal hσ hs0 hs1 hlam hlam_le hC_W hγW t ht
    W ρ hW Φ Theta0 hTheta0 hΘ hρ a ha
  have hne : weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hΨmem : MemLp (weightedField σ lam s a) 2 (coeffMeasure d d) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0), lt_top_iff_ne_top]
    intro htop
    rw [weightedCoeffSq_eq_eLpNorm_weightedField_sq σ lam s hmeas, htop] at hne
    simp at hne
  -- the two `L²` elements
  set FL : CoeffL2 d d := hFc.toLp (weightedField σ lam s Fc) with hFLdef
  set ΨL : CoeffL2 d d := hΨmem.toLp (weightedField σ lam s a) with hΨLdef
  have hFLcoe : (FL : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d] weightedField σ lam s Fc :=
    hFc.coeFn_toLp
  have hΨLcoe : (ΨL : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d] weightedField σ lam s a :=
    hΨmem.coeFn_toLp
  -- Step 4: Plancherel/Fubini unpacking of the inner product
  have hinner := coeffL2_inner_eq_tsum_integral FL ΨL
  have hsum : (∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) ((FL : CoeffIndex d d → ℂ) (k, η)) * (ΨL : CoeffIndex d d → ℂ) (k, η))
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (weightedField σ lam s Fc (k, η)) * weightedField σ lam s a (k, η) := by
    refine tsum_congr fun k => integral_congr_ae ?_
    filter_upwards [ae_slice_of_ae_coeffMeasure hFLcoe k, ae_slice_of_ae_coeffMeasure hΨLcoe k]
      with η h1 h2
    rw [h1, h2]
  -- Step 5: Cauchy–Schwarz, constant `1`
  have hcs : ‖(inner ℂ FL ΨL : ℂ)‖ ≤ ‖FL‖ * ‖ΨL‖ := norm_inner_le_norm FL ΨL
  -- identify the two norms
  have hFLnorm : ‖FL‖
      = Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) Fc).toReal := by
    rw [hFLdef, Lp.norm_toLp _ hFc, sqrt_weightedCoeffSq_toReal_eq σ lam s hFcmeas]
  have hΨLnorm : ‖ΨL‖
      = Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) a).toReal := by
    rw [hΨLdef, Lp.norm_toLp _ hΨmem, sqrt_weightedCoeffSq_toReal_eq σ lam s hmeas]
  have hΨLle : ‖ΨL‖ ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ := by
    rw [hΨLnorm]
    exact weightedCoeffSq_background_le hσ hs0 hs1 hlam hlam_le hC_W hγW t ht W ρ hW Φ
      Theta0 hTheta0 hΘ hρ a ha
  rw [← hsum, ← hinner]
  calc ‖(inner ℂ FL ΨL : ℂ)‖ ≤ ‖FL‖ * ‖ΨL‖ := hcs
    _ ≤ ‖FL‖ * (Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ) :=
        mul_le_mul_of_nonneg_left hΨLle (norm_nonneg _)
    _ = Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ
          * Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) Fc).toReal := by
        rw [hFLnorm]; ring


/-! ## Item 22 — `cor:P07-P09` -/

/-- **Item 22 — `cor:P07-P09`, the form P09 consumes.** Summing `eq:P07-main` over the finitely
many `|α| ≤ m` under the **same** `C_⋆`:

`∑_{|α|≤m} |⟪B v^α f_ε(t), B v^α G(t)⟫| ≤ C_⋆ ⟨t⟩ ‖Aρ_ε(t)‖_{ℓ²_k} ∑_{|α|≤m} ‖B v^α f_ε(t)‖_{L²}`.

Regime: item 19's hypotheses, **holding for every `α ∈ multiIndexLeDeg d m`** — the per-`α` data
are the families `a`, `Fc`, `Φ` and the bundled hypothesis `hα`. `C_⋆` is `α`-free (it is a `def`
in `(σ, C_W, d, m, Θ⁰)` only), which is exactly what lets it come out of the sum; that is
`rem:P07-quantifiers`' point and audit item (A2). -/
theorem sum_abs_inner_background_le {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
    (hσ : 0 ≤ σ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : 0 < lam) (hlam_le : lam ≤ lam1)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Theta0 : ℝ) (hTheta0 : 0 ≤ Theta0)
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (Φ : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d))
    (a Fc : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hα : ∀ α ∈ MultiIndex.multiIndexLeDeg d m,
      thetaAlphaSq σ lam s (Φ α) ≤ ENNReal.ofReal (((Real.sqrt d + m) * Theta0) ^ 2)
        ∧ AEStronglyMeasurable (a α) (coeffMeasure d d)
        ∧ (∀ᵐ p ∂(coeffMeasure d d), ‖a α p‖
            ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ α (p.2 - t • latticeToEuclidean p.1)‖)
        ∧ AEStronglyMeasurable (Fc α) (coeffMeasure d d)
        ∧ MemLp (weightedField σ lam s (Fc α)) 2 (coeffMeasure d d)) :
    (∑ α ∈ MultiIndex.multiIndexLeDeg d m,
        ‖∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (weightedField σ lam s (Fc α) (k, η))
            * weightedField σ lam s (a α) (k, η)‖)
      ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ
          * ∑ α ∈ MultiIndex.multiIndexLeDeg d m,
              Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) (Fc α)).toReal := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α hmem => ?_
  obtain ⟨hΘ, hmeas, hae, hFcmeas, hFc⟩ := hα α hmem
  exact abs_inner_background_le hσ hs0 hs1 hlam hlam_le hC_W hγW t ht W ρ hW (Φ α) Theta0
    hTheta0 hΘ hρ (a α) hmeas hae (Fc α) hFcmeas hFc

/-! ## Item 20 — the `LDParameters` form, composable with `Ener_ε` -/

/-- `A(t; k, kt) = W_{σ,λ(t),s}(k, t·k)`: `Rho_eps`' streaming symbol **is** the base's mixed
Sobolev–Gevrey weight on the free-transport line. Regime: every `P`, `t`, `k`. -/
theorem streamSymbolA_eq_sobolevGevreyWeight (P : LDParameters d) (t : ℝ) (k : Fin d → ℤ) :
    streamSymbolA P t k
      = sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k) := by
  rw [streamSymbolA, symbolA, sobolevGevreyWeight]
  ring

/-- **Item 20 — `prop:P07-bg-quantified` at `LDParameters`.** Item 19 specialized at
`σ := P.sigma`, `λ := λ(t)`, `λ₁ := P.lam1`, `s := P.s`, `m := ⌊P.m⌋₊`, with the two norms spelled
in the repo's bootstrap vocabulary: `gevreyNormB P t Fc` for `‖B v^α f_ε(t)‖_{L²}` and
`streamNormA` matching `Rho_eps`' summand (`streamSymbolA_eq_sobolevGevreyWeight`).

**This is the item that makes P07 composable with `Ener_ε` for P09.**

Regime: every `LDParameters P` and `0 ≤ t`, plus `ass:P07-W`, `hρ`, `hΘ`, `ha`, `hFc` as in item
19. The whole parameter block of item 19 is discharged from the hierarchy: `sigma_nonneg`,
`s_pos`, `s_le_one`, `lam_pos`, `lam_lt_lam1`. Nothing beyond `ass:P07-params` is used — in
particular not `1/3 < s`, not `d/2 < m`, not `6 < b`, not `b+d+10 < σ` — which is
`rem:P07-unused-params`' requirement; those fields are simply *present* in `P` and ignored. -/
theorem abs_inner_background_le_gevreyNormB (P : LDParameters d) (t : ℝ) (ht : 0 ≤ t)
    {C_W γW : ℝ} (hC_W : 0 < C_W) (hγW : 1 ≤ γW)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ k : Fin d → ℤ, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (Theta0 : ℝ)
    (hTheta0 : 0 ≤ Theta0)
    (hΘ : thetaAlphaSq P.sigma (lam P t) P.s Φ
      ≤ ENNReal.ofReal (((Real.sqrt d + (Nat.floor P.m : ℝ)) * Theta0) ^ 2))
    (hρ : Summable fun k : Fin d → ℤ => (streamSymbolA P t k * ‖ρ k‖) ^ 2)
    (a : CoeffIndex d d → ℂ) (hmeas : AEStronglyMeasurable a (coeffMeasure d d))
    (ha : ∀ᵐ p ∂(coeffMeasure d d), ‖a p‖
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
    (Fc : CoeffIndex d d → ℂ) (hFcmeas : AEStronglyMeasurable Fc (coeffMeasure d d))
    (hFc : MemLp (weightedField P.sigma (lam P t) P.s Fc) 2 (coeffMeasure d d)) :
    ‖∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (weightedField P.sigma (lam P t) P.s Fc (k, η))
          * weightedField P.sigma (lam P t) P.s a (k, η)‖
      ≤ Cstar P.sigma C_W d (Nat.floor P.m) Theta0 * Real.sqrt (1 + t ^ 2)
          * streamNormA P.sigma (lam P t) P.s t ρ * gevreyNormB P t Fc := by
  have hρ' : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 := by
    refine hρ.congr fun k => ?_
    rw [streamSymbolA_eq_sobolevGevreyWeight]
  rw [gevreyNormB_def]
  exact abs_inner_background_le (sigma_nonneg P) (s_pos P) (s_le_one P) (lam_pos P t)
    (lam_lt_lam1 P ht).le hC_W hγW t ht W ρ hW Φ Theta0 hTheta0 hΘ hρ' a hmeas ha Fc hFcmeas hFc

/-! ## Item 23 — `rem:P07-realpart` -/

/-- **Item 23 — `rem:P07-realpart`.** P09 needs the bound for `Re⟪·,·⟫`; since `|Re w| ≤ |w|`,
item 19 gives it with the **same** constant and no separate argument.
Regime: item 19's, verbatim. -/
theorem re_inner_background_le {σ s lam lam1 C_W γW : ℝ} {m : ℕ}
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
      ≤ ‖fieldSymbol W ρ p.1‖ * ‖Φ (p.2 - t • latticeToEuclidean p.1)‖)
    (Fc : CoeffIndex d d → ℂ) (hFcmeas : AEStronglyMeasurable Fc (coeffMeasure d d))
    (hFc : MemLp (weightedField σ lam s Fc) 2 (coeffMeasure d d)) :
    |(∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (weightedField σ lam s Fc (k, η))
          * weightedField σ lam s a (k, η)).re|
      ≤ Cstar σ C_W d m Theta0 * Real.sqrt (1 + t ^ 2) * streamNormA σ lam s t ρ
          * Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (σ + 1) lam s) Fc).toReal :=
  le_trans (Complex.abs_re_le_norm _)
    (abs_inner_background_le hσ hs0 hs1 hlam hlam_le hC_W hγW t ht W ρ hW Φ Theta0 hTheta0 hΘ hρ
      a hmeas ha Fc hFcmeas hFc)

end LandauDamping.Background
