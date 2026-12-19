import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.FieldBound
import LandauDamping.Gevrey.Symbols
import LandauDamping.Gevrey.Background.Scalar

/-!
# P07 slice 2 — the two pointwise multiplier inequalities

`sec:P07-mult` of `IntakeTex/P07_energy_linear_background_pedantic.tex`: the *only* two
inequalities the background estimate needs, both pointwise between nonnegative reals, with no
function space and no measure theory.

* `sobolevGevreyWeight_split_onLine` — `lem:P07-split` (`eq:P07-split`): the product multiplier
  rule at the moving frequency, `B(t,k,η) ≤ 2^{(σ+1)/2} B(t,k,tk) e^{λ⟨ξ⟩^s}⟨ξ⟩^{σ+1}` with
  `ξ = η − tk`. Constant `2^{(σ+1)/2}` — `rem:P07-bracket-convention` is explicit that the
  bracket is *not* submultiplicative with constant `1`, and this is where that factor is born.
* `symbolB_onLine_mul_field_le` — `lem:P07-field-density` (`eq:P07-field-density`): the
  density–field multiplier comparison, `B(t,k,tk)|Ê(t,k)| ≤ √2 C_W ⟨t⟩ |Aρ(t,k)|`.

## Free parameters, not `LDParameters`

Both statements are over bare `(σ, λ, s)` with exactly the hypotheses they consume, per
`rem:P07-unused-params`: the proof "never uses `s > 1/3`, never uses `m > d/2`, never uses
`b > 6` or `σ > b+d+10`". Item 5 of the blueprint (`LandauDamping.symbolB_prod_le_of_bare`,
in `LandauDamping/Gevrey/Symbols.lean`, next to the `LDParameters`-bound `symbolB_prod_le`
it now re-proves) is the free-parameter engine both of these run on.

## `rem:P07-one-t` — why one power of `⟨t⟩` and not two

`symbolB_onLine_mul_field_le` carries `⟨t⟩`, not `⟨t⟩²`. The single power is produced by
`⟨k,tk⟩ ≤ √2|k|⟨t⟩` — the *one* extra bracket that distinguishes `B` from `A` — and it is paid
for by the *one* inverse power `|k|^{-1}` that `Ê = -ikŴρ̂` supplies through
`ass:P07-W`. **`1 ≤ γ_W` is exactly what makes the two balance**, which is why the hypothesis
list carries `1 ≤ γW` and not `0 < γW`: weakening it to `γ_W < 1` would change the power of
`⟨t⟩`, and strengthening it to `γ_W > 1` buys nothing, since `|k|^{-γ_W} ≤ |k|^{-1}` is all
that is used.
-/

namespace LandauDamping.Background

open CylinderFourier

variable {d : ℕ}

/-! ## Item 6 — `lem:P07-split` (`eq:P07-split`) -/

/-- **`lem:P07-split` / `eq:P07-split`.** The product multiplier rule at the moving frequency:
for `ξ = η − t·k`,

`W_{σ+1,λ,s}(k, η) ≤ 2^{(σ+1)/2} · W_{σ+1,λ,s}(k, t·k) · W_{σ+1,λ,s}(0, ξ)`,

where the last factor **is** the source's residual `e^{λ⟨ξ⟩^s}⟨ξ⟩^{σ+1}`, because
`mixedBracket (0 : Fin d → ℤ) ξ = √(1 + ‖ξ‖²) = ⟨ξ⟩`.

Regime: `0 ≤ σ`, `0 ≤ s ≤ 1`, `0 ≤ λ`; every `t ∈ ℝ` (the source states `t ≥ 0`, which is not
used), every `k` including `k = 0`, every `η`. Constant `2^{(σ+1)/2}`, the source's, verbatim.

This is `LandauDamping.symbolB_prod_le_of_bare` at `ℓ = 0`, `ξ = η − t·k`: `k − 0 = k` and
`η − (η − t·k) = t·k`. -/
theorem sobolevGevreyWeight_split_onLine {σ s lam : ℝ} (hσ : 0 ≤ σ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hlam : 0 ≤ lam) (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (σ + 1) lam s k η
      ≤ 2 ^ ((σ + 1) / 2) * sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k)
          * sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) (η - t • latticeToEuclidean k) := by
  have h := symbolB_prod_le_of_bare hσ hs0 hs1 hlam k (0 : Fin d → ℤ)
    η (η - t • latticeToEuclidean k)
  have hk : k - (0 : Fin d → ℤ) = k := by abel
  have hη : η - (η - t • latticeToEuclidean k) = t • latticeToEuclidean k := by abel
  rw [hk, hη] at h
  refine h.trans (le_of_eq ?_)
  have hzero : sobolevGevreyWeight (σ + 1) lam s (0 : Fin d → ℤ) (η - t • latticeToEuclidean k)
      = Real.exp (lam * mixedBracket (0 : Fin d → ℤ) (η - t • latticeToEuclidean k) ^ s)
          * mixedBracket (0 : Fin d → ℤ) (η - t • latticeToEuclidean k) ^ (σ + 1) := by
    rw [sobolevGevreyWeight]
    ring
  rw [hzero]
  ring

/-! ## Item 7 — `lem:P07-field-density` (`eq:P07-field-density`) -/

set_option linter.unusedVariables false in
/-- **`lem:P07-field-density` / `eq:P07-field-density`.** The density–field multiplier
comparison, with the explicit constant `√2 C_W`:

`W_{σ+1,λ,s}(k, t·k) · ‖Ê(k)‖ ≤ √2 · C_W · ⟨t⟩ · (W_{σ,λ,s}(k, t·k) · ‖ρ̂(k)‖)`,

where `Ê(k) = -i k Ŵ(k) ρ̂(k)` is `CylinderFourier.fieldSymbol W ρ k` and `⟨t⟩ = √(1 + t²)`.

Regime: **`k ≠ 0`** (the punctured lattice — `|k| ≥ 1` is used twice, and the `|k|^{-1}` step
is meaningless at `k = 0`), `1 ≤ γ_W` (see `rem:P07-one-t` in the module docstring), and the
`ass:P07-W` mode bound at that single `k`. The hypotheses `0 ≤ σ`, `0 ≤ λ` and `0 ≤ t` are
carried because `ass:P07-params` states them, but the inequality does not consume them: the
weight is positive for all real parameters (`sobolevGevreyWeight_pos`) and only `√(1+t²) ≥ 0`
is used.

Proof: `norm_fieldSymbol` gives `‖Ê(k)‖ = |k|·‖Ŵ(k)‖·‖ρ̂(k)‖`; `ass:P07-W` plus `1 ≤ γ_W`
and `|k| ≥ 1` give `|k|·‖Ŵ(k)‖ ≤ C_W|k|^{-1}·|k| = C_W`… precisely
`|k| · C_W|k|^{-1-γ_W} ≤ C_W|k|^{-1}·|k| ·|k|^{-1}`, i.e. `|k|^{-γ_W} ≤ |k|^{-1}`;
`W_{σ+1} = ⟨k,tk⟩·W_σ`; item 2 gives `⟨k,tk⟩ ≤ √2|k|⟨t⟩`; the two powers of `|k|` cancel. -/
theorem symbolB_onLine_mul_field_le {σ s lam C_W γW : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t) {k : Fin d → ℤ} (hk : k ≠ 0)
    (W ρ : (Fin d → ℤ) → ℂ) (hW : ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + γW))) :
    sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k) * ‖fieldSymbol W ρ k‖
      ≤ Real.sqrt 2 * C_W * Real.sqrt (1 + t ^ 2)
          * (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) := by
  -- `|k| ≥ 1`, hence `|k| > 0`
  have hknorm_sq : (1 : ℝ) ≤ latticeNorm k ^ 2 := one_le_latticeNorm_sq hk
  have hknn : 0 ≤ latticeNorm k := latticeNorm_nonneg k
  have hk1 : (1 : ℝ) ≤ latticeNorm k := by nlinarith
  have hkpos : 0 < latticeNorm k := lt_of_lt_of_le zero_lt_one hk1
  set K : ℝ := latticeNorm k with hKdef
  set A : ℝ := sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) with hAdef
  have hAnn : 0 ≤ A := sobolevGevreyWeight_nonneg _ _ _ _ _
  have hrho : 0 ≤ ‖ρ k‖ := norm_nonneg _
  have hjbrnn : 0 ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_nonneg _
  -- Step (a): `|k| · ‖Ŵ(k)‖ ≤ C_W · |k|^{-1} · |k| · |k|^{-1}`, i.e. `K * ‖W k‖ ≤ C_W`
  -- via `K^{-(1+γ_W)} ≤ K^{-2}` — stated in the form actually used below.
  have hexp : K ^ (-(1 + γW)) ≤ K ^ (-(1 + 1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have hKsq : K ^ (-(1 + 1 : ℝ)) = (K * K)⁻¹ := by
    rw [show (-(1 + 1 : ℝ)) = -(2 : ℝ) by ring, Real.rpow_neg hkpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 1
    ring
  have hWK : K * ‖W k‖ ≤ C_W * K⁻¹ := by
    have h1 : ‖W k‖ ≤ C_W * (K * K)⁻¹ := by
      refine hW.trans ?_
      rw [← hKsq]
      exact mul_le_mul_of_nonneg_left hexp hC_W.le
    calc K * ‖W k‖ ≤ K * (C_W * (K * K)⁻¹) := mul_le_mul_of_nonneg_left h1 hkpos.le
      _ = C_W * K⁻¹ := by field_simp
  -- Step (b): `‖Ê(k)‖ = |k| ‖Ŵ(k)‖ ‖ρ̂(k)‖ ≤ C_W |k|^{-1} ‖ρ̂(k)‖`
  have hfield : ‖fieldSymbol W ρ k‖ ≤ C_W * K⁻¹ * ‖ρ k‖ := by
    rw [norm_fieldSymbol]
    exact mul_le_mul_of_nonneg_right hWK hrho
  -- Step (c): `W_{σ+1} = ⟨k,tk⟩ · W_σ`
  have hbpos : 0 < mixedBracket k (t • latticeToEuclidean k) := mixedBracket_pos _ _
  have hsplit : sobolevGevreyWeight (σ + 1) lam s k (t • latticeToEuclidean k)
      = mixedBracket k (t • latticeToEuclidean k) * A := by
    rw [hAdef, sobolevGevreyWeight, sobolevGevreyWeight, Real.rpow_add hbpos, Real.rpow_one]
    ring
  -- Step (d): item 2, `⟨k,tk⟩ ≤ √2 |k| ⟨t⟩`
  have hmoving : mixedBracket k (t • latticeToEuclidean k)
      ≤ Real.sqrt 2 * K * Real.sqrt (1 + t ^ 2) :=
    mixedBracket_onLine_le_sqrt_two_mul_latticeNorm_mul_jbr hk t
  -- assemble: all factors nonnegative, so the three bounds multiply
  have hprod : mixedBracket k (t • latticeToEuclidean k) * A * ‖fieldSymbol W ρ k‖
      ≤ (Real.sqrt 2 * K * Real.sqrt (1 + t ^ 2)) * A * (C_W * K⁻¹ * ‖ρ k‖) := by
    have h1 : mixedBracket k (t • latticeToEuclidean k) * A
        ≤ (Real.sqrt 2 * K * Real.sqrt (1 + t ^ 2)) * A :=
      mul_le_mul_of_nonneg_right hmoving hAnn
    refine mul_le_mul h1 hfield (norm_nonneg _) ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hknn) hjbrnn) hAnn
  rw [hsplit]
  refine hprod.trans (le_of_eq ?_)
  field_simp

end LandauDamping.Background
