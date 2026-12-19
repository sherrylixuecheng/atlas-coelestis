import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine
import LandauDamping.Parameters

/-!
# On-line mixed-bracket lower bounds — `lem:P11-bracket`(v),(vi)

The leg of `lem:P11-bracket` that was **not** already in the repository: along the *kinetic line*
`η = τ·ℓ` the mixed bracket dominates the time variable,

    τ ≤ ⟨ℓ, τℓ⟩          for every `ℓ ≠ 0` and every real `τ`   (vi)

and its companion `⟨ℓ⟩ ≤ ⟨ℓ, τℓ⟩`, which is what the weighted `ℓ¹` embedding of the
`ℓ`-summation (P05 atom (c), stated at `latticeBracket`) consumes.

All three come from the single algebraic identity

    ⟨k, tk⟩² = 1 + (1 + t²)|k|²

-- which is **already formalized** as `CylinderFourier.mixedBracket_onLine_sq`
(`AnalysisBase/.../SourceNormalized/FrequencyLine.lean`), the on-line bracket module this file sits
beside and reuses rather than duplicates --
together with `|k| ≥ 1` for `k ≠ 0` (`CylinderFourier.one_le_latticeNorm`). That `|k| ≥ 1` is
the only place the lattice structure is used, and it is where the hypothesis `k ≠ 0` is spent —
at `k = 0` the on-line bracket is identically `1` and (v) is false for `|t| > 0`.

## What is *not* here, because it is already formalized

The remaining clauses of `lem:P11-bracket` are landed and must be reused, not restated:

| clause | declaration |
|---|---|
| (i) `⟨X+Y⟩ ≤ ⟨X⟩+⟨Y⟩` | `CylinderFourier.mixedBracket_add_le` |
| (ii) Peetre `⟨X+Y⟩ ≤ √2⟨X⟩⟨Y⟩` | `CylinderFourier.mixedBracket_peetre` |
| (iii) `⟨X+Y⟩^p ≤ ⟨X⟩^p + ⟨Y⟩^p`, `0 ≤ p ≤ 1` | `LandauDamping.mixedBracket_rpow_add_le` |
| (iv) `k ≠ 0 ⇒ \|k\| ≥ 1` | `CylinderFourier.one_le_latticeNorm` |
| (v) `⟨t⟩ ≤ ⟨k, tk⟩`, `k ≠ 0` | `CylinderFourier.jbr_le_mixedBracket_onLine` |

Clause (iii) was scheduled as a separate item of the P11 blueprint; a `Grep` before writing it
found it landed at `LandauDamping/Gevrey/Symbols.lean:171` (P03 M006(i)) with the *weaker*
hypothesis `0 ≤ s` in place of `0 < p`, so it is reused verbatim and no second copy is made.

## Promotion status

`PROM-P11-symbol`: this file carries no Landau-damping content beyond the use of
`LandauDamping.jbr` for the time bracket, and is written in namespace `CylinderFourier` so that
the eventual move to `AnalysisBase` is textual.
-/

open CylinderFourier

namespace CylinderFourier

variable {d : ℕ}

/-- **`lem:P11-bracket`(vi).** For every nonzero mode `ℓ` and every time `τ`,

`τ ≤ ⟨ℓ, τℓ⟩`.

The leg the prefactor lemma `lem:P11-prefactor` spends, and the reason that lemma needs `ℓ ≠ 0`.

`⟨ℓ,τℓ⟩² = 1 + (1+τ²)|ℓ|² ≥ 2 + τ² > τ²` by `|ℓ| ≥ 1`, and `τ ≤ |τ|`.

**Stronger than the source** in two ways, both deliberate: the source states (vi) only for
`τ ≥ 0`, and it routes through clause (v); neither is needed, since the middle step goes through
`|τ|` and the squared comparison is direct. Clause **(v) itself is not restated here** — it is the
landed `CylinderFourier.jbr_le_mixedBracket_onLine`
(`LandauDamping/Gevrey/Nonlinear/Regions.lean`, P08 `rem:P08-ellnonzero`), with the identical
statement, and it is reused. -/
theorem le_mixedBracket_onLine {l : Fin d → ℤ} (hl : l ≠ 0) (τ : ℝ) :
    τ ≤ mixedBracket l (τ • latticeToEuclidean l) := by
  have hl1 : 1 ≤ latticeNorm l ^ 2 := one_le_latticeNorm_sq hl
  have hnn : 0 ≤ mixedBracket l (τ • latticeToEuclidean l) := mixedBracket_nonneg _ _
  have hsq : τ ^ 2 ≤ mixedBracket l (τ • latticeToEuclidean l) ^ 2 := by
    rw [mixedBracket_onLine_sq]
    nlinarith [sq_nonneg τ]
  nlinarith [le_abs_self τ, abs_nonneg τ, sq_abs τ]

/-- `⟨0, w⟩ = ⟨w⟩`: at the zero mode the mixed bracket **is** the Japanese bracket of the
velocity frequency. This is the identification `lem:P11-Jsup` runs on — the weight-splitting rule
is applied at the split `Y = (0, η-ξ)`, whose bracket must be recognized as `⟨η-ξ⟩` before the
heat-kernel absorption `lem:P11-heat` can be quoted. -/
theorem mixedBracket_zero_left {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (0 : Fin d → ℤ) w = LandauDamping.jbr w := by
  rw [mixedBracket, latticeNorm_zero, LandauDamping.jbr]
  norm_num

/-- The lattice leg of the on-line bracket: `⟨ℓ⟩ ≤ ⟨ℓ, τℓ⟩` for every `τ`, with **no**
nonvanishing hypothesis (at `ℓ = 0` both sides are `1`).

`latticeBracket` is `mixedBracket` at velocity dimension `0`, which is the weight the
weighted `ℓ¹ ⊆ ℓ²` embedding `weighted_l1_le_latticeBracketConst_mul_l2` is stated at, so this
is the form the `ℓ`-summation of `lem:P11-lsum` needs. -/
theorem latticeBracket_le_mixedBracket_onLine (τ : ℝ) (l : Fin d → ℤ) :
    latticeBracket l ≤ mixedBracket l (τ • latticeToEuclidean l) := by
  rw [latticeBracket_eq_sqrt, mixedBracket]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [sq_nonneg ‖τ • latticeToEuclidean l‖]

end CylinderFourier
