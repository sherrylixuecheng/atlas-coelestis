import Mathlib
import LandauDamping.Gevrey.Commutator.Symbol
import LandauDamping.Gevrey.Nonlinear.Estimates.Majorants

/-!
# P08 slice 8, items 61–64 — the four trilinear estimates `lem:P08-T0`–`lem:P08-T4`

`eq:P08-T0`, `eq:P08-T2lem`, `eq:P08-T3lem`, `eq:P08-T4lem` of
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`. Each is a bound on a nonnegative
sum–integral in `[0,∞]` (gate G6-A, tex 1320–1323) and each is: choose the region, apply one variant
of `lem:P08-P05`, convert the field factor by `lem:P08-field`.

## Correction C6 is discharged here and nowhere else

The variant is **not** a free choice, and the tex fixes it per region:

| estimate | region | variant | tex line |
|---|---|---|---|
| `lem:P08-T0` | I | `eq:P08-T2` (weight on `G`) | 1409 |
| `lem:P08-T0` | II | `eq:P08-T1` (weight on `H`) | 1432 |
| `lem:P08-T2` | I | `eq:P08-T2` | 1471 |
| `lem:P08-T3` | I | `eq:P08-T1` | 1502 |
| `lem:P08-T4` | II | `eq:P08-T1`, twice | 1571, 1586 |

Each application below names its lemma explicitly — `tsum_lintegral_l1G_le` for `eq:P08-T2` and
`tsum_lintegral_l1H_le` for `eq:P08-T1` — as a `have` whose statement is written out in full. **No
`gcongr` picks a variant anywhere in this file.** The two lemmas have incompatible `H`-hypotheses
(plain `ennL2 H` versus bracket-weighted `ennWeightedL2 q H`), so a wrong choice does not typecheck:
using the `l1H` form in Region I would require a bound on `‖⟨ℓ⟩^q B(Z)Ê‖`, i.e. on
`‖⟨ℓ,tℓ⟩^{q+1}Aρ_ε‖`, which nothing in the packet supplies.

## Regions, without measurable sets

`lem:P08-T0` has no indicator and its proof splits the summation domain. Rather than split the
`η`-integral — which would need `MeasurableSet {η | ⟨Y⟩ ≤ 8⟨Z⟩}` — the integrand is bounded
**pointwise everywhere** by the *sum* of the two region majorants; the case split is a `by_cases` on
`⟨Y⟩ ≤ 8⟨Z⟩`, whose two branches are exactly `regionI_sobolevGevreyWeight_le` and
`regionII_sobolevGevreyWeight_le` (the hypotheses are complementary). `lem:P08-T2`–`lem:P08-T4`
carry the source's own `𝟙` in the statement, as `Set.indicator`; there the majorant has no
indicator, so the `else` branch closes by `0 ≤ _` and `lintegral_mono` never needs measurability of
the integrand.

## The `ℓ`-sum runs over all of `ℤ^d`

The tex writes `∑_{ℓ∈𝒦*}`. Every integrand here carries the factor `|Ê_ε(t,ℓ)|`, which **vanishes
identically at `ℓ = 0`** (`enorm_fieldSymbol_zero`, from `norm_fieldSymbol` and
`latticeNorm 0 = 0`), so the full-lattice sum and the punctured sum are **equal**. No `ρ 0 = 0`
hypothesis and no subtype sum; `hℓ : ℓ ≠ 0` appears only where the pointwise `eq:P08-field` needs
it, spelled as `Regions.lean` spells it.

## Constants

Character for character against `eq:P08-T0`, `eq:P08-T2lem`, `eq:P08-T3lem`, `eq:P08-T4lem`, out of
`Nonlinear/Constants.lean`: `Pconst d s σ C_W = √2 S_q C_W (9^{σ+1} + (9/8)^{σ+1})` (`eq:P08-M`'s
`P`), `Sq d = S_q`, `qOrder d = q = ⌊d/2⌋+1`, `profileDerivConst s σ = C_{s,σ}`. The `⟨t⟩`-exponent
`2 − κ` is written `2 - (σ - (qOrder d : ℝ))`, since `κ = σ − q` (`eq:P08-q`). `θ = c₀ = s·8^{s−1}`
comes from the existing `LandauDamping.c0_pos` / `c0_lt_one`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-T0` (`eq:P08-T0`, tex 1381),
`lem:P08-T2` (`eq:P08-T2lem`, tex 1447), `lem:P08-T3` (`eq:P08-T3lem`, tex 1479), `lem:P08-T4`
(`eq:P08-T4lem`, tex 1528).
-/

namespace LandauDamping.Nonlinear

open CylinderFourier LandauDamping LandauDamping.Background MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## Item 61 — `lem:P08-T0` (`eq:P08-T0`): no derivative factor, both regions -/

/-- **`lem:P08-T0` (`eq:P08-T0`).** With `X = (k,η)`, `Y = (k−ℓ, η−tℓ)`, `Z = (ℓ,tℓ)` and
`B = sobolevGevreyWeight (σ+1) λ s`,

`∑'_k ∑'_ℓ ∫⁻ η, B(X)|ĥ₁(X)| · B(X)|Ê_ε(t,ℓ)| · |ĥ₂(Y)|
    ≤ P·⟨t⟩·‖Aρ_ε(t)‖_{ℓ²_k}·‖Bĥ₁‖·‖Bĥ₂‖`,

with `P = √2·S_q·C_W·(9^{σ+1} + (9/8)^{σ+1})` — `eq:P08-M`'s `P`, i.e. `Pconst d s σ C_W`, one
summand per frequency region.

Regime: `ass:P08-params` (`q ≤ σ`, `0 < s < 1`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the
mode bound off the zero mode), `0 ≤ t`, and the source's own measurability of `h₁, h₂`. **No
finiteness hypothesis on any factor** — both sides live in `[0,∞]`, which is the reading tex
1320–1323 states.

Proof: the integrand is bounded pointwise by the sum of the Region-I and Region-II majorants; then
Region I goes through `eq:P08-T2` (`tsum_lintegral_l1G_le` at `a = 0`, whose `H` is
`9^{σ+1}B(Z)|Ê|` with its *plain* `ℓ²` norm bounded by `lem:P08-fielddens`), and Region II through
`eq:P08-T1` (`tsum_lintegral_l1H_le`, whose `H` is `(9/8)^{σ+1}e^{λ⟨Z⟩ˢ}|Ê|` with its *weighted*
`ℓ²` norm bounded by `eq:P08-field3` at `p = q ∈ [1,σ+1]`, `θ = 1`). The two constants add to
`P·⟨t⟩` because `⟨t⟩^{q−σ} ≤ ⟨t⟩` (`q − σ = −κ ≤ 0`, `⟨t⟩ ≥ 1`). -/
theorem trilinear_T0 {σ s lam C_W γW : ℝ} (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ)
    (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam) (hC_W : 0 < C_W) (hγW : 1 ≤ γW)
    (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
      ≤ ENNReal.ofReal (Pconst d s σ C_W * jbr t) * ennStreamNormA σ lam s t ρ
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
  have hσ : 0 ≤ σ := le_trans (qOrder_nonneg d) hσq
  have hjbr1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have h9 : (0 : ℝ) ≤ (9 : ℝ) ^ (σ + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h98 : (0 : ℝ) ≤ ((9 : ℝ) / 8) ^ (σ + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  -- ▸ Region I, `eq:P08-T2` (weight on `G`): the plain `ℓ²` mass of `H` via `lem:P08-fielddens`.
  have hI : ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                  * ‖fieldSymbol W ρ l‖ₑ))
          * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
              * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t) * ennStreamNormA σ lam s t ρ))
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) :=
    tsum_lintegral_l1G_le (by simp only [add_zero]; linarith) t h₁ h₂ hh₁ hh₂ _ _
      (ennL2_fielddens_le hσ hlam hC_W hγW t ht W ρ hW (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))))
  -- ▸ Region II, `eq:P08-T1` (weight on `H`): the weighted `ℓ²` mass via `eq:P08-field3`.
  have hII : ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
              * (ENNReal.ofReal
                    (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                  * ‖fieldSymbol W ρ l‖ₑ))
          * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)
          * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
              * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ))
                  * ennStreamNormA σ lam s t ρ)) :=
    tsum_lintegral_l1H_le t h₁ h₂ hh₁ hh₂ _ _
      (ennWeightedL2_field3_le hσ hlam hC_W hγW t ht W ρ hW
        (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))) zero_le_one le_rfl (one_le_qOrder d)
        (by linarith))
  -- ▸ the pointwise majorant, Region I branch
  have hptI : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket (k - l) (η - t • latticeToEuclidean l)
          ≤ 8 * mixedBracket l (t • latticeToEuclidean l) →
      ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
    intro k l η hY
    obtain ⟨-, hB⟩ := regionI_sobolevGevreyWeight_le hσ hs0.le hs1.le hlam t k l η hY
    have hBZ0 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hscalar : ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
        ≤ ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
          * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
          * ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (0 : ℝ)
              * Real.exp (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)) := by
      rw [← ENNReal.ofReal_mul h9, ← ENNReal.ofReal_mul (mul_nonneg h9 hBZ0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_zero]
      calc sobolevGevreyWeight (σ + 1) lam s k η
          ≤ (9 : ℝ) ^ (σ + 1)
              * Real.exp (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)
              * sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l) := hB
        _ = (9 : ℝ) ^ (σ + 1)
              * sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l)
              * (1 * Real.exp
                  (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)) := by ring
    calc ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * (‖fieldSymbol W ρ l‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by ring
      _ ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                * ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (0 : ℝ)
                    * Real.exp
                        (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)))
            * (‖fieldSymbol W ρ l‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
          mul_le_mul_left (mul_le_mul_right hscalar _) _
      _ = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                * (ENNReal.ofReal
                      (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
          simp only [ennGevreyMajorant]
          ring
  -- ▸ the pointwise majorant, Region II branch
  have hptII : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket l (t • latticeToEuclidean l)
          ≤ 1 / 8 * mixedBracket (k - l) (η - t • latticeToEuclidean l) →
      ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                * (ENNReal.ofReal
                      (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
    intro k l η hZ
    obtain ⟨-, -, hB⟩ := regionII_sobolevGevreyWeight_le hσ hs0.le hs1.le hlam t k l η hZ
    have hexp0 : (0 : ℝ)
        ≤ Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s) :=
      (Real.exp_pos _).le
    have hscalar : ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
        ≤ ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
          * ENNReal.ofReal
              (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
          * ENNReal.ofReal
              (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (σ + 1)
                * Real.exp
                    (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)) := by
      rw [← ENNReal.ofReal_mul h98, ← ENNReal.ofReal_mul (mul_nonneg h98 hexp0)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc sobolevGevreyWeight (σ + 1) lam s k η
          ≤ ((9 : ℝ) / 8) ^ (σ + 1)
              * Real.exp (lam * mixedBracket l (t • latticeToEuclidean l) ^ s)
              * sobolevGevreyWeight (σ + 1) lam s (k - l)
                  (η - t • latticeToEuclidean l) := hB
        _ = ((9 : ℝ) / 8) ^ (σ + 1)
              * Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)
              * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (σ + 1)
                  * Real.exp
                      (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)) := by
            rw [sobolevGevreyWeight, one_mul]
    calc ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
            * (‖fieldSymbol W ρ l‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by ring
      _ ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                * ENNReal.ofReal
                    (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ENNReal.ofReal
                    (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (σ + 1)
                      * Real.exp
                          (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)))
            * (‖fieldSymbol W ρ l‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
          mul_le_mul_left (mul_le_mul_right hscalar _) _
      _ = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                * (ENNReal.ofReal
                      (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
          simp only [ennGevreyMajorant]
          ring
  -- ▸ the two branches are complementary, so the sum of the majorants dominates everywhere
  have hpt : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                  * (ENNReal.ofReal
                        (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l)
            + ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                  * (ENNReal.ofReal
                        (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l)
                  (η - t • latticeToEuclidean l) := by
    intro k l η
    by_cases hcase : mixedBracket (k - l) (η - t • latticeToEuclidean l)
        ≤ 8 * mixedBracket l (t • latticeToEuclidean l)
    · exact le_trans (hptI k l η hcase) le_self_add
    · refine le_trans (hptII k l η ?_) le_add_self
      have hlt := not_le.mp hcase
      linarith
  -- ▸ split the sum–integral in two and feed each half its region bound
  have hmeasI : ∀ k l : Fin d → ℤ, Measurable fun η : EuclideanSpace ℝ (Fin d) =>
      ennGevreyMajorant (σ + 1) lam s h₁ k η
        * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                * ‖fieldSymbol W ρ l‖ₑ))
        * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
    intro k l
    exact ((measurable_ennGevreyMajorant _ _ _ (hh₁ k)).mul measurable_const).mul
      ((measurable_ennGevreyMajorant _ _ _ (hh₂ (k - l))).comp (measurable_id.sub_const _))
  have hsplit : (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        (ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                  * (ENNReal.ofReal
                        (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l)
            + ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                  * (ENNReal.ofReal
                        (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)))
      = (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
            ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                  * (ENNReal.ofReal
                        (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l))
        + ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
            ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                  * (ENNReal.ofReal
                        (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun l => ?_
    exact lintegral_add_left (hmeasI k l) _
  -- ▸ the constant arithmetic: `9^{σ+1}⟨t⟩ + (9/8)^{σ+1}⟨t⟩^{q−σ} ≤ (9^{σ+1}+(9/8)^{σ+1})⟨t⟩`
  have hpow : jbr t ^ ((qOrder d : ℝ) - σ) ≤ jbr t := by
    have h := Real.rpow_le_rpow_of_exponent_le hjbr1
      (show (qOrder d : ℝ) - σ ≤ 1 by linarith)
    rwa [Real.rpow_one] at h
  have hSq0 : (0 : ℝ) ≤ Sq d := (Sq_pos d).le
  have hconst : ENNReal.ofReal (Sq d * ((9 : ℝ) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t)))
        + ENNReal.ofReal (Sq d
            * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ))))
      ≤ ENNReal.ofReal (Pconst d s σ C_W * jbr t) := by
    have hA : (0 : ℝ) ≤ Sq d * ((9 : ℝ) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t)) :=
      mul_nonneg hSq0 (mul_nonneg h9
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC_W.le) (jbr_pos t).le))
    have hB : (0 : ℝ) ≤ Sq d
        * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ))) :=
      mul_nonneg hSq0 (mul_nonneg h98
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC_W.le)
          (Real.rpow_nonneg (jbr_pos t).le _)))
    rw [← ENNReal.ofReal_add hA hB]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfac : (0 : ℝ) ≤ Sq d * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W)) :=
      mul_nonneg hSq0 (mul_nonneg h98 (mul_nonneg (Real.sqrt_nonneg 2) hC_W.le))
    have hstep : Sq d
        * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ)))
        ≤ Sq d * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t)) := by
      calc Sq d
            * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ)))
          = Sq d * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W))
              * jbr t ^ ((qOrder d : ℝ) - σ) := by ring
        _ ≤ Sq d * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W)) * jbr t :=
            mul_le_mul_of_nonneg_left hpow hfac
        _ = Sq d * (((9 : ℝ) / 8) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t)) := by ring
    rw [Pconst]
    nlinarith [hstep]
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η) * ‖fieldSymbol W ρ l‖ₑ)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          (ennGevreyMajorant (σ + 1) lam s h₁ k η
                * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                    * (ENNReal.ofReal
                          (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                        * ‖fieldSymbol W ρ l‖ₑ))
                * ennGevreyMajorant 0 lam s h₂ (k - l) (η - t • latticeToEuclidean l)
              + ennGevreyMajorant (σ + 1) lam s h₁ k η
                * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                    * (ENNReal.ofReal
                          (Real.exp (1 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                        * ‖fieldSymbol W ρ l‖ₑ))
                * ennGevreyMajorant (σ + 1) lam s h₂ (k - l)
                    (η - t • latticeToEuclidean l)) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => lintegral_mono (hpt k l)
    _ = _ := hsplit
    _ ≤ (ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1))
                * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t) * ennStreamNormA σ lam s t ρ))
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂))
          + (ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)
            * (ENNReal.ofReal (((9 : ℝ) / 8) ^ (σ + 1))
                * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ))
                    * ennStreamNormA σ lam s t ρ))) := add_le_add hI hII
    _ = (ENNReal.ofReal (Sq d * ((9 : ℝ) ^ (σ + 1) * (Real.sqrt 2 * C_W * jbr t)))
            + ENNReal.ofReal (Sq d
                * (((9 : ℝ) / 8) ^ (σ + 1)
                    * (Real.sqrt 2 * C_W * jbr t ^ ((qOrder d : ℝ) - σ)))))
          * (ennStreamNormA σ lam s t ρ
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)) := by
        rw [ENNReal.ofReal_mul hSq0, ENNReal.ofReal_mul h9, ENNReal.ofReal_mul hSq0,
          ENNReal.ofReal_mul h98]
        ring
    _ ≤ ENNReal.ofReal (Pconst d s σ C_W * jbr t)
          * (ennStreamNormA σ lam s t ρ
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)) := mul_le_mul_left hconst _
    _ = ENNReal.ofReal (Pconst d s σ C_W * jbr t) * ennStreamNormA σ lam s t ρ
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by ring

/-! ## Item 62 — `lem:P08-T2` (`eq:P08-T2lem`): Region I, outer multiplier at `X` -/

/-- **`lem:P08-T2` (`eq:P08-T2lem`).** On Region I (`⟨Y⟩ ≤ 8⟨Z⟩`), with one derivative factor
`|η − tk|` and the outer multiplier evaluated at `X`,

`∑'_k ∑'_ℓ ∫⁻ η, 𝟙_{⟨Y⟩≤8⟨Z⟩}·B(X)|ĥ₁(X)| · B(X)|Ê_ε(t,ℓ)||η−tk| · |ĥ₂(Y)|
    ≤ 9^{σ+1}·√2·S_q·C_W·⟨t⟩²·‖Aρ_ε(t)‖_{ℓ²_k}·‖Bĥ₁‖·‖Bĥ₂‖`.

**Two powers of `⟨t⟩`, and no refund** (`rem:P08-two-t`): one from `|η−tk| ≤ ⟨t⟩⟨Y⟩`
(`lem:P08-Dt`) and one from the field-to-density conversion `⟨Z⟩|Ê| ≤ √2C_W⟨t⟩|ρ̂|`
(`lem:P08-fielddens`). The `⟨t⟩^{−κ}` of `lem:P08-T3` is absent here because the outer multiplier
sits at `X`, so `⟨Z⟩` is spent on `B(Z)` rather than being available for `lem:P08-Zlower`.

Region I, hence `eq:P08-T2` — the weight on `G` — via `tsum_lintegral_l1G_le` at `a = 1`, with
`H(ℓ) = 9^{σ+1}⟨t⟩B(Z)|Ê(ℓ)|` and `G(Y) = ⟨Y⟩e^{λ⟨Y⟩ˢ}|ĥ₂(Y)|`; the absorption
`⟨k−ℓ⟩^q⟨Y⟩e^{λ⟨Y⟩ˢ} ≤ B(Y)` needs `q ≤ σ`. -/
theorem trilinear_T2 {σ s lam C_W γW : ℝ} (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ)
    (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam) (hC_W : 0 < C_W) (hγW : 1 ≤ γW)
    (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        Set.indicator {η : EuclideanSpace ℝ (Fin d) |
            mixedBracket (k - l) (η - t • latticeToEuclidean l)
              ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
          (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                * ‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
      ≤ ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2)
          * ennStreamNormA σ lam s t ρ
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
  have hσ : 0 ≤ σ := le_trans (qOrder_nonneg d) hσq
  have h9 : (0 : ℝ) ≤ (9 : ℝ) ^ (σ + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hSq0 : (0 : ℝ) ≤ Sq d := (Sq_pos d).le
  have hc1 : (0 : ℝ) ≤ (9 : ℝ) ^ (σ + 1) * jbr t := mul_nonneg h9 (jbr_pos t).le
  -- ▸ Region I, `eq:P08-T2` (weight on `G`)
  have hI : ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                  * ‖fieldSymbol W ρ l‖ₑ))
          * ennGevreyMajorant 1 lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
              * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t) * ennStreamNormA σ lam s t ρ))
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) :=
    tsum_lintegral_l1G_le (by linarith) t h₁ h₂ hh₁ hh₂ _ _
      (ennL2_fielddens_le hσ hlam hC_W hγW t ht W ρ hW
        (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)))
  -- ▸ the pointwise majorant on the support of the indicator
  have hpt : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      Set.indicator {η : EuclideanSpace ℝ (Fin d) |
          mixedBracket (k - l) (η - t • latticeToEuclidean l)
            ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
        (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
              * ‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
        ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
                * (ENNReal.ofReal
                      (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant 1 lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
    intro k l η
    refine Set.indicator_apply_le' (fun hη => ?_) (fun _ => zero_le)
    obtain ⟨-, hB⟩ := regionI_sobolevGevreyWeight_le hσ hs0.le hs1.le hlam t k l η hη
    have hBZ0 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hN : ‖η - t • latticeToEuclidean k‖
        ≤ jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
      norm_sub_smul_le_jbr_mul_mixedBracket_shifted t k l η
    have hscalar : ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
          * ‖η - t • latticeToEuclidean k‖ₑ
        ≤ ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
          * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
          * ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 : ℝ)
              * Real.exp (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)) := by
      rw [ofReal_mul_enorm (sobolevGevreyWeight_nonneg _ _ _ _ _),
        ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul (mul_nonneg hc1 hBZ0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_one]
      calc sobolevGevreyWeight (σ + 1) lam s k η * ‖η - t • latticeToEuclidean k‖
          ≤ ((9 : ℝ) ^ (σ + 1)
              * Real.exp (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)
              * sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
            * (jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l)) := by
            refine mul_le_mul hB hN (norm_nonneg _) ?_
            exact mul_nonneg (mul_nonneg h9 (Real.exp_pos _).le) hBZ0
        _ = (9 : ℝ) ^ (σ + 1) * jbr t
              * sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l)
              * (mixedBracket (k - l) (η - t • latticeToEuclidean l)
                  * Real.exp
                      (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)) := by
            ring
    calc ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                * ‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                * ‖η - t • latticeToEuclidean k‖ₑ)
            * (‖fieldSymbol W ρ l‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by ring
      _ ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
                * ENNReal.ofReal
                    (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                * ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 : ℝ)
                    * Real.exp
                        (lam * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s)))
            * (‖fieldSymbol W ρ l‖ₑ * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
          mul_le_mul_left (mul_le_mul_right hscalar _) _
      _ = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
                * (ENNReal.ofReal
                      (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant 1 lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
          simp only [ennGevreyMajorant]
          ring
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          Set.indicator {η : EuclideanSpace ℝ (Fin d) |
              mixedBracket (k - l) (η - t • latticeToEuclidean l)
                ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
            (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s k η)
                  * ‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
              * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * jbr t)
                * (ENNReal.ofReal
                      (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant 1 lam s h₂ (k - l) (η - t • latticeToEuclidean l) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => lintegral_mono (hpt k l)
    _ ≤ _ := hI
    _ = ENNReal.ofReal ((9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2)
          * ennStreamNormA σ lam s t ρ
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
        rw [show (9 : ℝ) ^ (σ + 1) * Real.sqrt 2 * Sq d * C_W * jbr t ^ 2
            = Sq d * ((9 : ℝ) ^ (σ + 1) * jbr t) * (Real.sqrt 2 * C_W * jbr t) by ring,
          ENNReal.ofReal_mul (mul_nonneg hSq0 hc1), ENNReal.ofReal_mul hSq0]
        ring

/-! ## Item 63 — `lem:P08-T3` (`eq:P08-T3lem`): Region I, outer multiplier at `Y` -/

set_option linter.unusedVariables false in
/-- **`lem:P08-T3` (`eq:P08-T3lem`).** On Region I, with one derivative factor and the outer
multiplier evaluated at `Y`,

`∑'_k ∑'_ℓ ∫⁻ η, 𝟙_{⟨Y⟩≤8⟨Z⟩}·B(X)|ĥ₁(X)| · |Ê_ε(t,ℓ)||η−tk| · B(Y)|ĥ₂(Y)|
    ≤ 8·√2·S_q·C_W·⟨t⟩^{2−κ}·‖Aρ_ε(t)‖_{ℓ²_k}·‖Bĥ₁‖·‖Bĥ₂‖`,

with `κ = σ − q`, so the exponent is `2 - (σ - (qOrder d : ℝ))`.

**The `⟨t⟩^{−κ}` refund comes from `ℓ ≠ 0`.** It enters through `eq:P08-field2` at `p = q ∈ [0,σ]`,
whose own proof spends `mixedBracket_onLine_rpow_le_jbr_rpow` — false at `ℓ = 0`
(`rem:P08-ellnonzero`). `rem:P08-two-t` is explicit that this refund is the entire content of
`§sec:P08-absorb`.

Region I but `eq:P08-T1` — the weight on `H` — via `tsum_lintegral_l1H_le`, because here the outer
multiplier already sits at `Y` and `G(Y) = B(Y)|ĥ₂(Y)|` carries no spare weight:
`H(ℓ) = 8⟨t⟩⟨Z⟩|Ê(ℓ)|`, using `|η−tk| ≤ ⟨t⟩⟨Y⟩ ≤ 8⟨t⟩⟨Z⟩` on Region I.

`hs0`/`hs1` are carried because `ass:P08-params` states `s ∈ (0,1)` and every consumer holds them,
but they are **not consumed**: unlike `lem:P08-T0` and `lem:P08-T2`, this estimate uses only the
*bracket* half of `lem:P08-regionI` (`⟨Y⟩ ≤ 8⟨Z⟩`, which is the indicator hypothesis itself) and
never its weight half, so no exponential splitting occurs. Hence the local
`linter.unusedVariables` suppression, as on `Regions.lean`'s `profileDerivConst_pos`. -/
theorem trilinear_T3 {σ s lam C_W γW : ℝ} (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ)
    (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam) (hC_W : 0 < C_W) (hγW : 1 ≤ γW)
    (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        Set.indicator {η : EuclideanSpace ℝ (Fin d) |
            mixedBracket (k - l) (η - t • latticeToEuclidean l)
              ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
          (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)) η
      ≤ ENNReal.ofReal (8 * Real.sqrt 2 * Sq d * C_W
              * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
          * ennStreamNormA σ lam s t ρ
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
  have hσ : 0 ≤ σ := le_trans (qOrder_nonneg d) hσq
  have hSq0 : (0 : ℝ) ≤ Sq d := (Sq_pos d).le
  have h8t : (0 : ℝ) ≤ 8 * jbr t := mul_nonneg (by norm_num) (jbr_pos t).le
  -- ▸ Region I but `eq:P08-T1` (weight on `H`), the field factor by `eq:P08-field2` at `θ = 0`
  have hI : ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (8 * jbr t)
              * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (0 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                  * ‖fieldSymbol W ρ l‖ₑ))
          * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)
          * (ENNReal.ofReal (8 * jbr t)
              * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + (qOrder d : ℝ) - σ))
                  * ennStreamNormA σ lam s t ρ)) :=
    tsum_lintegral_l1H_le t h₁ h₂ hh₁ hh₂ _ _
      (ennWeightedL2_field2_le hσ hlam hC_W hγW t ht W ρ hW (ENNReal.ofReal (8 * jbr t))
        le_rfl zero_le_one (qOrder_nonneg d) hσq)
  -- ▸ the pointwise majorant on the support of the indicator
  have hpt : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      Set.indicator {η : EuclideanSpace ℝ (Fin d) |
          mixedBracket (k - l) (η - t • latticeToEuclidean l)
            ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
        (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
          * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)) η
        ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (8 * jbr t)
                * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                      * Real.exp (0 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l) := by
    intro k l η
    refine Set.indicator_apply_le' (fun hη => ?_) (fun _ => zero_le)
    have hN : ‖η - t • latticeToEuclidean k‖
        ≤ jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
      norm_sub_smul_le_jbr_mul_mixedBracket_shifted t k l η
    have hscalar : ‖η - t • latticeToEuclidean k‖ₑ
        ≤ ENNReal.ofReal (8 * jbr t)
          * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (0 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)) := by
      rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul h8t]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz : (0 : ℝ) * lam * mixedBracket l (t • latticeToEuclidean l) ^ s = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
      have hstep : jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l)
          ≤ jbr t * (8 * mixedBracket l (t • latticeToEuclidean l)) :=
        mul_le_mul_of_nonneg_left hη (jbr_pos t).le
      calc ‖η - t • latticeToEuclidean k‖
          ≤ jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) := hN
        _ ≤ jbr t * (8 * mixedBracket l (t • latticeToEuclidean l)) := hstep
        _ = 8 * jbr t * mixedBracket l (t • latticeToEuclidean l) := by ring
    calc ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
        = ennGevreyMajorant (σ + 1) lam s h₁ k η * ‖η - t • latticeToEuclidean k‖ₑ
            * (‖fieldSymbol W ρ l‖ₑ
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l)
                  (η - t • latticeToEuclidean l)) := by ring
      _ ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (8 * jbr t)
                * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (0 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (‖fieldSymbol W ρ l‖ₑ
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l)
                  (η - t • latticeToEuclidean l)) :=
          mul_le_mul_left (mul_le_mul_right hscalar _) _
      _ = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (8 * jbr t)
                * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                      * Real.exp (0 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l)
                (η - t • latticeToEuclidean l) := by ring
  -- ▸ `⟨t⟩·⟨t⟩^{1+q−σ} = ⟨t⟩^{2−κ}`
  have hexp : jbr t ^ (1 + (qOrder d : ℝ) - σ) * jbr t
      = jbr t ^ (2 - (σ - (qOrder d : ℝ))) := by
    have h := Real.rpow_add (jbr_pos t) (1 + (qOrder d : ℝ) - σ) 1
    rw [Real.rpow_one, show 1 + (qOrder d : ℝ) - σ + 1 = 2 - (σ - (qOrder d : ℝ)) by ring] at h
    exact h.symm
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          Set.indicator {η : EuclideanSpace ℝ (Fin d) |
              mixedBracket (k - l) (η - t • latticeToEuclidean l)
                ≤ 8 * mixedBracket l (t • latticeToEuclidean l)}
            (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ)
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)) η
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (8 * jbr t)
                * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                      * Real.exp (0 * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                    * ‖fieldSymbol W ρ l‖ₑ))
            * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => lintegral_mono (hpt k l)
    _ ≤ _ := hI
    _ = ENNReal.ofReal (8 * Real.sqrt 2 * Sq d * C_W
            * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
          * ennStreamNormA σ lam s t ρ
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂) := by
        rw [← hexp,
          show 8 * Real.sqrt 2 * Sq d * C_W
              * (jbr t ^ (1 + (qOrder d : ℝ) - σ) * jbr t)
            = Sq d * (8 * jbr t) * (Real.sqrt 2 * C_W * jbr t ^ (1 + (qOrder d : ℝ) - σ)) by
            ring,
          ENNReal.ofReal_mul (mul_nonneg hSq0 h8t), ENNReal.ofReal_mul hSq0]
        ring

/-! ## Item 64 — `lem:P08-T4` (`eq:P08-T4lem`): Region II, the commutator difference -/

/-- **`lem:P08-T4` (`eq:P08-T4lem`).** On Region II (`⟨Y⟩ > 8⟨Z⟩`), where the two frequencies are
comparable and the *difference* `B(X) − B(Y)` is available,

```
∑'_k ∑'_ℓ ∫⁻ η, 𝟙_{⟨Y⟩>8⟨Z⟩}·B(X)|ĥ₁(X)| · |Ê_ε(t,ℓ)||η−tk||B(X)−B(Y)| · |ĥ₂(Y)|
  ≤ √2·S_q·C_W·C_{s,σ}·⟨t⟩^{2−κ}·‖Aρ_ε(t)‖_{ℓ²_k}
      ·[ ‖Bĥ₁‖·‖Bĥ₂‖ + (8/7)·λ·‖⟨·⟩^{s/2}Bĥ₁‖·‖⟨·⟩^{s/2}Bĥ₂‖ ]
```

with `C_{s,σ} = profileDerivConst s σ = (9/8)^{σ+1}·max(s,σ+1)` (`eq:P08-core`) and `κ = σ − q`.

**This is the estimate that creates the dissipation term.** The second bracket term exists only
because `lem:P08-split-s` distributes `⟨Y⟩ˢ` *symmetrically* between the two `f`-factors — available
only in Region II, where `eq:P08-regionII-brackets` makes `⟨X⟩` and `⟨Y⟩` comparable
(`rem:P08-why-split`). Its two half-powers land on different arguments of the pairing, which is why
they cost `‖⟨∇⟩^{s/2}B·‖²` and not `‖B·‖²`.

Both summands use `eq:P08-T1` (weight on `H`) with the **same** `H(ℓ) = C_{s,σ}⟨t⟩⟨Z⟩e^{c₀λ⟨Z⟩ˢ}|Ê|`
up to its scalar prefactor, exactly as the tex's proof records ("Throughout, the field factor is the
*same* in both cases"); `eq:P08-field2` at `p = q ∈ [0,σ]` and `θ = c₀ ∈ (0,1)` bounds it, with
`θ = c₀ = s·8^{s−1}` supplied by `LandauDamping.c0_pos` / `c0_lt_one`. Only the two fibre slots
differ: `σ+1` for the `1/⟨Y⟩` summand and `σ+1+s/2` for the `λ/⟨Y⟩^{1−s}` summand. -/
theorem trilinear_T4 {σ s lam C_W γW : ℝ} (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ)
    (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam) (hC_W : 0 < C_W) (hγW : 1 ≤ γW)
    (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (h₁ h₂ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hh₁ : ∀ k, Measurable (h₁ k)) (hh₂ : ∀ k, Measurable (h₂ k)) :
    ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        Set.indicator {η : EuclideanSpace ℝ (Fin d) |
            8 * mixedBracket l (t • latticeToEuclidean l)
              < mixedBracket (k - l) (η - t • latticeToEuclidean l)}
          (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
                * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                    - sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l)|)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
      ≤ ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
              * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
          * ennStreamNormA σ lam s t ρ
          * (ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
                * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)
              + ENNReal.ofReal (8 / 7 * lam)
                * (ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h₁)
                    * ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h₂))) := by
  have hσ : 0 ≤ σ := le_trans (qOrder_nonneg d) hσq
  have hSq0 : (0 : ℝ) ≤ Sq d := (Sq_pos d).le
  have hCs0 : (0 : ℝ) ≤ profileDerivConst s σ := (profileDerivConst_pos hs0 hσ).le
  have hc00 : (0 : ℝ) ≤ s * (8 : ℝ) ^ (s - 1) := (c0_pos hs0).le
  have hc01 : s * (8 : ℝ) ^ (s - 1) ≤ 1 := (c0_lt_one hs0 hs1).le
  have hK0 : (0 : ℝ) ≤ profileDerivConst s σ * jbr t := mul_nonneg hCs0 (jbr_pos t).le
  have hK0' : (0 : ℝ) ≤ 8 / 7 * lam * (profileDerivConst s σ * jbr t) :=
    mul_nonneg (mul_nonneg (by norm_num) hlam) hK0
  -- ▸ summand 1, `eq:P08-T1` at fibre exponent `σ+1`
  have hI : ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (ENNReal.ofReal (profileDerivConst s σ * jbr t)
              * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                        * mixedBracket l (t • latticeToEuclidean l) ^ s))
                  * ‖fieldSymbol W ρ l‖ₑ))
          * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)
          * (ENNReal.ofReal (profileDerivConst s σ * jbr t)
              * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + (qOrder d : ℝ) - σ))
                  * ennStreamNormA σ lam s t ρ)) :=
    tsum_lintegral_l1H_le t h₁ h₂ hh₁ hh₂ _ _
      (ennWeightedL2_field2_le hσ hlam hC_W hγW t ht W ρ hW
        (ENNReal.ofReal (profileDerivConst s σ * jbr t)) hc00 hc01 (qOrder_nonneg d) hσq)
  -- ▸ summand 2, `eq:P08-T1` at fibre exponent `σ+1+s/2`; **the same field atom**
  have hII : ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
        ennGevreyMajorant (σ + 1 + s / 2) lam s h₁ k η
          * (ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
              * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                        * mixedBracket l (t • latticeToEuclidean l) ^ s))
                  * ‖fieldSymbol W ρ l‖ₑ))
          * ennGevreyMajorant (σ + 1 + s / 2) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
      ≤ ENNReal.ofReal (Sq d) * ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h₁)
          * ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h₂)
          * (ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
              * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + (qOrder d : ℝ) - σ))
                  * ennStreamNormA σ lam s t ρ)) :=
    tsum_lintegral_l1H_le t h₁ h₂ hh₁ hh₂ _ _
      (ennWeightedL2_field2_le hσ hlam hC_W hγW t ht W ρ hW
        (ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t)))
        hc00 hc01 (qOrder_nonneg d) hσq)
  -- ▸ the pointwise majorant on the support of the indicator
  have hpt : ∀ (k l : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      Set.indicator {η : EuclideanSpace ℝ (Fin d) |
          8 * mixedBracket l (t • latticeToEuclidean l)
            < mixedBracket (k - l) (η - t • latticeToEuclidean l)}
        (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
          * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
              * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                  - sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l)|)
          * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
        ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal (profileDerivConst s σ * jbr t)
                  * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                        * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                            * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
            + ennGevreyMajorant (σ + 1 + s / 2) lam s h₁ k η
              * (ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
                  * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                        * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                            * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1 + s / 2) lam s h₂ (k - l)
                  (η - t • latticeToEuclidean l) := by
    intro k l η
    refine Set.indicator_apply_le' (fun hη => ?_) (fun _ => zero_le)
    have hZ : mixedBracket l (t • latticeToEuclidean l)
        ≤ 1 / 8 * mixedBracket (k - l) (η - t • latticeToEuclidean l) := by
      have h : 8 * mixedBracket l (t • latticeToEuclidean l)
          < mixedBracket (k - l) (η - t • latticeToEuclidean l) := hη
      linarith
    have hYb : (0 : ℝ) < mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
      mixedBracket_pos _ _
    have hZb0 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l) :=
      (mixedBracket_pos _ _).le
    have hXb0 : (0 : ℝ) ≤ mixedBracket k η ^ (s / 2) :=
      Real.rpow_nonneg (mixedBracket_nonneg k η) _
    have hYb0 : (0 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2) :=
      Real.rpow_nonneg hYb.le _
    have hBY0 : (0 : ℝ)
        ≤ sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l) :=
      sobolevGevreyWeight_nonneg _ _ _ _ _
    have hEc0 : (0 : ℝ) ≤ Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
        * mixedBracket l (t • latticeToEuclidean l) ^ s) := (Real.exp_pos _).le
    -- `lem:P08-core`, the bare-parameter form
    have hcore := abs_sobolevGevreyWeight_sub_commutator_le (d := d) hlam hs0 hs1 hσ t k l η hZ
    -- `lem:P08-Dt`
    have hN : ‖η - t • latticeToEuclidean k‖
        ≤ jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) :=
      norm_sub_smul_le_jbr_mul_mixedBracket_shifted t k l η
    -- `lem:P08-split-s`
    have hsplit : mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s
        ≤ 8 / 7 * (mixedBracket k η ^ (s / 2)
            * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)) :=
      mixedBracket_rpow_split_regionII hs0.le hs1.le t k l η hZ
    -- `⟨Y⟩ˢ·⟨Y⟩^{1−s} = ⟨Y⟩`
    have hYpow : mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s
        * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
        = mixedBracket (k - l) (η - t • latticeToEuclidean l) := by
      have h := Real.rpow_add hYb s (1 - s)
      rw [show s + (1 - s) = (1 : ℝ) by ring, Real.rpow_one] at h
      exact h.symm
    have hp1s : (0 : ℝ)
        < mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s) :=
      Real.rpow_pos_of_pos hYb _
    -- `Ξ ≤ (8/7)λ⟨t⟩⟨X⟩^{s/2}⟨Y⟩^{s/2} + ⟨t⟩`
    have hXi : ‖η - t • latticeToEuclidean k‖
          * (lam / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
            + 1 / mixedBracket (k - l) (η - t • latticeToEuclidean l))
        ≤ 8 / 7 * lam * jbr t * (mixedBracket k η ^ (s / 2)
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))
          + jbr t := by
      have hA : ‖η - t • latticeToEuclidean k‖ * lam
            / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
          ≤ 8 / 7 * lam * jbr t * (mixedBracket k η ^ (s / 2)
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)) := by
        have hstepA : ‖η - t • latticeToEuclidean k‖ * lam
              / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
            ≤ lam * jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s := by
          rw [div_le_iff₀ hp1s]
          have heq : lam * jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s
                * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
              = jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) * lam := by
            rw [mul_assoc (lam * jbr t), hYpow]
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hN hlam
        have hstepB : lam * jbr t
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s
            ≤ 8 / 7 * lam * jbr t * (mixedBracket k η ^ (s / 2)
                * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)) := by
          have h := mul_le_mul_of_nonneg_left hsplit
            (mul_nonneg hlam (jbr_pos t).le)
          calc lam * jbr t * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ s
              ≤ lam * jbr t * (8 / 7 * (mixedBracket k η ^ (s / 2)
                  * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))) := h
            _ = 8 / 7 * lam * jbr t * (mixedBracket k η ^ (s / 2)
                  * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)) := by ring
        exact le_trans hstepA hstepB
      have hB : ‖η - t • latticeToEuclidean k‖
            / mixedBracket (k - l) (η - t • latticeToEuclidean l) ≤ jbr t := by
        rw [div_le_iff₀ hYb]
        exact hN
      calc ‖η - t • latticeToEuclidean k‖
            * (lam / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
              + 1 / mixedBracket (k - l) (η - t • latticeToEuclidean l))
          = ‖η - t • latticeToEuclidean k‖ * lam
              / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
            + ‖η - t • latticeToEuclidean k‖
              / mixedBracket (k - l) (η - t • latticeToEuclidean l) := by ring
        _ ≤ 8 / 7 * lam * jbr t * (mixedBracket k η ^ (s / 2)
                * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))
            + jbr t := add_le_add hA hB
    -- the scalar inequality of `lem:P08-T4`
    have hreal : ‖η - t • latticeToEuclidean k‖
          * |sobolevGevreyWeight (σ + 1) lam s k η
              - sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)|
        ≤ profileDerivConst s σ * jbr t
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                      * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)
            + mixedBracket k η ^ (s / 2)
              * (8 / 7 * lam * (profileDerivConst s σ * jbr t))
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                      * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)
                  * sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l)) := by
      have hpos : (0 : ℝ) ≤ profileDerivConst s σ * mixedBracket l (t • latticeToEuclidean l)
          * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
              * mixedBracket l (t • latticeToEuclidean l) ^ s)
          * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCs0 hZb0) hEc0) hBY0
      calc ‖η - t • latticeToEuclidean k‖
              * |sobolevGevreyWeight (σ + 1) lam s k η
                  - sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l)|
          ≤ ‖η - t • latticeToEuclidean k‖
              * (profileDerivConst s σ * mixedBracket l (t • latticeToEuclidean l)
                  * (lam / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
                      + 1 / mixedBracket (k - l) (η - t • latticeToEuclidean l))
                  * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                      * mixedBracket l (t • latticeToEuclidean l) ^ s)
                  * sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l)) :=
            mul_le_mul_of_nonneg_left hcore (norm_nonneg _)
        _ = (profileDerivConst s σ * mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                    * mixedBracket l (t • latticeToEuclidean l) ^ s)
                * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l))
              * (‖η - t • latticeToEuclidean k‖
                  * (lam / mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (1 - s)
                      + 1 / mixedBracket (k - l) (η - t • latticeToEuclidean l))) := by ring
        _ ≤ (profileDerivConst s σ * mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                    * mixedBracket l (t • latticeToEuclidean l) ^ s)
                * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l))
              * (8 / 7 * lam * jbr t * (mixedBracket k η ^ (s / 2)
                    * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))
                  + jbr t) := mul_le_mul_of_nonneg_left hXi hpos
        _ = profileDerivConst s σ * jbr t
                * (mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                        * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)
              + mixedBracket k η ^ (s / 2)
                * (8 / 7 * lam * (profileDerivConst s σ * jbr t))
                * (mixedBracket l (t • latticeToEuclidean l)
                    * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                        * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)
                    * sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l)) := by ring
    -- lift the scalar inequality into `ℝ≥0∞`, collapsing each summand's `ofReal` product
    have hZE0 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l)
        * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
            * mixedBracket l (t • latticeToEuclidean l) ^ s) := mul_nonneg hZb0 hEc0
    have hP1 : ENNReal.ofReal (profileDerivConst s σ * jbr t
          * (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                  * mixedBracket l (t • latticeToEuclidean l) ^ s))
          * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l))
        = ENNReal.ofReal (profileDerivConst s σ * jbr t)
          * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                  * mixedBracket l (t • latticeToEuclidean l) ^ s))
          * ENNReal.ofReal
              (sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)) := by
      rw [ENNReal.ofReal_mul (mul_nonneg hK0 hZE0), ENNReal.ofReal_mul hK0]
    have hP2 : ENNReal.ofReal (mixedBracket k η ^ (s / 2)
          * (8 / 7 * lam * (profileDerivConst s σ * jbr t))
          * (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                  * mixedBracket l (t • latticeToEuclidean l) ^ s))
          * (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2)
              * sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)))
        = ENNReal.ofReal (mixedBracket k η ^ (s / 2))
          * ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
          * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                  * mixedBracket l (t • latticeToEuclidean l) ^ s))
          * (ENNReal.ofReal
                (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))
              * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
                  (η - t • latticeToEuclidean l))) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hXb0 hK0') hZE0),
        ENNReal.ofReal_mul (mul_nonneg hXb0 hK0'), ENNReal.ofReal_mul hXb0,
        ENNReal.ofReal_mul hYb0]
    have hscalar : ENNReal.ofReal (‖η - t • latticeToEuclidean k‖
          * |sobolevGevreyWeight (σ + 1) lam s k η
              - sobolevGevreyWeight (σ + 1) lam s (k - l) (η - t • latticeToEuclidean l)|)
        ≤ ENNReal.ofReal (profileDerivConst s σ * jbr t)
              * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                      * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
                  (η - t • latticeToEuclidean l))
            + ENNReal.ofReal (mixedBracket k η ^ (s / 2))
              * ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
              * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                      * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * (ENNReal.ofReal
                    (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))
                  * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l))) := by
      rw [← hP1, ← hP2,
        ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg hK0 hZE0) hBY0)
          (mul_nonneg (mul_nonneg (mul_nonneg hXb0 hK0') hZE0) (mul_nonneg hYb0 hBY0))]
      exact ENNReal.ofReal_le_ofReal hreal
    calc ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
                * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                    - sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l)|)
            * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ
        = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal ‖η - t • latticeToEuclidean k‖
                * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                    - sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l)|)
            * (‖fieldSymbol W ρ l‖ₑ
              * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
          rw [← ofReal_norm_eq_enorm (η - t • latticeToEuclidean k)]
          ring
      _ = ennGevreyMajorant (σ + 1) lam s h₁ k η
            * ENNReal.ofReal (‖η - t • latticeToEuclidean k‖
                * |sobolevGevreyWeight (σ + 1) lam s k η
                    - sobolevGevreyWeight (σ + 1) lam s (k - l)
                        (η - t • latticeToEuclidean l)|)
            * (‖fieldSymbol W ρ l‖ₑ
              * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
          rw [ENNReal.ofReal_mul (norm_nonneg (η - t • latticeToEuclidean k))]
      _ ≤ ennGevreyMajorant (σ + 1) lam s h₁ k η
            * (ENNReal.ofReal (profileDerivConst s σ * jbr t)
                  * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                      * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                          * mixedBracket l (t • latticeToEuclidean l) ^ s))
                  * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
                      (η - t • latticeToEuclidean l))
                + ENNReal.ofReal (mixedBracket k η ^ (s / 2))
                  * ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
                  * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                      * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                          * mixedBracket l (t • latticeToEuclidean l) ^ s))
                  * (ENNReal.ofReal
                        (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (s / 2))
                      * ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s (k - l)
                          (η - t • latticeToEuclidean l))))
            * (‖fieldSymbol W ρ l‖ₑ
              * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
          mul_le_mul_left (mul_le_mul_right hscalar _) _
      _ = _ := by
          simp only [ennGevreyMajorant_symbolB, ennGevreyMajorant_bracket_half]
          ring
  -- ▸ `⟨t⟩·⟨t⟩^{1+q−σ} = ⟨t⟩^{2−κ}`
  have hexp : jbr t ^ (1 + (qOrder d : ℝ) - σ) * jbr t
      = jbr t ^ (2 - (σ - (qOrder d : ℝ))) := by
    have h := Real.rpow_add (jbr_pos t) (1 + (qOrder d : ℝ) - σ) 1
    rw [Real.rpow_one, show 1 + (qOrder d : ℝ) - σ + 1 = 2 - (σ - (qOrder d : ℝ)) by ring] at h
    exact h.symm
  have hkap0 : (0 : ℝ) ≤ Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
      * jbr t ^ (2 - (σ - (qOrder d : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hSq0) hC_W.le) hCs0)
      (Real.rpow_nonneg (jbr_pos t).le _)
  have h87 : (0 : ℝ) ≤ 8 / 7 * lam := mul_nonneg (by norm_num) hlam
  -- ▸ the two constants, collapsed
  have hsplit87 : ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
      = ENNReal.ofReal (8 / 7 * lam) * ENNReal.ofReal (profileDerivConst s σ * jbr t) :=
    ENNReal.ofReal_mul h87
  have hc1 : ENNReal.ofReal (Sq d) * ENNReal.ofReal (profileDerivConst s σ * jbr t)
        * ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + (qOrder d : ℝ) - σ))
      = ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
          * jbr t ^ (2 - (σ - (qOrder d : ℝ)))) := by
    rw [← ENNReal.ofReal_mul hSq0, ← ENNReal.ofReal_mul (mul_nonneg hSq0 hK0)]
    congr 1
    rw [← hexp]
    ring
  calc ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          Set.indicator {η : EuclideanSpace ℝ (Fin d) |
              8 * mixedBracket l (t • latticeToEuclidean l)
                < mixedBracket (k - l) (η - t • latticeToEuclidean l)}
            (fun η => ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (‖fieldSymbol W ρ l‖ₑ * ‖η - t • latticeToEuclidean k‖ₑ
                  * ENNReal.ofReal |sobolevGevreyWeight (σ + 1) lam s k η
                      - sobolevGevreyWeight (σ + 1) lam s (k - l)
                          (η - t • latticeToEuclidean l)|)
              * ‖h₂ (k - l) (η - t • latticeToEuclidean l)‖ₑ) η
      ≤ ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
          (ennGevreyMajorant (σ + 1) lam s h₁ k η
                * (ENNReal.ofReal (profileDerivConst s σ * jbr t)
                    * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                          * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                              * mixedBracket l (t • latticeToEuclidean l) ^ s))
                        * ‖fieldSymbol W ρ l‖ₑ))
                * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l)
              + ennGevreyMajorant (σ + 1 + s / 2) lam s h₁ k η
                * (ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
                    * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                          * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                              * mixedBracket l (t • latticeToEuclidean l) ^ s))
                        * ‖fieldSymbol W ρ l‖ₑ))
                * ennGevreyMajorant (σ + 1 + s / 2) lam s h₂ (k - l)
                    (η - t • latticeToEuclidean l)) :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun l => lintegral_mono (hpt k l)
    _ = (∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
            ennGevreyMajorant (σ + 1) lam s h₁ k η
              * (ENNReal.ofReal (profileDerivConst s σ * jbr t)
                  * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                        * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                            * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1) lam s h₂ (k - l) (η - t • latticeToEuclidean l))
          + ∑' k : Fin d → ℤ, ∑' l : Fin d → ℤ, ∫⁻ η,
            ennGevreyMajorant (σ + 1 + s / 2) lam s h₁ k η
              * (ENNReal.ofReal (8 / 7 * lam * (profileDerivConst s σ * jbr t))
                  * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                        * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam
                            * mixedBracket l (t • latticeToEuclidean l) ^ s))
                      * ‖fieldSymbol W ρ l‖ₑ))
              * ennGevreyMajorant (σ + 1 + s / 2) lam s h₂ (k - l)
                  (η - t • latticeToEuclidean l) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun k => ?_
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun l => ?_
        refine lintegral_add_left ?_ _
        exact ((measurable_ennGevreyMajorant _ _ _ (hh₁ k)).mul measurable_const).mul
          ((measurable_ennGevreyMajorant _ _ _ (hh₂ (k - l))).comp
            (measurable_id.sub_const _))
    _ ≤ _ := add_le_add hI hII
    _ = ENNReal.ofReal (Real.sqrt 2 * Sq d * C_W * profileDerivConst s σ
              * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
          * ennStreamNormA σ lam s t ρ
          * (ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₁)
                * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s h₂)
              + ENNReal.ofReal (8 / 7 * lam)
                * (ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h₁)
                    * ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s h₂))) := by
        rw [mul_add, hsplit87, ← hc1]
        ring

end LandauDamping.Nonlinear
