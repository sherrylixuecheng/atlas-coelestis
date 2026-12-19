import Mathlib
import LandauDamping.Gevrey.Background.Field
import LandauDamping.Gevrey.Nonlinear.Constants
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.EnnEstimate

/-!
# P08 slice 5, items 45–48 — the field conversion `lem:P08-field` and `lem:P08-fieldsum`

`lem:P08-field` (`eq:P08-field`, `eq:P08-field2`, `eq:P08-field3`) and the summability half of
`lem:P08-fieldsum` (`eq:P08-fieldsum`) of
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`.

This is the layer that converts a *field* factor `|Ê_ε(t,ℓ)|` — which is what the trilinear
integrand carries — into a *density* factor `|Aρ_ε(t,ℓ)|`, which is what `thm:P08-main`'s
right-hand side is stated in. Every one of the four trilinear estimates uses exactly one of the
three bounds below to control its `H`-factor.

## `ℓ ≠ 0`, and where it is spelled

The pointwise conversion `field_conversion` (`eq:P08-field`) carries `hℓ : ℓ ≠ 0` as an **explicit
hypothesis**, identically to `Regions.lean`'s `jbr_le_mixedBracket_onLine`, whose `⟨t⟩ ≤ ⟨Z⟩` step
is the one place the hypothesis is spent and the sole source of the `⟨t⟩^{−κ}` refund
(`rem:P08-ellnonzero`, `rem:P08-two-t`).

The `ℓ²_ℓ` forms below sum over **all** of `ℤ^d` where the tex writes `ℓ ∈ 𝒦*`. That is not a
weakening and not a hypothesis: `Ê_ε(t,0) = 0` identically, because
`fieldSymbol W ρ 0` carries the factor `latticeNorm 0 = 0` (`norm_fieldSymbol`), so the zero mode of
every left-hand side here vanishes and the two sums are **equal**. It is discharged as a case split
inside each proof, never as a `ρ 0 = 0` hypothesis on some statements and a subtype sum on others.

## The density norm in `ℝ≥0∞`

Gate **G6-A** puts the whole trilinear layer in `ℝ≥0∞`, so the `‖Aρ_ε(t)‖_{ℓ²_k}` that appears on
the right of `eq:P08-field2`/`eq:P08-field3` must be the `ℝ≥0∞` norm `ennStreamNormA` and not
`ENNReal.ofReal (streamNormA …)`: the latter is `0` on a non-square-summable density, which would
make the bound false. `ennStreamNormA_ne_top_and_eq` is the bridge, and it puts `≠ ⊤` in
**conclusion** position — the `toReal ⊤ = 0` trap.

**Index set, recorded.** `ennStreamNormA` and `streamNormA` sum over all of `ℤ^d`, where
`eq:P08-Arho` writes `k ∈ 𝒦*`. This enlarges the right-hand side, so every consumer is a fortiori
true; it is the repo's standing convention and the same divergence `LBL-P07-F4` already tracks for
`streamNormA`.

## Item 49 is **not** landed here

Blueprint item 49 (`E_ε(t,·) ∈ C¹(𝕋^d)` and the pullback bound) is reported as a blueprint defect,
not formalized: see the module page. Its `C¹` clause is not a re-export — the repo has continuity
of `fieldOfCoeff` on `UnitAddTorus (Fin d)` but no differentiability theory there, and the `C^∞`
theory it would reuse (`field_component_contDiff`, `pullbackField_WNinf_bound`) is stated for the
*different* construction `field ε W a t` on `X d`. Nothing in R2 consumes item 49.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-field` (`eq:P08-field`,
`eq:P08-field2`, `eq:P08-field3`), `lem:P08-fielddens` (`eq:P08-fielddens`), `lem:P08-fieldsum`
(`eq:P08-fieldsum`).
-/

namespace LandauDamping.Nonlinear

open CylinderFourier LandauDamping LandauDamping.Background MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-! ## The density norm `‖Aρ_ε(t)‖_{ℓ²_k}` in `ℝ≥0∞` -/

/-- **`eq:P08-Arho`, the `ℝ≥0∞` density norm.** `‖Aρ_ε(t)‖_{ℓ²_k}` as an element of `[0,∞]`:

`ennStreamNormA σ λ s t ρ = (∑'_k (A(t,k,tk)·|ρ̂(k)|)²)^{1/2}`.

Total — no summability hypothesis, `⊤` on a non-square-summable density. That is what makes the
`ℓ²` field bounds below unconditional, where the real-valued `streamNormA` would silently read `0`.

**Index set:** all of `ℤ^d`, where `eq:P08-Arho` writes `𝒦*`; see the module docstring. -/
noncomputable def ennStreamNormA (σ lam s t : ℝ) (ρ : (Fin d → ℤ) → ℂ) : ℝ≥0∞ :=
  ennL2 fun k => ENNReal.ofReal (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k))
    * ‖ρ k‖ₑ

/-- **Bridge to the real `streamNormA`.** On a square-summable density the `ℝ≥0∞` norm is finite and
is `ENNReal.ofReal (streamNormA …)`.

⚠️ `≠ ⊤` is in the **conclusion**, conjoined with the identity. Without it the identity alone is
useless downstream: `streamNormA` is a `Real.sqrt` of a `tsum` and a consumer converting back has to
rule out `⊤` from the same lemma, not from a docstring (`AGENTS.md`'s `toReal ⊤ = 0` trap). -/
theorem ennStreamNormA_ne_top_and_eq (σ lam s t : ℝ) (ρ : (Fin d → ℤ) → ℂ)
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤ ∧
      ennStreamNormA σ lam s t ρ = ENNReal.ofReal (streamNormA σ lam s t ρ) := by
  have h0 : ∀ k : Fin d → ℤ,
      (0 : ℝ) ≤ (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2 :=
    fun k => sq_nonneg _
  have hterm : ∀ k : Fin d → ℤ,
      (ENNReal.ofReal (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k)) * ‖ρ k‖ₑ) ^ 2
        = ENNReal.ofReal
            ((sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2) := by
    intro k
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (sobolevGevreyWeight_nonneg _ _ _ _ _),
      ← ENNReal.ofReal_pow
        (mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _))]
  have hval : ennStreamNormA σ lam s t ρ = ENNReal.ofReal (streamNormA σ lam s t ρ) := by
    rw [ennStreamNormA, ennL2, tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg h0 hρ,
      streamNormA, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg h0) (by norm_num)]
    norm_num
  exact ⟨by rw [hval]; exact ENNReal.ofReal_ne_top, hval⟩

/-! ## Item 45 — `lem:P08-field`, `eq:P08-field` -/

set_option linter.unusedVariables false in
/-- **`lem:P08-field` (`eq:P08-field`), the pointwise field conversion.** For `ℓ ≠ 0`,
`0 ≤ θ ≤ 1` and `0 ≤ p ≤ σ`, with `Z = (ℓ, tℓ)`,

`⟨ℓ⟩^p ⟨Z⟩ e^{θλ⟨Z⟩ˢ} |Ê_ε(t,ℓ)| ≤ √2·C_W·⟨t⟩^{1+p−σ}·(A(t,ℓ,tℓ)·|ρ̂(ℓ)|)`,

with `A = sobolevGevreyWeight σ λ s` and `⟨t⟩ = jbr t`. The constant is `√2·C_W` and the exponent
`1 + p − σ` verbatim; `Real.rpow` throughout, since `p` and `σ` are Sobolev exponents.

Regime: `0 ≤ σ`, `0 ≤ λ`, `0 < C_W`, `1 ≤ γ_W`, `0 ≤ t`, `ℓ ≠ 0`, and the `ass:P08-W` mode bound at
that single `ℓ`.

Proof, exactly the tex's four steps: `⟨ℓ⟩ ≤ ⟨Z⟩` raises to `p ≥ 0`; `θ ≤ 1` and `λ ≥ 0` give
`e^{θλ⟨Z⟩ˢ} ≤ e^{λ⟨Z⟩ˢ}`; the product is then `⟨Z⟩^{p−σ}·B(t,Z)` with `B = sobolevGevreyWeight
(σ+1) λ s`, and `symbolB_onLine_mul_field_le` (`lem:P08-fielddens`) converts `B(Z)|Ê|`; finally
`p − σ ≤ 0` and `⟨t⟩ ≤ ⟨Z⟩` (`mixedBracket_onLine_rpow_le_jbr_rpow`, **the one use of `ℓ ≠ 0`**)
replace `⟨Z⟩^{p−σ}` by `⟨t⟩^{p−σ}`.

`hθ0 : 0 ≤ θ` is carried because `lem:P08-field` states `θ ∈ [0,1]` and every consumer already
holds it, but it is **not consumed**: only `θ ≤ 1`, `0 ≤ λ` and `⟨Z⟩ˢ ≥ 0` enter the exponential
comparison. Hence the local `linter.unusedVariables` suppression, as on
`Regions.lean`'s `profileDerivConst_pos`. -/
theorem field_conversion {σ s lam C_W γW : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t)
    {ℓ : Fin d → ℤ} (hℓ : ℓ ≠ 0) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ‖W ℓ‖ ≤ C_W * latticeNorm ℓ ^ (-(1 + γW)))
    {θ p : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp0 : 0 ≤ p) (hpσ : p ≤ σ) :
    latticeBracket ℓ ^ p * mixedBracket ℓ (t • latticeToEuclidean ℓ)
        * Real.exp (θ * lam * mixedBracket ℓ (t • latticeToEuclidean ℓ) ^ s)
        * ‖fieldSymbol W ρ ℓ‖
      ≤ Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ)
          * (sobolevGevreyWeight σ lam s ℓ (t • latticeToEuclidean ℓ) * ‖ρ ℓ‖) := by
  set Z : ℝ := mixedBracket ℓ (t • latticeToEuclidean ℓ) with hZdef
  have hZpos : 0 < Z := mixedBracket_pos _ _
  have hEnn : (0 : ℝ) ≤ ‖fieldSymbol W ρ ℓ‖ := norm_nonneg _
  have hbrkZ : latticeBracket ℓ ≤ Z := latticeBracket_le_mixedBracket ℓ _
  have hbrk0 : (0 : ℝ) ≤ latticeBracket ℓ := mixedBracket_nonneg ℓ _
  -- `⟨ℓ⟩^p ≤ ⟨Z⟩^p`
  have hstep1 : latticeBracket ℓ ^ p ≤ Z ^ p := Real.rpow_le_rpow hbrk0 hbrkZ hp0
  -- `e^{θλ⟨Z⟩ˢ} ≤ e^{λ⟨Z⟩ˢ}`
  have hstep2 : Real.exp (θ * lam * Z ^ s) ≤ Real.exp (lam * Z ^ s) := by
    refine Real.exp_le_exp.mpr ?_
    have hZs : (0 : ℝ) ≤ Z ^ s := Real.rpow_nonneg hZpos.le _
    nlinarith [mul_nonneg hlam hZs]
  -- `⟨Z⟩^p·⟨Z⟩·e^{λ⟨Z⟩ˢ} = ⟨Z⟩^{p−σ}·B(t,Z)`
  have hsplit : Z ^ p * Z * Real.exp (lam * Z ^ s)
      = Z ^ (p - σ) * sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) := by
    rw [sobolevGevreyWeight, ← hZdef, ← mul_assoc, ← Real.rpow_add hZpos]
    rw [show p - σ + (σ + 1) = p + 1 by ring, Real.rpow_add hZpos p 1, Real.rpow_one]
  -- `lem:P08-fielddens`
  have hdens := symbolB_onLine_mul_field_le (d := d) (σ := σ) (s := s) (lam := lam)
    hσ hlam hC_W hγW t ht hℓ W ρ hW
  rw [← jbr_real] at hdens
  -- `⟨Z⟩^{p−σ} ≤ ⟨t⟩^{p−σ}`, the one use of `ℓ ≠ 0`
  have hrefund : Z ^ (p - σ) ≤ jbr t ^ (p - σ) :=
    mixedBracket_onLine_rpow_le_jbr_rpow t hℓ (by linarith)
  have hZps0 : (0 : ℝ) ≤ Z ^ (p - σ) := Real.rpow_nonneg hZpos.le _
  have hB0 : (0 : ℝ) ≤ sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ) *
      ‖fieldSymbol W ρ ℓ‖ := mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) hEnn
  have hArho0 : (0 : ℝ) ≤ sobolevGevreyWeight σ lam s ℓ (t • latticeToEuclidean ℓ) * ‖ρ ℓ‖ :=
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  have hconst0 : (0 : ℝ) ≤ Real.sqrt 2 * C_W :=
    mul_nonneg (Real.sqrt_nonneg 2) hC_W.le
  calc latticeBracket ℓ ^ p * Z * Real.exp (θ * lam * Z ^ s) * ‖fieldSymbol W ρ ℓ‖
      ≤ Z ^ p * Z * Real.exp (lam * Z ^ s) * ‖fieldSymbol W ρ ℓ‖ := by
        have h1 : latticeBracket ℓ ^ p * Z ≤ Z ^ p * Z :=
          mul_le_mul_of_nonneg_right hstep1 hZpos.le
        have h2 : latticeBracket ℓ ^ p * Z * Real.exp (θ * lam * Z ^ s)
            ≤ Z ^ p * Z * Real.exp (lam * Z ^ s) := by
          refine mul_le_mul h1 hstep2 (Real.exp_pos _).le ?_
          exact mul_nonneg (Real.rpow_nonneg hZpos.le _) hZpos.le
        exact mul_le_mul_of_nonneg_right h2 hEnn
    _ = Z ^ (p - σ)
          * (sobolevGevreyWeight (σ + 1) lam s ℓ (t • latticeToEuclidean ℓ)
              * ‖fieldSymbol W ρ ℓ‖) := by rw [← mul_assoc, ← hsplit]
    _ ≤ Z ^ (p - σ) * (Real.sqrt 2 * C_W * jbr t
          * (sobolevGevreyWeight σ lam s ℓ (t • latticeToEuclidean ℓ) * ‖ρ ℓ‖)) :=
        mul_le_mul_of_nonneg_left hdens hZps0
    _ ≤ jbr t ^ (p - σ) * (Real.sqrt 2 * C_W * jbr t
          * (sobolevGevreyWeight σ lam s ℓ (t • latticeToEuclidean ℓ) * ‖ρ ℓ‖)) := by
        refine mul_le_mul_of_nonneg_right hrefund ?_
        have : (0 : ℝ) ≤ Real.sqrt 2 * C_W * jbr t :=
          mul_nonneg hconst0 (jbr_pos t).le
        exact mul_nonneg this hArho0
    _ = Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ)
          * (sobolevGevreyWeight σ lam s ℓ (t • latticeToEuclidean ℓ) * ‖ρ ℓ‖) := by
        rw [show (1 : ℝ) + p - σ = (p - σ) + 1 by ring,
          Real.rpow_add (jbr_pos t) (p - σ) 1, Real.rpow_one]
        ring

/-! ## The zero mode of the field vanishes -/

/-- `Ê_ε(t,0) = 0`: `fieldSymbol` carries the factor `|ℓ|`, which vanishes at `ℓ = 0`. This is what
makes every `ℓ²_ℓ` bound below hold over the **full** lattice, so the punctured `∑_{ℓ∈𝒦*}` of the
tex and the full `∑_{ℓ∈ℤ^d}` here are equal rather than merely comparable. -/
theorem enorm_fieldSymbol_zero (W ρ : (Fin d → ℤ) → ℂ) :
    ‖fieldSymbol W ρ (0 : Fin d → ℤ)‖ₑ = 0 := by
  rw [← ofReal_norm_eq_enorm, norm_fieldSymbol, latticeNorm_zero, zero_mul, zero_mul,
    ENNReal.ofReal_zero]

/-! ## Items 46 and 47 — `eq:P08-field2` and `eq:P08-field3`, in `ℝ≥0∞`

Both are stated with the `⟨ℓ⟩^p` factor supplied by `ennWeightedL2 p` and an arbitrary `ℝ≥0∞`
prefactor `C`, which is exactly how `lem:P08-T0`–`lem:P08-T4` apply them: the `H`-factor of each
trilinear estimate is a constant times one of these two atoms, and what the estimate needs is the
constant's weighted `ℓ²` mass. -/

/-- **`lem:P08-fielddens` (`eq:P08-fielddens`) in `ℓ²_ℓ` form.**

`‖C·B(t,Z)·Ê_ε(t,·)‖_{ℓ²_ℓ} ≤ C·√2·C_W·⟨t⟩·‖Aρ_ε(t)‖_{ℓ²_k}`

with `B = sobolevGevreyWeight (σ+1) λ s`. This is the `H`-factor bound of `lem:P08-T0`'s Region I
and of `lem:P08-T2`; the tex uses `lem:P08-fielddens` directly there rather than `eq:P08-field2`,
because in Region I the weight sits on `G` and `H` enters with its *plain* `ℓ²` norm. -/
theorem ennL2_fielddens_le {σ s lam C_W γW : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (C : ℝ≥0∞) :
    ennL2 (fun l : Fin d → ℤ => C
        * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
            * ‖fieldSymbol W ρ l‖ₑ))
      ≤ C * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t) * ennStreamNormA σ lam s t ρ) := by
  have hpt : ∀ l : Fin d → ℤ,
      ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
          * ‖fieldSymbol W ρ l‖ₑ
        ≤ ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t)
            * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
                * ‖ρ l‖ₑ) := by
    intro l
    by_cases hl : l = 0
    · subst hl
      rw [enorm_fieldSymbol_zero, mul_zero]
      exact zero_le
    · have hreal := symbolB_onLine_mul_field_le (d := d) (σ := σ) (s := s) (lam := lam)
        hσ hlam hC_W hγW t ht hl W ρ (hW l hl)
      rw [← jbr_real] at hreal
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
        ← ENNReal.ofReal_mul (sobolevGevreyWeight_nonneg _ _ _ _ _),
        ← ENNReal.ofReal_mul (sobolevGevreyWeight_nonneg _ _ _ _ _),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC_W.le)
          (jbr_pos t).le : (0:ℝ) ≤ Real.sqrt 2 * C_W * jbr t)]
      exact ENNReal.ofReal_le_ofReal hreal
  calc ennL2 (fun l : Fin d → ℤ => C
          * (ENNReal.ofReal (sobolevGevreyWeight (σ + 1) lam s l (t • latticeToEuclidean l))
              * ‖fieldSymbol W ρ l‖ₑ))
      ≤ ennL2 (fun l : Fin d → ℤ => C * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t)
          * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
              * ‖ρ l‖ₑ))) :=
        ennL2_mono fun l => mul_le_mul_right (hpt l) _
    _ = C * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t) * ennStreamNormA σ lam s t ρ) := by
        rw [show (fun l : Fin d → ℤ => C * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t)
              * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
                  * ‖ρ l‖ₑ)))
            = fun l : Fin d → ℤ => (C * ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t))
              * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
                  * ‖ρ l‖ₑ) from funext fun l => by ring,
          ennL2_const_mul, ennStreamNormA, mul_assoc]

/-- **`lem:P08-field`, `eq:P08-field2` in `ℝ≥0∞`.** For `0 ≤ p ≤ σ` and `0 ≤ θ ≤ 1`,

`‖⟨ℓ⟩^p·C·⟨Z⟩e^{θλ⟨Z⟩ˢ}·Ê_ε(t,·)‖_{ℓ²_ℓ} ≤ C·√2·C_W·⟨t⟩^{1+p−σ}·‖Aρ_ε(t)‖_{ℓ²_k}`.

The `⟨ℓ⟩^p` factor is carried by `ennWeightedL2 p`, and `C` is an arbitrary `ℝ≥0∞` prefactor: this
is the shape `lem:P08-T3` (at `θ = 0`, `C = 8⟨t⟩`) and `lem:P08-T4` (at `θ = c₀`,
`C = C_{s,σ}⟨t⟩`) consume.

Pointwise `field_conversion` off the zero mode, `enorm_fieldSymbol_zero` at it, then `ennL2_mono`
and `ennL2_const_mul`. **No summability hypothesis** — both sides live in `[0,∞]`. -/
theorem ennWeightedL2_field2_le {σ s lam C_W γW : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (C : ℝ≥0∞) {θ p : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp0 : 0 ≤ p) (hpσ : p ≤ σ) :
    ennWeightedL2 p (fun l : Fin d → ℤ => C
        * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
            * ‖fieldSymbol W ρ l‖ₑ))
      ≤ C * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ))
          * ennStreamNormA σ lam s t ρ) := by
  have hpt : ∀ l : Fin d → ℤ,
      ENNReal.ofReal (latticeBracket l ^ p)
          * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * ‖fieldSymbol W ρ l‖ₑ)
        ≤ ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ))
            * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
                * ‖ρ l‖ₑ) := by
    intro l
    by_cases hl : l = 0
    · subst hl
      rw [enorm_fieldSymbol_zero, mul_zero, mul_zero]
      exact zero_le
    · have hreal := field_conversion (d := d) (s := s) hσ hlam hC_W hγW t ht hl W ρ (hW l hl)
        hθ0 hθ1 hp0 hpσ
      have hw0 : (0 : ℝ) ≤ mixedBracket l (t • latticeToEuclidean l)
          * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s) :=
        mul_nonneg (mixedBracket_nonneg _ _) (Real.exp_pos _).le
      have hlb0 : (0 : ℝ) ≤ latticeBracket l ^ p :=
        Real.rpow_nonneg (mixedBracket_nonneg l _) _
      have hκ0 : (0 : ℝ) ≤ Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hC_W.le)
          (Real.rpow_nonneg (jbr_pos t).le _)
      have hA0 : (0 : ℝ) ≤ sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) :=
        sobolevGevreyWeight_nonneg _ _ _ _ _
      have hL : ENNReal.ofReal (latticeBracket l ^ p)
            * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ‖fieldSymbol W ρ l‖ₑ)
          = ENNReal.ofReal (latticeBracket l ^ p
              * (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * ‖fieldSymbol W ρ l‖) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hlb0 hw0), ENNReal.ofReal_mul hlb0,
          ofReal_norm_eq_enorm]
        ring
      have hR : ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ))
            * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
                * ‖ρ l‖ₑ)
          = ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ)
              * (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * ‖ρ l‖)) := by
        rw [ENNReal.ofReal_mul hκ0, ENNReal.ofReal_mul hA0, ofReal_norm_eq_enorm]
      rw [hL, hR]
      refine ENNReal.ofReal_le_ofReal ?_
      calc latticeBracket l ^ p * (mixedBracket l (t • latticeToEuclidean l)
            * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
            * ‖fieldSymbol W ρ l‖
          = latticeBracket l ^ p * mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)
              * ‖fieldSymbol W ρ l‖ := by ring
        _ ≤ Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ)
              * (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * ‖ρ l‖) := hreal
  rw [ennWeightedL2,
    show (fun l : Fin d → ℤ => ENNReal.ofReal (latticeBracket l ^ p) * (C
            * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ‖fieldSymbol W ρ l‖ₑ)))
        = fun l : Fin d → ℤ => C * (ENNReal.ofReal (latticeBracket l ^ p)
            * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ‖fieldSymbol W ρ l‖ₑ)) from funext fun l => by ring,
    ennL2_const_mul]
  refine mul_le_mul_right ?_ _
  calc ennL2 (fun l : Fin d → ℤ => ENNReal.ofReal (latticeBracket l ^ p)
          * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * ‖fieldSymbol W ρ l‖ₑ))
      ≤ ennL2 (fun l : Fin d → ℤ =>
          ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ))
            * (ENNReal.ofReal (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l))
                * ‖ρ l‖ₑ)) := ennL2_mono hpt
    _ = ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (1 + p - σ)) * ennStreamNormA σ lam s t ρ := by
        rw [ennL2_const_mul, ennStreamNormA]

/-- **`lem:P08-field`, `eq:P08-field3` in `ℝ≥0∞`.** For `1 ≤ p ≤ σ+1` and `0 ≤ θ ≤ 1`,

`‖⟨ℓ⟩^p·C·e^{θλ⟨Z⟩ˢ}·Ê_ε(t,·)‖_{ℓ²_ℓ} ≤ C·√2·C_W·⟨t⟩^{p−σ}·‖Aρ_ε(t)‖_{ℓ²_k}`

— one bracket fewer on the left and one power of `⟨t⟩` fewer on the right. This is the shape
`lem:P08-T0`'s Region II consumes, at `p = q ∈ [1,σ+1]`, `θ = 1`, `C = (9/8)^{σ+1}`.

Proof, as in the tex: `⟨ℓ⟩^p ≤ ⟨ℓ⟩^{p−1}⟨Z⟩` (from `⟨ℓ⟩ ≤ ⟨Z⟩` and `p − 1 ≥ 0`), then
`eq:P08-field2` at `p − 1 ∈ [0,σ]`, whose exponent `1 + (p−1) − σ` is `p − σ`. -/
theorem ennWeightedL2_field3_le {σ s lam C_W γW : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (ht : 0 ≤ t) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (C : ℝ≥0∞) {θ p : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp1 : 1 ≤ p) (hpσ : p ≤ σ + 1) :
    ennWeightedL2 p (fun l : Fin d → ℤ => C
        * (ENNReal.ofReal
              (Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
            * ‖fieldSymbol W ρ l‖ₑ))
      ≤ C * (ENNReal.ofReal (Real.sqrt 2 * C_W * jbr t ^ (p - σ))
          * ennStreamNormA σ lam s t ρ) := by
  -- `⟨ℓ⟩^p·e^{θλ⟨Z⟩ˢ} ≤ ⟨ℓ⟩^{p−1}·(⟨Z⟩·e^{θλ⟨Z⟩ˢ})`
  have hpt : ∀ l : Fin d → ℤ,
      ENNReal.ofReal (latticeBracket l ^ p)
          * (C * (ENNReal.ofReal
                (Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
              * ‖fieldSymbol W ρ l‖ₑ))
        ≤ ENNReal.ofReal (latticeBracket l ^ (p - 1))
            * (C * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ‖fieldSymbol W ρ l‖ₑ)) := by
    intro l
    have hbrk0 : (0 : ℝ) < latticeBracket l := mixedBracket_pos l _
    have hZ : latticeBracket l ≤ mixedBracket l (t • latticeToEuclidean l) :=
      latticeBracket_le_mixedBracket l _
    have hstep : latticeBracket l ^ p
        ≤ latticeBracket l ^ (p - 1) * mixedBracket l (t • latticeToEuclidean l) := by
      have hsplit : latticeBracket l ^ p = latticeBracket l ^ (p - 1) * latticeBracket l := by
        have h := Real.rpow_add hbrk0 (p - 1) 1
        rw [Real.rpow_one, show p - 1 + 1 = p by ring] at h
        exact h
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hbrk0.le _)
    have hexp0 : (0 : ℝ) ≤ Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s) :=
      (Real.exp_pos _).le
    have hmono : ENNReal.ofReal (latticeBracket l ^ p)
        * ENNReal.ofReal (Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
          ≤ ENNReal.ofReal (latticeBracket l ^ (p - 1))
            * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hbrk0.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hbrk0.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc latticeBracket l ^ p
            * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)
          ≤ latticeBracket l ^ (p - 1) * mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s) :=
            mul_le_mul_of_nonneg_right hstep hexp0
        _ = latticeBracket l ^ (p - 1) * (mixedBracket l (t • latticeToEuclidean l)
              * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)) := by ring
    calc ENNReal.ofReal (latticeBracket l ^ p)
            * (C * (ENNReal.ofReal
                  (Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ‖fieldSymbol W ρ l‖ₑ))
        = (ENNReal.ofReal (latticeBracket l ^ p)
            * ENNReal.ofReal
                (Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (C * ‖fieldSymbol W ρ l‖ₑ) := by ring
      _ ≤ (ENNReal.ofReal (latticeBracket l ^ (p - 1))
            * ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s)))
            * (C * ‖fieldSymbol W ρ l‖ₑ) := mul_le_mul_left hmono _
      _ = ENNReal.ofReal (latticeBracket l ^ (p - 1))
            * (C * (ENNReal.ofReal (mixedBracket l (t • latticeToEuclidean l)
                  * Real.exp (θ * lam * mixedBracket l (t • latticeToEuclidean l) ^ s))
                * ‖fieldSymbol W ρ l‖ₑ)) := by ring
  have hfield2 := ennWeightedL2_field2_le (d := d) (s := s) hσ hlam hC_W hγW t ht W ρ hW C
    hθ0 hθ1 (by linarith : (0:ℝ) ≤ p - 1) (by linarith : p - 1 ≤ σ)
  have hexp : (1 : ℝ) + (p - 1) - σ = p - σ := by ring
  rw [hexp] at hfield2
  refine le_trans (ennL2_mono hpt) hfield2

/-! ## Item 48 — `lem:P08-fieldsum`, `eq:P08-fieldsum` -/

/-- **`lem:P08-fieldsum` (`eq:P08-fieldsum`), the summability clause.** If `2σ > d + 2` — written
`(d:ℝ)/2 < σ − 1`, which is the same inequality — then

`∑_ℓ ⟨ℓ⟩·‖Ê_ε(t,ℓ)‖ ≤ C_W·(∑_ℓ ⟨ℓ⟩^{2−2σ})^{1/2}·‖Aρ_ε(t)‖_{ℓ²_k} < ∞`,

the constant being `C_W · latticeBracketConst d (σ−1)`; note
`(∑_ℓ ⟨ℓ⟩^{-2(σ-1)})^{1/2} = latticeBracketConst d (σ−1)`, so the exponent `2 − 2σ` of the tex is
transcribed exactly. Both the `Summable` conclusion and the bound are returned, because
`ass:P08-S`'s hypothesis is the finiteness and `lem:P08-annih` consumes it.

This is P07's `field_l1_le` carrying one extra bracket, exactly as the tex says ("Exactly as P07
Lemma `lem:P07-field-l1`, carrying one extra bracket"): the same weighted `ℓ¹ ⊆ ℓ²` embedding, run
at weight `⟨ℓ⟩^{σ−1}` instead of `⟨ℓ⟩^σ`, against the family `⟨ℓ⟩‖Ê(ℓ)‖`.

Regime: `(d:ℝ)/2 < σ − 1`, `0 ≤ λ`, `0 < C_W`, `1 ≤ γ_W`, `ass:P08-W`, and the source's own
`‖Aρ_ε(t)‖_{ℓ²_k} < ∞` as the explicit summability hypothesis `hρ` — load-bearing, since
`streamNormA` is a `tsum` and hence `0` on a non-summable family. -/
theorem field_l1_le_one_bracket {σ s lam C_W γW : ℝ} (hσd : (d : ℝ) / 2 < σ - 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (t : ℝ) (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (hρ : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2) :
    Summable (fun l : Fin d → ℤ => latticeBracket l * ‖fieldSymbol W ρ l‖) ∧
      ∑' l : Fin d → ℤ, latticeBracket l * ‖fieldSymbol W ρ l‖
        ≤ C_W * latticeBracketConst d (σ - 1) * streamNormA σ lam s t ρ := by
  have hσ : 0 ≤ σ := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  -- the ℂ-valued carrier of the real family `⟨ℓ⟩‖Ê(·)‖`
  set H : (Fin d → ℤ) → ℂ := fun l => ((latticeBracket l * ‖fieldSymbol W ρ l‖ : ℝ) : ℂ) with hHdef
  have hHnorm : ∀ l, ‖H l‖ = latticeBracket l * ‖fieldSymbol W ρ l‖ := by
    intro l
    rw [hHdef]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (mixedBracket_nonneg l _) (norm_nonneg _))
  -- `⟨ℓ⟩^{σ−1}·⟨ℓ⟩ = ⟨ℓ⟩^σ`, so the weighted summand is P07's with the same weight
  have hmerge : ∀ l : Fin d → ℤ,
      latticeBracket l ^ (σ - 1) * ‖H l‖ = latticeBracket l ^ σ * ‖fieldSymbol W ρ l‖ := by
    intro l
    have hb : (0 : ℝ) < latticeBracket l := mixedBracket_pos l _
    rw [hHnorm, ← mul_assoc]
    congr 1
    have h := Real.rpow_add hb (σ - 1) 1
    rw [Real.rpow_one, show σ - 1 + 1 = σ by ring] at h
    exact h.symm
  have hdom : ∀ l : Fin d → ℤ, (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2
      ≤ C_W ^ 2 * (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * ‖ρ l‖) ^ 2 := by
    intro l
    have h1 : latticeBracket l ^ (σ - 1) * ‖H l‖
        ≤ sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * (C_W * ‖ρ l‖) := by
      rw [hmerge l]
      refine mul_le_mul (latticeBracket_rpow_le_sobolevGevreyWeight_onLine hσ hlam t l)
        (norm_fieldSymbol_le_mul_norm hC_W hγW W ρ hW l) (norm_nonneg _)
        (sobolevGevreyWeight_nonneg _ _ _ _ _)
    have h0 : 0 ≤ latticeBracket l ^ (σ - 1) * ‖H l‖ :=
      mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg _ _) _) (norm_nonneg _)
    calc (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2
        ≤ (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * (C_W * ‖ρ l‖)) ^ 2 := by
          nlinarith [h0, h1]
      _ = C_W ^ 2 * (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * ‖ρ l‖) ^ 2 := by
          ring
  have hHsum : Summable fun l : Fin d → ℤ => (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2 :=
    (hρ.mul_left (C_W ^ 2)).of_nonneg_of_le (fun l => sq_nonneg _) hdom
  obtain ⟨hsummable, hbound⟩ := weighted_l1_le_latticeBracketConst_mul_l2 hσd H hHsum
  refine ⟨by simpa only [hHnorm] using hsummable, ?_⟩
  have hsq : Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2)
      ≤ C_W * streamNormA σ lam s t ρ := by
    have hle : (∑' l : Fin d → ℤ, (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2)
        ≤ C_W ^ 2 * ∑' l : Fin d → ℤ,
            (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * ‖ρ l‖) ^ 2 := by
      rw [← tsum_mul_left]
      exact hHsum.tsum_le_tsum hdom (hρ.mul_left (C_W ^ 2))
    calc Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2)
        ≤ Real.sqrt (C_W ^ 2 * ∑' l : Fin d → ℤ,
            (sobolevGevreyWeight σ lam s l (t • latticeToEuclidean l) * ‖ρ l‖) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = C_W * streamNormA σ lam s t ρ := by
          rw [Real.sqrt_mul (sq_nonneg C_W), Real.sqrt_sq hC_W.le, streamNormA]
  calc ∑' l : Fin d → ℤ, latticeBracket l * ‖fieldSymbol W ρ l‖
      = ∑' l : Fin d → ℤ, ‖H l‖ := by simp only [hHnorm]
    _ ≤ latticeBracketConst d (σ - 1)
          * Real.sqrt (∑' l : Fin d → ℤ, (latticeBracket l ^ (σ - 1) * ‖H l‖) ^ 2) := hbound
    _ ≤ latticeBracketConst d (σ - 1) * (C_W * streamNormA σ lam s t ρ) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    _ = C_W * latticeBracketConst d (σ - 1) * streamNormA σ lam s t ρ := by ring

end LandauDamping.Nonlinear
