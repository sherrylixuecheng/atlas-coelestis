import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The mixed Sobolev–Gevrey weight and the spatial half-derivative symbol

Blueprint items 19 and 20.  Built on `Multiplier/Bracket.lean` and **nothing else** — no measure
theory, no `Plancherel` import, no `open scoped CylinderFourier`.  Two scalar symbols:

* `sobolevGevreyWeight σ lam s k η = ⟨k, η⟩^σ · exp (lam · ⟨k, η⟩^s)` — tex B **Def 6**
  (`W_{σ,λ,s}`), tex A **Def 6.2** (`A_{s,λ,σ}`, the `n = 0` case);
* `spatialSymbol α k = |k|^α` — tex B **Def 8** (`D_x^α`), the position-only half-derivative
  symbol.

Both are `ℝ`-valued and, per decision gate `D2-a`, **curried** in the frequency arguments
(`k` then `η`), matching the source's `⟨k, η⟩` / `W_{σ,λ,s}(k, η)` / `D_x^α(k)` displays.  The
uncurried `CoeffIndex d n` form is recovered downstream as
`fun p => sobolevGevreyWeight σ lam s p.1 p.2`; note in particular that `spatialSymbol` ignores
`η` entirely, which the curried spelling makes visible in the type.

## Naming: `lam`, not `λ`

`λ` is reserved Lean 4 syntax and cannot be an identifier, so **the source's Gevrey radius `λ`
is spelled `lam` throughout**.

## Parameter order

The argument order follows tex B's `W_{σ,λ,s}`, i.e. `(σ) (lam) (s)`.  Tex A writes the same
object as `A_{s,λ,σ}` — the reordering is recorded here so the correspondence is unambiguous.

## Totality versus the source's parameter ranges

`sobolevGevreyWeight` is **total** on all real `(σ, lam, s)`.  The source's ranges (tex B:
`σ, λ ≥ 0`, `0 ≤ s ≤ 1`; tex A Def 6.1: `0 < s ≤ 1`, `λ, σ ≥ 0`) are imposed exactly where they
are needed — as hypotheses on `one_le_sobolevGevreyWeight`, and later on the weighted spaces.
That is a strengthening, not a weakening: no statement here claims anything outside the source's
ranges, and two statements (`sobolevGevreyWeight_mono_sigma`, `sobolevGevreyWeight_mono_lam`)
are proved *without* source hypotheses that turn out to be unnecessary once `1 ≤ ⟨k, η⟩`.

## `rpow` throughout

Every exponent here (`σ`, `s`, `α`) is real, so every `^` on a weight is `Real.rpow`.  This
matters twice: `Real.rpow` satisfies `0 ^ 0 = 1`, which is why `spatialSymbol_zero_of_pos` is
stated with `0 < α` (its tex source's own hypothesis) rather than `α ≠ 0` — Phase-3 slice 2 later
added the genuinely-`α ≠ 0` version, `spatialSymbol_zero_of_ne_zero`, alongside it (see either
lemma's docstring); `Real.zero_rpow` needs only `α ≠ 0`, so the `0 < α` case is not load-bearing
for the *positivity* argument, only for staying literally on the tex A statement. And
`sobolevGevreyWeight_mul` is `Real.rpow_add`, valid for all real exponents because
`0 < ⟨k, η⟩`.

## Main declarations

* `sobolevGevreyWeight` (19.1) with `sobolevGevreyWeight_pos` (19.2),
  `sobolevGevreyWeight_nonneg` (19.3), `one_le_sobolevGevreyWeight` (19.4).
* `sobolevGevreyWeight_mono_sigma` (19.5), `sobolevGevreyWeight_mono_lam` (19.6),
  `sobolevGevreyWeight_mono` (19.7) — tex B Thm 1(c).
* `sobolevGevreyWeight_mul` (19.8) — tex B Thm 1(d), the weight product rule.
* `sobolevGevreyWeight_lam_zero` (19.9), `sobolevGevreyWeight_zero` (19.10).
* `spatialSymbol` (20.1) with `spatialSymbol_nonneg` (20.2), `spatialSymbol_zero_of_pos` (20.3),
  `spatialSymbol_pos` (20.4), `spatialSymbol_le_mixedBracket_rpow` (20.5) — tex B Thm 1(e) —
  and `spatialSymbol_one_half` (20.6).
-/

namespace CylinderFourier

variable {d n : ℕ}

/-! ## Item 19 — the mixed Sobolev–Gevrey weight  [tex B **Def 6**, tex A **Def 6.2**] -/

/-- **Item 19.1.  The mixed Sobolev–Gevrey weight** (tex B **Def 6**; tex A **Def 6.2**'s
`A_{s,λ,σ}` is the `n = 0` case):

`W_{σ,λ,s}(k, η) := ⟨k, η⟩^σ · exp (λ ⟨k, η⟩^s)`.

`lam` is the source's Gevrey radius `λ` (which cannot be an identifier in Lean 4).  Both powers
are `Real.rpow`.  Total in `(σ, lam, s)`; the source's parameter ranges enter only as hypotheses
where they are actually used (module docstring). -/
noncomputable def sobolevGevreyWeight (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mixedBracket k η ^ σ * Real.exp (lam * mixedBracket k η ^ s)

/-- **Item 19.2** (tex B Thm 1(b), first half).  The weight is positive.

**Stronger than the source**, which states positivity only for `σ, λ ≥ 0`: it holds for all real
parameters, because `⟨k, η⟩ > 0` and `exp > 0`. -/
theorem sobolevGevreyWeight_pos (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : 0 < sobolevGevreyWeight σ lam s k η :=
  mul_pos (mixedBracket_rpow_pos σ k η) (Real.exp_pos _)

/-- **Item 19.3.**  The nonnegative form, i.e. the shape `gcongr` side-goals ask for. -/
theorem sobolevGevreyWeight_nonneg (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : 0 ≤ sobolevGevreyWeight σ lam s k η :=
  (sobolevGevreyWeight_pos σ lam s k η).le

/-- **Item 19.4** (tex B **Thm 1(b)**, second half; tex A **Lemma 6.3**).  For nonnegative
Sobolev exponent and Gevrey radius the weight dominates `1`:

`1 ≤ W_{σ,λ,s}(k, η)`  whenever  `0 ≤ σ`, `0 ≤ λ`.

This is the source's "`L²`-dominating weight" property — what makes the weighted space a subspace
of `L²`. -/
theorem one_le_sobolevGevreyWeight {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    1 ≤ sobolevGevreyWeight σ lam s k η := by
  have h₁ : (1 : ℝ) ≤ mixedBracket k η ^ σ := one_le_mixedBracket_rpow hσ k η
  have h₂ : (1 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := by
    refine Real.one_le_exp ?_
    exact mul_nonneg hlam (mixedBracket_rpow_pos s k η).le
  exact one_le_mul_of_one_le_of_one_le h₁ h₂

/-- **Item 19.5** (tex A **Lemma 6.9**; tex B Thm 1(c), σ half).  The weight increases with the
Sobolev exponent.

**Exact against tex B Thm 1(c)**, with the source's `0 ≤ σ₁` hypothesis dropped as unnecessary:
monotonicity of `σ ↦ ⟨k, η⟩^σ` needs only `1 ≤ ⟨k, η⟩`, which always holds.

**This is only the pointwise weight inequality of tex A Lemma 6.9**, which has two further clauses —
monotonicity of the weighted functional `S_{G^{s,λ,σ₁}}(f) ≤ S_{G^{s,λ,σ₂}}(f)` and the resulting
space inclusion — that need the weighted functional and are built in `Weighted/Gevrey.lean`
(`gevreyFourierSq_mono_sigma`/`gevreySubspace_mono_sigma`/`gevreyNorm_mono_sigma`, items
23.66–23.68).  **Lemma 6.9 is fully covered as of 2026-07-26** (closing audit finding A2); this
lemma alone remains only the weight clause of it, identically to `sobolevGevreyWeight_lam_zero`
(19.9) for Lemma 6.7. -/
theorem sobolevGevreyWeight_mono_sigma {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) (lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ₁ lam s k η ≤ sobolevGevreyWeight σ₂ lam s k η :=
  mul_le_mul_of_nonneg_right (mixedBracket_rpow_le_rpow h k η) (Real.exp_pos _).le

/-- **Item 19.6** (tex A **Lemma 6.8**; tex B Thm 1(c), λ half).  The weight increases with the
Gevrey radius.

**Exact against tex B Thm 1(c)**, with the source's `0 ≤ λ₁` hypothesis dropped as unnecessary:
`⟨k, η⟩^s > 0`, so `lam ↦ lam · ⟨k, η⟩^s` is monotone for all real `lam`.

**This is only the pointwise weight inequality of tex A Lemma 6.8**, for the same reason as 19.5:
the weighted-functional monotonicity and space-inclusion clauses are built in
`Weighted/Gevrey.lean` (`gevreyFourierSq_mono_lam`/`gevreySubspace_mono_lam`/`gevreyNorm_mono_lam`,
items 23.63–23.65). **Lemma 6.8 is fully covered as of 2026-07-26** (closing audit finding A2,
items 18–21). -/
theorem sobolevGevreyWeight_mono_lam {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (σ s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ lam₁ s k η ≤ sobolevGevreyWeight σ lam₂ s k η := by
  have hpos : (0 : ℝ) < mixedBracket k η ^ s := mixedBracket_rpow_pos s k η
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hpos.le))
    (mixedBracket_rpow_pos σ k η).le

/-- **Item 19.7** (tex B **Thm 1(c)**, the tex-literal combined statement).  The weight is
monotone in the Sobolev exponent and the Gevrey radius jointly.  Both source hypotheses
`0 ≤ σ₁`, `0 ≤ λ₁` are dropped (see 19.5/19.6); the one-parameter ingredients are exported
separately. -/
theorem sobolevGevreyWeight_mono {σ₁ σ₂ lam₁ lam₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hlam : lam₁ ≤ lam₂)
    (s : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ₁ lam₁ s k η ≤ sobolevGevreyWeight σ₂ lam₂ s k η :=
  le_trans (sobolevGevreyWeight_mono_sigma hσ lam₁ s k η)
    (sobolevGevreyWeight_mono_lam hlam σ₂ s k η)

/-- **Item 19.8** (tex B **Thm 1(d)**, the weight product rule):

`W_{σ₁,λ₁,s} · W_{σ₂,λ₂,s} = W_{σ₁+σ₂, λ₁+λ₂, s}`,

for the **same** Gevrey exponent `s` in both factors (as in the source).  No sign hypotheses on
any parameter: the identity needs only `0 < ⟨k, η⟩`, which `Real.rpow_add` consumes. -/
theorem sobolevGevreyWeight_mul (σ₁ σ₂ lam₁ lam₂ s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ₁ lam₁ s k η * sobolevGevreyWeight σ₂ lam₂ s k η
      = sobolevGevreyWeight (σ₁ + σ₂) (lam₁ + lam₂) s k η := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight, sobolevGevreyWeight,
    Real.rpow_add (mixedBracket_pos k η), add_mul, Real.exp_add]
  ring

/-- **Item 19.9** (tex B Def 6's "Sobolev-only case"; tex A **Lemma 6.7**, pointwise half).  At
zero Gevrey radius the weight collapses to the pure Sobolev weight:

`W_{σ,0,s}(k, η) = ⟨k, η⟩^σ`.

Only the *pointwise* claim.  Tex A Lemma 6.7's further clauses (equality of the weighted
functional with the Sobolev one, and of the spaces with their norms) are built in
`Weighted/Gevrey.lean` (`gevreyFourierSq_lam_zero`/`gevreySubspace_lam_zero`/`gevreyNorm_lam_zero`,
items 23.60–23.62). **Lemma 6.7 is fully covered as of 2026-07-26** (closing audit finding A2,
items 18–21). -/
theorem sobolevGevreyWeight_lam_zero (σ s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ 0 s k η = mixedBracket k η ^ σ := by
  simp [sobolevGevreyWeight]

/-- **Item 19.10** (tex B Def 6's "unweighted case", `W_{0,0,s} = 1`). -/
@[simp]
theorem sobolevGevreyWeight_zero (s : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight 0 0 s k η = 1 := by
  rw [sobolevGevreyWeight_lam_zero, Real.rpow_zero]

/-! ## Item 20 — the spatial (half-derivative) symbol  [tex B **Def 8**] -/

/-- **Item 20.1.  The spatial derivative symbol** (tex B **Def 8**):

`D_x^α(k) := |k|^α`,

with `|k| = latticeNorm k` the ℓ²-norm of the frequency lattice point and `α` real (so `^` is
`Real.rpow`).

Note it is `|k|^α`, **not** `⟨k⟩^α`: there is no `1 +`.  It is a *position-only* symbol — it
does not see the velocity frequency `η` at all; `spatialSymbol_le_mixedBracket_rpow` is the
bridge into the mixed weight. -/
noncomputable def spatialSymbol (α : ℝ) (k : Fin d → ℤ) : ℝ := latticeNorm k ^ α

/-- **Item 20.2** (the source's "nonnegative symbol"). -/
theorem spatialSymbol_nonneg (α : ℝ) (k : Fin d → ℤ) : 0 ≤ spatialSymbol α k :=
  Real.rpow_nonneg (latticeNorm_nonneg k) α

/-- **Item 20.3** (tex B Def 8: "the zero mode is killed automatically when `α > 0`").

**The hypothesis cannot be dropped to `True`.**  The exponent is `Real.rpow`, for which
`0 ^ 0 = 1`; so at `α = 0` the symbol equals `1` at the zero mode, not `0`.  The source states
the claim with the side condition `0 < α`, so this lemma is faithful to it, not a weakening.

`0 < α` is however stronger than what the proof needs: only `α ≠ 0` is required (`Real.zero_rpow`
asks for `α ≠ 0`, and covers the negative-exponent case too), and that more general form is
available as `spatialSymbol_zero_of_ne_zero` (Phase-3 slice 2, item 7). This lemma is kept
unchanged at `0 < α` because it is the literal tex-facing statement. -/
theorem spatialSymbol_zero_of_pos {α : ℝ} (hα : 0 < α) :
    spatialSymbol α (0 : Fin d → ℤ) = 0 := by
  rw [spatialSymbol, latticeNorm_zero, Real.zero_rpow hα.ne']

/-- **Item 20.4.**  Off the zero mode the symbol is positive (hence invertible) for **every**
real `α` — the companion of `spatialSymbol_zero_of_pos`. -/
theorem spatialSymbol_pos {α : ℝ} {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < spatialSymbol α k :=
  Real.rpow_pos_of_pos (latticeNorm_pos hk) α

/-- **Item 20.5** (tex B **Thm 1(e)**, the domination clause).  For `0 ≤ α` the spatial symbol is
dominated by the corresponding power of the mixed bracket:

`|k|^α ≤ ⟨k, η⟩^α`.

This is what makes `D_x^α W_{σ,λ,s}` a legitimate coefficient multiplier.  The other half of
tex B Thm 1(e) — that `W_{σ,λ,s}` and `D_x^α W_{σ,λ,s}` *are* pointwise coefficient multipliers —
is discharged by the realization layer, where a multiplier symbol is an arbitrary function and so
needs no hypothesis at all. -/
theorem spatialSymbol_le_mixedBracket_rpow {α : ℝ} (hα : 0 ≤ α) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : spatialSymbol α k ≤ mixedBracket k η ^ α :=
  Real.rpow_le_rpow (latticeNorm_nonneg k) (latticeNorm_le_mixedBracket k η) hα

/-- **Item 20.6** (tex B Def 8: "in particular the half-derivative symbol is `|k|^{1/2}`").
Recorded in `√` form because that is how the downstream kinetic estimates are stated. -/
theorem spatialSymbol_one_half (k : Fin d → ℤ) :
    spatialSymbol (1 / 2) k = Real.sqrt (latticeNorm k) := by
  rw [spatialSymbol, ← Real.sqrt_eq_rpow]

/-! ## Addition for item 23 — measurability of the weight in the velocity frequency

Blueprint item 23.28, appended for the weighted-space slice.  Still Mathlib-only. -/

/-- **Item 23.28.**  For each fixed lattice frequency `k` the Sobolev–Gevrey weight is measurable
in the velocity frequency, for **all real** `(σ, lam, s)`.

This is precisely the hypothesis `hW : ∀ k, Measurable (W k)` that the weighted layer's sharp
triangle inequality, definiteness and `eLpNorm` characterization carry (disclosed weakening (h)):
supplying it here means that weakening is *discharged*, not propagated, on every Sobolev/Gevrey
statement. -/
theorem measurable_sobolevGevreyWeight (σ lam s : ℝ) (k : Fin d → ℤ) :
    Measurable (sobolevGevreyWeight σ lam s k : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (measurable_mixedBracket_rpow σ k).mul
    (Measurable.exp ((measurable_mixedBracket_rpow s k).const_mul lam))

/-! ## Additions for Phase-3 slice 2 — the `_apply` surface and the zero mode at `α ≠ 0`

Phase-3 slice 2 items P3.2.5, P3.2.6a, P3.2.6b, P3.2.7 and P3.2.7b, re-homing the weight and
spatial-symbol layer of `TestProject/PDE/HarmonicAnalysis/MixedFrequencyWeights.lean`.  Its
`sgWeight` **is** `sobolevGevreyWeight` (item 19.1) and its `spatialMultiplier` **is**
`spatialSymbol` (item 20.1) — no second definition is created; what is added is the small named
surface those old files cite (`sgWeight_def`, `spatialMultiplier_def`, `one_le_exp_sgFactor`) plus
the `α ≠ 0` zero-mode lemma, which is strictly more general than item 20.3.

Still Mathlib-only, and no new import: everything below is `rfl`, `Real.one_le_exp` or
`Real.zero_rpow`. -/

/-- **Phase-3 slice 2, item 5** (source `one_le_exp_sgFactor`).  The Gevrey factor of the mixed
weight dominates `1` for nonnegative radius:

`1 ≤ exp (λ ⟨k, η⟩^s)`  whenever  `0 ≤ λ`,

for **every** real `s` (no restriction to `0 ≤ s ≤ 1`), because `⟨k, η⟩^s > 0` outright
(item 18.18).  Its two-line content already appears, unnamed, inside the proof of
`one_le_sobolevGevreyWeight` (19.4); this states it. -/
theorem one_le_exp_gevreyFactor {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : 1 ≤ Real.exp (lam * mixedBracket k η ^ s) :=
  Real.one_le_exp (mul_nonneg hlam (mixedBracket_rpow_pos s k η).le)

/-- **Phase-3 slice 2, item 6a** (source `sgWeight_def`).  The defining formula of item 19.1 as a
`simp` lemma, so no later slice has to `unfold sobolevGevreyWeight`:

`W_{σ,λ,s}(k, η) = ⟨k, η⟩^σ · exp (λ ⟨k, η⟩^s)`.

Both exponents are `Real.rpow`.  Precedent: `sobolevWeight_apply` (item 23.30). -/
@[simp]
theorem sobolevGevreyWeight_apply (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ lam s k η
      = mixedBracket k η ^ σ * Real.exp (lam * mixedBracket k η ^ s) := rfl

/-- **Phase-3 slice 2, item 6b** (source `spatialMultiplier_def`).  The defining formula of item
20.1 as a `simp` lemma:

`D_x^α(k) = |k|^α`  (`Real.rpow`).

The source displays the same object as `√(latticeFreqSq k) ^ α`; the two are equal by
`latticeNorm_sq`, and the `latticeNorm` spelling is the repo invariant (the sup-norm trap, see
`Multiplier/Bracket.lean`), so the `√`-of-a-coordinate-sum form is deliberately **not** restated
here. -/
@[simp]
theorem spatialSymbol_apply (α : ℝ) (k : Fin d → ℤ) : spatialSymbol α k = latticeNorm k ^ α := rfl

/-- **Phase-3 slice 2, item 7** (source `spatialMultiplier_zero_of_ne`).  The zero mode is killed
by the spatial symbol as soon as the exponent is **nonzero**:

`D_x^α(0) = 0`  whenever  `α ≠ 0`.

**Strictly more general than item 20.3** (`spatialSymbol_zero_of_pos`, hypothesis `0 < α`): the
only thing `Real.zero_rpow` needs is `α ≠ 0`, so the negative-exponent case — where `Real.rpow`
also sends `0 ↦ 0` — is covered.  Item 20.3 is kept unchanged as the tex-facing statement, since
the tex states its clause under `α > 0`. -/
theorem spatialSymbol_zero_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    spatialSymbol α (0 : Fin d → ℤ) = 0 := by
  rw [spatialSymbol, latticeNorm_zero, Real.zero_rpow hα]

/-- **Phase-3 slice 2, item 7b** (source `spatialMultiplier_half_zero`).  The half-derivative
symbol kills the zero mode: `D_x^{1/2}(0) = 0`.

Distinct from `spatialSymbol_one_half` (item 20.6), which is the *value* `√|k|` at a general `k`;
do not let a `simp` set conflate the two. -/
theorem spatialSymbol_one_half_zero : spatialSymbol (1 / 2) (0 : Fin d → ℤ) = 0 :=
  spatialSymbol_zero_of_ne_zero (by norm_num)

/-! ## Additions for Phase-3 slice 3 — the Gevrey symbol at `σ = 0`, continuity, and the reciprocal

Phase-3 slice 3 items P3.3.1, P3.3.3–P3.3.9 plus the two product identities of fork P3-14,
re-homing `TestProject/PDE/HarmonicAnalysis/GevreySymbolBounds.lean`.  Its `mSymbol r s k η`
**is** `sobolevGevreyWeight 0 r s k η` (item 19.1 at `σ = 0`, certified by
`sobolevGevreyWeight_sigma_zero` below): the source's Gevrey radius `r` is `lam`, its Gevrey
exponent `s` is `s`, and its symbol carries **no** polynomial factor, which is exactly `σ = 0`.
No second weight `def` is created, and **no reciprocal `def`**: the source's `mSymbolInv` is
`(sobolevGevreyWeight σ lam s k η)⁻¹`, which `sobolevGevreyWeight_inv` shows *is*
`sobolevGevreyWeight (-σ) (-lam) s k η`, i.e. a member of the same weight family.

**Do not confuse any of this with `gevreySymbol` (item 23.72)**, which is a
`MixedSymbol d n = CoeffIndex d n → ℂ` — the *uncurried complex multiplier* symbol.  Everything in
this section is a **real, curried weight**, the source's own shape.

Two things this section is *not*: `sobolevGevreyWeight_inv_le_one` is a bound on the **weight**,
not on any norm or operator.  The source's MR1 language ("the contraction side") refers to the
pointwise size of the symbol; reading it as an operator-norm contraction over-claims.  The
operator-level statement would need `Realizes`/`gevreySymbol` and is not built here.

Still Mathlib-only, and no new import: everything below is `Real.rpow_zero`, `Real.rpow_neg`,
`Real.exp_neg`, `Continuous.mul`/`.const_mul`/`.inv₀`, `Real.continuous_exp` or
`inv_le_one_of_one_le₀`.  Generality note: items 3–9 are stated at **general `σ`**, of which the
source's statements are the `σ = 0` instances via `sobolevGevreyWeight_sigma_zero`. -/

/-- **Phase-3 slice 3, item 1** (source `mSymbol`).  **The definitional bridge**: at zero Sobolev
exponent the mixed weight *is* the source's Gevrey frequency symbol

`W_{0,λ,s}(k, η) = exp (λ ⟨k, η⟩^s)`,

because `⟨k, η⟩^(0 : ℝ)= 1` (`Real.rpow_zero` — the exponent is **real**, not `(0 : ℕ)`).  This is
what makes "item 19.1 *is* `mSymbol`" checkable rather than asserted, and it is the sibling of
`sobolevGevreyWeight_lam_zero` (19.9, at `lam = 0`) and `sobolevGevreyWeight_zero` (19.10, at both).

Deliberately **not** `@[simp]`: `sobolevGevreyWeight_apply` is already `@[simp]`, so `simp` reduces
the `σ = 0` case through `Real.rpow_zero`/`one_mul` on its own.  This lemma exists to be cited by
name. -/
theorem sobolevGevreyWeight_sigma_zero (lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight 0 lam s k η = Real.exp (lam * mixedBracket k η ^ s) := by
  rw [sobolevGevreyWeight, Real.rpow_zero, one_mul]

/-- **Phase-3 slice 3, item 3** (source `continuous_mSymbol_eta`).  For each fixed lattice
frequency `k` the Sobolev–Gevrey weight is **continuous** in the velocity frequency, for all real
`(σ, lam, s)`.

The exact mirror of `measurable_sobolevGevreyWeight` (item 23.28), which Phase 2 stated *without*
its continuity companion: 23.26/23.28 construct the continuity and discard it.

**Stronger than the source**, which states continuity only for its `σ = 0` symbol; the source's
statement is this one at `σ = 0` via `sobolevGevreyWeight_sigma_zero`. -/
theorem continuous_sobolevGevreyWeight (σ lam s : ℝ) (k : Fin d → ℤ) :
    Continuous (sobolevGevreyWeight σ lam s k : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (continuous_mixedBracket_rpow σ k).mul
    (((continuous_mixedBracket_rpow s k).const_mul lam).rexp)

/-- **Phase-3 slice 3, item 4** (source `mSymbolInv_eq_exp_neg`).  **The reciprocal is a member of
the same weight family**:

`(W_{σ,λ,s}(k, η))⁻¹ = W_{-σ,-λ,s}(k, η)`.

Note the **Gevrey exponent `s` is unchanged** — only the Sobolev correction `σ` and the radius `λ`
flip sign.  A `-s` would still typecheck and would be false.

This is why the slice emits **no reciprocal `def`**: the object already has two names.

**Stronger than the source**, whose `mSymbolInv_eq_exp_neg` is the `σ = 0` case — and that case is
bare `Real.exp_neg` + `neg_mul`; the weight-level statement, which also needs `Real.rpow_neg`, is
not in the source.

Deliberately **not** `@[simp]`: the orientation `(W)⁻¹ → W(-σ)(-lam)` is not a normal form and
would fight `sobolevGevreyWeight_apply`. -/
theorem sobolevGevreyWeight_inv (σ lam s : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    (sobolevGevreyWeight σ lam s k η)⁻¹ = sobolevGevreyWeight (-σ) (-lam) s k η := by
  rw [sobolevGevreyWeight, sobolevGevreyWeight, mul_inv,
    ← Real.rpow_neg (mixedBracket_nonneg k η), ← Real.exp_neg, neg_mul]

/-- **Phase-3 slice 3, fork P3-14** (the consumers' `mSymbol_mul_mSymbolInv`, which is *not* a
declaration of the source file).  At fixed Gevrey exponent `s` the weight family is a
**one-parameter group in `(σ, lam)`**:

`W_{σ,λ,s}(k, η) · W_{-σ,-λ,s}(k, η) = 1`.

Immediate from `sobolevGevreyWeight_mul` (19.8) and `sobolevGevreyWeight_zero` (19.10); free once
`sobolevGevreyWeight_inv` exhibits the reciprocal as `W_{-σ,-λ,s}`. -/
theorem sobolevGevreyWeight_mul_neg_params (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ lam s k η * sobolevGevreyWeight (-σ) (-lam) s k η = 1 := by
  rw [sobolevGevreyWeight_mul]
  simp

/-- **Phase-3 slice 3, fork P3-14** (the consumers' `mSymbolInv_mul_mSymbol`, in `⁻¹` spelling).
`W · W⁻¹ = 1`, valid because the weight never vanishes (item 19.2). -/
theorem sobolevGevreyWeight_mul_inv (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight σ lam s k η * (sobolevGevreyWeight σ lam s k η)⁻¹ = 1 :=
  mul_inv_cancel₀ (sobolevGevreyWeight_pos σ lam s k η).ne'

/-- **Phase-3 slice 3, item 5** (source `mSymbolInv_pos`).  The reciprocal weight is positive, for
all real parameters and with no hypothesis:

`0 < (W_{σ,λ,s}(k, η))⁻¹`.

`positivity` cannot close this — `sobolevGevreyWeight` is a `noncomputable def` with no positivity
extension — so item 19.2 is cited explicitly.

**Stronger than the source**, whose `mSymbolInv_pos` is the `σ = 0` case. -/
theorem sobolevGevreyWeight_inv_pos (σ lam s : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : 0 < (sobolevGevreyWeight σ lam s k η)⁻¹ :=
  inv_pos.mpr (sobolevGevreyWeight_pos σ lam s k η)

/-- **Phase-3 slice 3, item 6** (source `mSymbolInv_le_one`).  The **contraction half of the
source's MR1 bundle**: for nonnegative Sobolev exponent and Gevrey radius the reciprocal weight is
at most `1`,

`(W_{σ,λ,s}(k, η))⁻¹ ≤ 1`  whenever  `0 ≤ σ`, `0 ≤ λ`,

by order-reversal of `⁻¹` against `one_le_sobolevGevreyWeight` (19.4).  This is a bound on the
**weight**, not on any operator norm (module section docstring).

**Stronger than the source, twice**: at general `σ` (the source's statement is `hσ := le_rfl`), and
the source's `(hs : 0 ≤ s)` is dropped as unnecessary — `⟨k, η⟩^s > 0` for *every* real `s` (item
18.18), which is all the proof uses.  The repo's own `one_le_exp_gevreyFactor` (Phase-3 slice 2)
and `one_le_sobolevGevreyWeight` (19.4) already omit it. -/
theorem sobolevGevreyWeight_inv_le_one {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    (sobolevGevreyWeight σ lam s k η)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_sobolevGevreyWeight hσ hlam s k η)

/-- **Phase-3 slice 3, item 7** (source `mSymbolInv_mem_Ioc`).  The source's MR1 contraction bundle
in its own packaging:

`(W_{σ,λ,s}(k, η))⁻¹ ∈ (0, 1]`  whenever  `0 ≤ σ`, `0 ≤ λ`.

**Stronger than the source** for the two reasons in `sobolevGevreyWeight_inv_le_one` (general `σ`;
the superfluous `0 ≤ s` dropped); the `Set.Ioc (0 : ℝ) 1` packaging is the source's own. -/
theorem sobolevGevreyWeight_inv_mem_Ioc {σ lam : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (s : ℝ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    (sobolevGevreyWeight σ lam s k η)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨sobolevGevreyWeight_inv_pos σ lam s k η, sobolevGevreyWeight_inv_le_one hσ hlam s k η⟩

/-- **Phase-3 slice 3, item 8** (source `continuous_mSymbolInv_eta`).  The reciprocal weight is
continuous in the velocity frequency, for each fixed `k`.  `Continuous.inv₀`'s non-vanishing side
condition is discharged by item 19.2 explicitly (`positivity` cannot see through the weight).

**Stronger than the source** — general `σ`. -/
theorem continuous_sobolevGevreyWeight_inv (σ lam s : ℝ) (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin n) => (sobolevGevreyWeight σ lam s k η)⁻¹ :=
  (continuous_sobolevGevreyWeight σ lam s k).inv₀ fun η =>
    (sobolevGevreyWeight_pos σ lam s k η).ne'

/-- **Phase-3 slice 3, item 9** (source `measurable_mSymbolInv_eta`).  The reciprocal weight is
measurable in the velocity frequency, for each fixed `k` — the source's own route, continuity ⇒
measurability, rather than an inversion of `measurable_sobolevGevreyWeight` (23.28).

**Stronger than the source** — general `σ`. -/
theorem measurable_sobolevGevreyWeight_inv (σ lam s : ℝ) (k : Fin d → ℤ) :
    Measurable fun η : EuclideanSpace ℝ (Fin n) => (sobolevGevreyWeight σ lam s k η)⁻¹ :=
  (continuous_sobolevGevreyWeight_inv σ lam s k).measurable

/-! ## The weight separates mixed brackets

Strict monotonicity of `r ↦ r^σ·e^{λ r^s}` on `[1, ∞)`, and the injectivity of the weight in the
mixed bracket that follows from it.  This is the only part of the file that is a *separation*
statement rather than a bound: it is what lets two weighted objects at different brackets be told
apart, which no inequality above can do.

Promoted from the Landau-damping repository on 2026-08-09 with no change to any statement; see the
provenance note on this module's page. -/

/-- **`r ↦ r^σ·e^{λ r^s}` is strictly increasing on `[1, ∞)`** when `0 < σ`, `0 ≤ λ` and `0 ≤ s`.

`0 < σ` is what makes the power factor strictly increasing; `0 ≤ λ` and `0 ≤ s` only keep the
exponential factor from decreasing.  All three hypotheses belong to *this* statement — nothing in
the definition of `sobolevGevreyWeight` constrains its parameters (see the module docstring's
totality section), so a consumer that must stay free in `σ` and `lam` pays for them only here. -/
theorem rpow_mul_exp_strictMono {σ lam s : ℝ} (hσ : 0 < σ) (hlam : 0 ≤ lam) (hs : 0 ≤ s)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ σ * Real.exp (lam * x ^ s) < y ^ σ * Real.exp (lam * y ^ s) := by
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
  have hpow : x ^ σ < y ^ σ := Real.rpow_lt_rpow hx0.le hxy hσ
  have hs' : x ^ s ≤ y ^ s := Real.rpow_le_rpow hx0.le hxy.le hs
  have hexp : Real.exp (lam * x ^ s) ≤ Real.exp (lam * y ^ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' hlam)
  calc x ^ σ * Real.exp (lam * x ^ s)
      < y ^ σ * Real.exp (lam * x ^ s) :=
        mul_lt_mul_of_pos_right hpow (Real.exp_pos _)
    _ ≤ y ^ σ * Real.exp (lam * y ^ s) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ y) σ)

/-- **The weight is injective in the mixed bracket**, on the parameter range of
`rpow_mul_exp_strictMono`.  Every mixed bracket is `≥ 1` (`one_le_mixedBracket`), so no domain
hypothesis is needed at the call site. -/
theorem sobolevGevreyWeight_ne_of_mixedBracket_ne {σ lam s : ℝ} (hσ : 0 < σ)
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) {k k' : Fin d → ℤ}
    {η η' : EuclideanSpace ℝ (Fin n)} (h : mixedBracket k η ≠ mixedBracket k' η') :
    sobolevGevreyWeight σ lam s k η ≠ sobolevGevreyWeight σ lam s k' η' := by
  simp only [sobolevGevreyWeight]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (rpow_mul_exp_strictMono hσ hlam hs (one_le_mixedBracket k η) hlt).ne
  · exact (rpow_mul_exp_strictMono hσ hlam hs (one_le_mixedBracket k' η') hgt).ne'

/-- Two mixed brackets differ as soon as their squares do — both are nonnegative.  The square is
the polynomial form `1 + |k|² + ‖η‖²` (`mixedBracket_sq`), which is the shape a consumer can
actually compute with. -/
theorem mixedBracket_ne_of_sq_ne {k k' : Fin d → ℤ}
    {η η' : EuclideanSpace ℝ (Fin n)}
    (h : 1 + latticeNorm k ^ 2 + ‖η‖ ^ 2 ≠ 1 + latticeNorm k' ^ 2 + ‖η'‖ ^ 2) :
    mixedBracket k η ≠ mixedBracket k' η' := by
  intro hcon
  exact h (by rw [← mixedBracket_sq k η, ← mixedBracket_sq k' η', hcon])

end CylinderFourier
