import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The frequency lattice ℓ²-norm and the mixed Japanese bracket

Blueprint item 18.  This module is **Mathlib-only**: no measure theory, no `Plancherel` import,
no `open scoped CylinderFourier`.  It fixes the two scalar objects every weighted mixed
statement is built from,

* `latticeNorm k = |k| = (∑ⱼ kⱼ²)^{1/2}` for a frequency `k : Fin d → ℤ`, and
* `mixedBracket k η = ⟨k, η⟩ = (1 + |k|² + |η|²)^{1/2}` for `η : EuclideanSpace ℝ (Fin n)`,

together with their positivity/monotonicity API.

## The sup-norm trap (read before writing any statement in this layer)

`Fin d → ℤ` carries Mathlib's `Pi` normed-group instance, whose norm is the **sup** norm
`max_i |k i|` — *not* the source's `|k| = (∑ⱼ kⱼ²)^{1/2}`.  So `‖k‖` for `k : Fin d → ℤ` is the
wrong object, and a `‖k‖` typo would compile silently and give a wrong bracket.  No declaration
in the `Multiplier/` layer may write `‖k‖` for a lattice frequency; use `latticeNorm k`.  The
certificate that `latticeNorm` is the source's `|k|` is `latticeNorm_eq_sqrt_sum` (18.5), which
states the coordinate formula verbatim.

`‖η‖` for `η : EuclideanSpace ℝ (Fin n)` **is** the source's `|η|`, because the
velocity-frequency space is a `EuclideanSpace` (i.e. `WithLp 2`); `mixedBracket_eq_sqrt_sum`
(18.14) records that coordinate formula too.

## `rpow` versus `npow`

`mixedBracket k η ^ 2` (natural exponent) is the monoid power and is the algebraic handle
(`mixedBracket_sq`); every *weight* exponent (`^ σ`, `^ s`, `^ α`, all real) is `Real.rpow`.
The two are kept apart deliberately — mixing them silently is the usual source of
`positivity`/`gcongr` failures in this layer.

## Tex correspondence

* `mixedBracket` — tex B **Def 5** (`⟨k, η⟩ := (1 + |k|² + |η|²)^{1/2}`), and, at `η = 0`, tex A
  **Def 5.1** (the torus-only Japanese bracket `⟨k⟩`).  There is deliberately **no** separate
  `torusBracket` definition: `mixedBracket_velocity_zero` (18.17) is the whole content of tex A
  Def 5.1, and a second encoding of the same object is exactly the duplication earlier audits
  flagged.
* `mixedBracket_pos` / `one_le_mixedBracket` — tex B **Thm 1(a)**; the latter is tex A Lemma 5.2
  at `n = 0`.
* `one_le_mixedBracket_rpow` — the weight half of tex A Lemma 5.4 / tex B Thm 1(b).
* `mixedBracket_rpow_le_rpow` — tex A **Lemma 6.9** / tex B **Thm 1(c)** (σ half), proved
  *without* the source's superfluous `0 ≤ σ₁` hypothesis.

Mathlib has no `def` for the Japanese bracket: the file
`Mathlib/Analysis/SpecialFunctions/JapaneseBracket.lean` states its lemmas about the bare
expression `√(1 + ‖x‖²)`, so `mixedBracket` is new and those integrability lemmas remain
available to a later slice.

## Main declarations

* `latticeToEuclidean` (18.1), `latticeNorm` (18.3) with `latticeNorm_eq_sqrt_sum` (18.5),
  `latticeNorm_sq` (18.6), `latticeNorm_eq_zero` (18.8), `latticeNorm_pos` (18.9).
* `mixedBracket` (18.10) with `mixedBracket_pos` (18.11), `one_le_mixedBracket` (18.12),
  `mixedBracket_sq` (18.13), `mixedBracket_eq_sqrt_sum` (18.14).
* `latticeNorm_le_mixedBracket` (18.15), `norm_le_mixedBracket` (18.16),
  `mixedBracket_velocity_zero` (18.17).
* `mixedBracket_rpow_pos` (18.18), `one_le_mixedBracket_rpow` (18.19),
  `mixedBracket_rpow_le_rpow` (18.20).
* `latticeBracket` (Phase-3 slice 5, item E3) with `latticeBracket_eq_sqrt` (E4) — the
  velocity-dimension-zero specialization of `mixedBracket`, mirroring `velocityBracket` (25.1).
-/

namespace CylinderFourier

variable {d n : ℕ}

/-! ## Items 18.1–18.9 — the ℓ²-norm of a frequency lattice point -/

/-- **Item 18.1.  The frequency lattice inside Euclidean space.**  A lattice point
`k : Fin d → ℤ` is cast coordinatewise to `ℝ` and viewed in `EuclideanSpace ℝ (Fin d)`, i.e. in
the `ℓ²`-structured space — the same identification pattern as
`CylinderFourier.Internal.EuclideanVelocity.coordToEuclidean`.

Named rather than inlined because it is also the vehicle for the shifted frequency `η + t • k`
of the later free-transport items. -/
noncomputable def latticeToEuclidean (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (k i : ℝ)

@[simp]
theorem latticeToEuclidean_apply (k : Fin d → ℤ) (i : Fin d) :
    latticeToEuclidean k i = (k i : ℝ) := rfl

/-- **Item 18.3.  The ℓ²-norm of a frequency lattice point**, i.e. the source's
`|k| = (∑ⱼ kⱼ²)^{1/2}` (tex B Def 5, tex B Def 8).

Defined as the `EuclideanSpace` norm of `latticeToEuclidean k` rather than as a bare
`Real.sqrt (∑ …)`, so that the whole `norm` API (nonnegativity, triangle inequality,
`norm_eq_zero`) is inherited.  **This — not `‖k‖` — is the source's `|k|`**: the `Pi` norm on
`Fin d → ℤ` is the sup norm.  See `latticeNorm_eq_sqrt_sum` for the coordinate formula. -/
noncomputable def latticeNorm (k : Fin d → ℤ) : ℝ := ‖latticeToEuclidean k‖

/-- **Item 18.4.** -/
theorem latticeNorm_nonneg (k : Fin d → ℤ) : 0 ≤ latticeNorm k := norm_nonneg _

/-- **Item 18.5.  The coordinate formula — tex B Def 5's `|k|² = ∑ⱼ kⱼ²`, verbatim.**  This is
the certificate that `latticeNorm` is the source's ℓ²-norm and not Mathlib's `Pi` sup norm. -/
theorem latticeNorm_eq_sqrt_sum (k : Fin d → ℤ) :
    latticeNorm k = Real.sqrt (∑ i, ((k i : ℝ)) ^ 2) := by
  rw [latticeNorm, EuclideanSpace.norm_eq]
  simp [latticeToEuclidean, Real.norm_eq_abs, sq_abs]

/-- **Item 18.6.**  The squared form, which is what the bracket's algebra consumes.  Natural
exponent (`npow`), deliberately. -/
theorem latticeNorm_sq (k : Fin d → ℤ) : latticeNorm k ^ 2 = ∑ i, ((k i : ℝ)) ^ 2 := by
  rw [latticeNorm_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

/-- **Item 18.7.** -/
@[simp]
theorem latticeNorm_zero : latticeNorm (0 : Fin d → ℤ) = 0 := by
  rw [latticeNorm_eq_sqrt_sum]
  simp

/-- **Item 18.8.** -/
theorem latticeNorm_eq_zero {k : Fin d → ℤ} : latticeNorm k = 0 ↔ k = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => by rw [h, latticeNorm_zero]⟩
  have h0 : latticeToEuclidean k = 0 := by
    rwa [latticeNorm, norm_eq_zero] at h
  have hi : ((k i : ℝ)) = 0 := by
    rw [← latticeToEuclidean_apply k i, h0]
    rfl
  exact_mod_cast hi

/-- **Item 18.9.**  Off the zero mode the lattice norm is positive — load-bearing for
`spatialSymbol_pos` ("the zero mode is the only one killed") and for the later division by
`|k|`. -/
theorem latticeNorm_pos {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < latticeNorm k :=
  lt_of_le_of_ne (latticeNorm_nonneg k) fun h => hk (latticeNorm_eq_zero.mp h.symm)

/-! ## Items 18.10–18.17 — the mixed Japanese bracket -/

/-- **Item 18.10.  The mixed Japanese bracket** (tex B **Def 5**):

`⟨k, η⟩ := (1 + |k|² + |η|²)^{1/2}`.

Curried in `(k) (η)`, matching the source's `⟨k, η⟩` display (decision gate `D2-a`).  The
position dimension `d` and the velocity-frequency dimension `n` are independent implicit
arguments: **no `n = d` hypothesis** anywhere in this layer. -/
noncomputable def mixedBracket (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 + latticeNorm k ^ 2 + ‖η‖ ^ 2)

/-- **Item 18.11** (tex B Thm 1(a), second half).  Holds for every `(k, η)`. -/
theorem mixedBracket_pos (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    0 < mixedBracket k η :=
  Real.sqrt_pos.mpr (by positivity)

/-- **Item 18.12** (tex B Thm 1(a), first half; tex A Lemma 5.2 at `n = 0`).  The bracket is
`≥ 1` — the fact that makes every nonnegative power of it `≥ 1` and hence makes the
Sobolev–Gevrey weight `L²`-dominating. -/
theorem one_le_mixedBracket (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    1 ≤ mixedBracket k η := by
  rw [mixedBracket, Real.one_le_sqrt]
  nlinarith [sq_nonneg (latticeNorm k), sq_nonneg ‖η‖]

/-- **Item 18.13.**  The algebraic handle: `⟨k, η⟩² = 1 + |k|² + |η|²` (natural exponent). -/
theorem mixedBracket_sq (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k η ^ 2 = 1 + latticeNorm k ^ 2 + ‖η‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **Item 18.14.  Tex B Def 5 verbatim**, including its `|k|² = ∑ⱼ kⱼ²` and `|η|² = ∑ⱼ ηⱼ²`
clauses:

`⟨k, η⟩ = (1 + ∑ᵢ kᵢ² + ∑ⱼ ηⱼ²)^{1/2}`. -/
theorem mixedBracket_eq_sqrt_sum (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k η = Real.sqrt (1 + (∑ i, ((k i : ℝ)) ^ 2) + ∑ j, (η j) ^ 2) := by
  have hη : ‖η‖ ^ 2 = ∑ j, (η j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  rw [mixedBracket, latticeNorm_sq, hη]

/-- **Item 18.15.**  `|k| ≤ ⟨k, η⟩` — the domination consumed by
`spatialSymbol_le_mixedBracket_rpow` (tex B Thm 1(e)). -/
theorem latticeNorm_le_mixedBracket (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    latticeNorm k ≤ mixedBracket k η := by
  rw [mixedBracket, Real.le_sqrt (latticeNorm_nonneg k) (by positivity)]
  nlinarith [sq_nonneg ‖η‖]

/-- **Item 18.16.**  `|η| ≤ ⟨k, η⟩` — the velocity-frequency companion of
`latticeNorm_le_mixedBracket`. -/
theorem norm_le_mixedBracket (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    ‖η‖ ≤ mixedBracket k η := by
  rw [mixedBracket, Real.le_sqrt (norm_nonneg η) (by positivity)]
  nlinarith [sq_nonneg (latticeNorm k)]

/-- **Item 18.17.  Tex A Def 5.1 — the torus-only Japanese bracket `⟨k⟩`** is `mixedBracket` at
`η = 0`:

`⟨k, 0⟩ = (1 + |k|²)^{1/2}`.

In particular at `n = 0`, where `EuclideanSpace ℝ (Fin 0)` is a subsingleton and hence *every*
`η` is `0`, `mixedBracket` **is** tex A's `⟨k⟩`.  This is why no separate `torusBracket` is
defined. -/
theorem mixedBracket_velocity_zero (k : Fin d → ℤ) :
    mixedBracket k (0 : EuclideanSpace ℝ (Fin n)) = Real.sqrt (1 + latticeNorm k ^ 2) := by
  simp [mixedBracket]

/-! ## Items 18.18–18.20 — real powers of the bracket

Every exponent below is a **real** exponent, i.e. `Real.rpow`. -/

/-- **Item 18.18.**  Every real power of the bracket is positive. -/
theorem mixedBracket_rpow_pos (σ : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    0 < mixedBracket k η ^ σ :=
  Real.rpow_pos_of_pos (mixedBracket_pos k η) σ

/-- **Item 18.19** (the weight half of tex A Lemma 5.4 / tex B Thm 1(b)).  A nonnegative power of
the bracket is `≥ 1`, because the bracket is. -/
theorem one_le_mixedBracket_rpow {σ : ℝ} (hσ : 0 ≤ σ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : 1 ≤ mixedBracket k η ^ σ := by
  calc (1 : ℝ) = mixedBracket k η ^ (0 : ℝ) := (Real.rpow_zero _).symm
    _ ≤ mixedBracket k η ^ σ := Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k η) hσ

/-- **Item 18.20** (tex A **Lemma 6.9** / tex B **Thm 1(c)**, σ half).  Powers of the bracket
increase with the exponent.

**Stronger than the source**, which assumes `0 ≤ σ₁`: that hypothesis is unnecessary once
`1 ≤ ⟨k, η⟩`, so it is dropped and the conclusion is unchanged. -/
theorem mixedBracket_rpow_le_rpow {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) : mixedBracket k η ^ σ₁ ≤ mixedBracket k η ^ σ₂ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_mixedBracket k η) h

/-! ## Additions for item 23 — regularity in the velocity frequency

Blueprint items 23.25–23.27, appended for the weighted-space slice.  The weighted mixed
functional integrates against Lebesgue measure in `η`, so the weight's `η`-leg must be shown
measurable once and for all; the bracket's positivity is what removes every side condition from
the `rpow` step.  Still Mathlib-only: no `Plancherel` import, no `coeffMeasure`. -/

/-- **Item 23.25.**  The mixed bracket is continuous in the velocity frequency (for each fixed
lattice frequency `k`) — `√` composed with a polynomial in `‖η‖`. -/
theorem continuous_mixedBracket (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin n) => mixedBracket k η := by
  unfold mixedBracket
  exact Real.continuous_sqrt.comp (by fun_prop)

/-- **Item 23.26.**  Every real power of the bracket is measurable in the velocity frequency.

**No side condition on `σ`**: `Continuous.rpow_const` asks for `f η ≠ 0 ∨ 0 ≤ σ`, and the left
disjunct holds outright by `mixedBracket_pos` (item 18.11).  This is the hypothesis
`hW : ∀ k, Measurable (W k)` of the weighted layer, for the Sobolev weight. -/
theorem measurable_mixedBracket_rpow (σ : ℝ) (k : Fin d → ℤ) :
    Measurable fun η : EuclideanSpace ℝ (Fin n) => mixedBracket k η ^ σ :=
  ((continuous_mixedBracket k).rpow_const fun η =>
    Or.inl (mixedBracket_pos k η).ne').measurable

/-- **Item 23.27.  Tex A Def 5.1 in self-contained form**: at velocity-frequency dimension `n = 0`
the mixed bracket *is* the torus-only Japanese bracket

`⟨k⟩ = (1 + |k|²)^{1/2}`,

for **every** `η` (there is only one).  Closes the composition `mixedBracket_velocity_zero` +
`Subsingleton.elim` that tex A Def 5.1 previously needed prose to bridge. -/
theorem mixedBracket_of_velocity_dim_zero (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin 0)) :
    mixedBracket k η = Real.sqrt (1 + latticeNorm k ^ 2) := by
  rw [Subsingleton.elim η 0, mixedBracket_velocity_zero]

/-! ## Additions for Phase-3 slice 2 — the `≥ 0` surface and the Peetre translation bound

Phase-3 slice 2 items P3.2.1, P3.2.2, P3.2.4 and P3.2.4b, re-homing
`TestProject/PDE/HarmonicAnalysis/MixedFrequencyWeights.lean`'s bracket layer.  Twenty-three of
that file's thirty-four declarations are items 18/19/20/22/25 under different names (or
`ENNReal.ofReal` placements) and are **not** re-declared here (see the blueprint's reuse audit);
what is genuinely new is the translation inequality `mixedBracket_translate`, which is the only
piece of real analysis in the source file and has no counterpart anywhere in Phase 2.

Still Mathlib-only: no measure theory, no `Plancherel` import. -/

/-- **Phase-3 slice 2, item 1** (source `mixedBracket_nonneg`).  The `0 ≤` form of item 18.11,
i.e. the shape `gcongr`/`positivity` side goals and `Real.sqrt`/`rpow` lemmas ask for.

Stated separately from `mixedBracket_pos` because the downstream B-typed files cite it by name. -/
theorem mixedBracket_nonneg (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mixedBracket k η :=
  (mixedBracket_pos k η).le

/-- **Phase-3 slice 2, item 2** (source `mixedBracket_rpow_nonneg`).  The `0 ≤` form of item 18.18.
The exponent is **real** (`Real.rpow`), matching the source. -/
theorem mixedBracket_rpow_nonneg (σ : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    0 ≤ mixedBracket k η ^ σ :=
  (mixedBracket_rpow_pos σ k η).le

/-- **Phase-3 slice 2, item 4.  The Peetre translation inequality for the mixed bracket**
(source `mixedBracket_translate`), on the **whole** frequency range — every `k`, every pair
`(η, ξ)` of velocity frequencies:

`⟨k, η + ξ⟩ ≤ √2 · ⟨k, η⟩ · ⟨0, ξ⟩`.

Only the velocity-frequency leg is translated; the lattice frequency `k` is untouched, and the
second factor carries the **ambient** position dimension `d` at the zero lattice frequency (which
`mixedBracket_lattice_zero`, in `SourceNormalized/Words.lean`, converts to `velocityBracket ξ`).

**Stronger than the source**, which states the same inequality with the constant `2`: squaring and
keeping the exact cross term gives the identity
`2(1+|k|²+a²)(1+b²) − (1+|k|²+(a+b)²) = 1+|k|²+(a−b)²+2|k|²b²+2a²b² ≥ 0`
(with `a = ‖η‖`, `b = ‖ξ‖`), so the Peetre constant `√2` already works.  The source's own constant
is shipped as `mixedBracket_translate_two`.  Neither constant is sharp: the sharp one is `2/√3`,
attained at `k = 0`, `η = ξ` with `‖η‖² = 1/2`.

**Generalized by `mixedBracket_peetre`** (Phase-3 slice 4, item 4a.9), which moves *both* legs with
the same constant `√2`; this lemma is its `k₂ = 0` case.  The two are kept as independent proofs
(this one is left byte-for-byte as audited). -/
theorem mixedBracket_translate (k : Fin d → ℤ) (η ξ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k (η + ξ) ≤ Real.sqrt 2 * mixedBracket k η * mixedBracket (0 : Fin d → ℤ) ξ := by
  have hR : 0 ≤ Real.sqrt 2 * mixedBracket k η * mixedBracket (0 : Fin d → ℤ) ξ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (mixedBracket_nonneg k η))
      (mixedBracket_nonneg (0 : Fin d → ℤ) ξ)
  have hsq : mixedBracket k (η + ξ) ^ 2
      ≤ (Real.sqrt 2 * mixedBracket k η * mixedBracket (0 : Fin d → ℤ) ξ) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hadd : ‖η + ξ‖ ^ 2 ≤ (‖η‖ + ‖ξ‖) ^ 2 := by
      have h := norm_add_le η ξ
      nlinarith [norm_nonneg (η + ξ), norm_nonneg η, norm_nonneg ξ]
    rw [mul_pow, mul_pow, h2]
    simp only [mixedBracket_sq, latticeNorm_zero]
    nlinarith [hadd, sq_nonneg (‖η‖ - ‖ξ‖), sq_nonneg (latticeNorm k), norm_nonneg η,
      norm_nonneg ξ, mul_nonneg (sq_nonneg (latticeNorm k)) (sq_nonneg ‖ξ‖),
      mul_nonneg (sq_nonneg ‖η‖) (sq_nonneg ‖ξ‖)]
  calc mixedBracket k (η + ξ)
      = Real.sqrt (mixedBracket k (η + ξ) ^ 2) :=
        (Real.sqrt_sq (mixedBracket_nonneg k (η + ξ))).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * mixedBracket k η * mixedBracket (0 : Fin d → ℤ) ξ) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * mixedBracket k η * mixedBracket (0 : Fin d → ℤ) ξ := Real.sqrt_sq hR

/-- **Phase-3 slice 2, item 4b** (source `mixedBracket_translate`, the source's own constant):

`⟨k, η + ξ⟩ ≤ 2 · ⟨k, η⟩ · ⟨0, ξ⟩`.

A corollary of `mixedBracket_translate` via `√2 ≤ 2`; kept so the source's letter stays available
by name.  Prefer the `√2` form. -/
theorem mixedBracket_translate_two (k : Fin d → ℤ) (η ξ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k (η + ξ) ≤ 2 * mixedBracket k η * mixedBracket (0 : Fin d → ℤ) ξ := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine (mixedBracket_translate k η ξ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (mixedBracket_nonneg k η))
    (mixedBracket_nonneg (0 : Fin d → ℤ) ξ)

/-! ## Addition for Phase-3 slice 3 — continuity of real powers of the bracket

Phase-3 slice 3 item P3.3.2, re-homing
`TestProject/PDE/HarmonicAnalysis/GevreySymbolBounds.lean`'s regularity layer.  That file has no
`rpow`-continuity lemma of its own — it inlines `.rpow_const` inside `continuous_mSymbol_eta` — so
this is an unlabelled helper, named here because Phase 2 stated only the *measurable* companion.

Still Mathlib-only: no measure theory, no `Plancherel` import. -/

/-- **Phase-3 slice 3, item 2.**  Every real power of the mixed bracket is **continuous** in the
velocity frequency (for each fixed lattice frequency `k`).

This is literally the first half of item 23.26's existing proof, which constructs exactly this
continuity and then discards it via `.measurable`; 23.26 is deliberately left byte-for-byte
unchanged (the slice is purely additive), so the two overlap.

**No side condition on `σ`**, matching 23.26: `Continuous.rpow_const` asks for `f η ≠ 0 ∨ 0 ≤ σ`,
and the left disjunct holds outright by `mixedBracket_pos` (item 18.11).  The exponent is
**real** (`Real.rpow`) throughout. -/
theorem continuous_mixedBracket_rpow (σ : ℝ) (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin n) => mixedBracket k η ^ σ :=
  (continuous_mixedBracket k).rpow_const fun η => Or.inl (mixedBracket_pos k η).ne'

/-! ## Additions for Phase-3 slice 4 — lattice additivity, integer quantization, and the two-leg
bracket inequalities

Phase-3 slice 4 items 4a.3–4a.10, re-homing the lattice/bracket geometry of
`TestProject/PDE/HarmonicAnalysis/MixedBracketGeometry.lean`.  Three groups:

* **the additive API of `latticeToEuclidean`/`latticeNorm`** (items 4a.3–4a.5).  Phase 2 built
  `latticeNorm_nonneg`/`_eq_zero`/`_pos` but no additivity and no `smul` lemma;
  `latticeToEuclidean_neg` exists in `SourceNormalized/Shear.lean`, i.e. away from its object.
  Item 4a.4 is the **norm-instance payoff**: because `latticeNorm` is *defined* as an
  `EuclideanSpace` norm (item 18.3), the ℓ²-triangle inequality is inherited in one line, and it is
  what replaces the source's coordinatewise `Finset.sum_le_sum` steps.  Item 4a.5 likewise collapses
  three source declarations (`sum_sq_smul_latticeVecToX`, `etaFreqSq_smul_latticeVecToX`,
  `sqrt_etaFreqSq_smul_latticeVecToX`) into one `norm_smul`.
* **the integer quantization of the lattice** (items 4a.6–4a.8), the source's milestone **R1**.
  This is genuinely new to `AnalysisBase`: nothing in the repo previously used the *integrality* of
  `k` — a nonzero lattice point is not merely at positive distance from the origin
  (`latticeNorm_pos`, 18.9), it is at distance `≥ 1`.  The whole content is `Int.one_le_abs`.
* **the two-leg inequalities** (items 4a.9, 4a.10), where the sum moves in *both* the lattice and
  the velocity slot.

⚠️ **Three different inequalities about a bracket of a sum now live in this file.**  They are not
interchangeable and the constants differ:

* `mixedBracket_translate` (slice 2) moves the **velocity leg only**, at fixed `k`:
  `⟨k, η + ξ⟩ ≤ √2 · ⟨k, η⟩ · ⟨0, ξ⟩`.
* `mixedBracket_peetre` (4a.9) moves **both legs**:
  `⟨k₁ + k₂, η₁ + η₂⟩ ≤ √2 · ⟨k₁, η₁⟩ · ⟨k₂, η₂⟩`.
* `mixedBracket_add_le` (4a.10) moves **both legs**:
  `⟨k₁ + k₂, η₁ + η₂⟩ ≤ ⟨k₁, η₁⟩ + ⟨k₂, η₂⟩`.

`mixedBracket_peetre` is a *submultiplicative* (Peetre) bound and strictly generalizes
`mixedBracket_translate` (its `k₂ = 0` case).  `mixedBracket_add_le` is the *triangle* inequality:
its right-hand side is a **sum**, its constant is `1`, and it belongs to a different family — a
reader who applies the Peetre constant `√2` to it, or the additive form where a product is needed,
gets a wrong estimate.

Still Mathlib-only: no measure theory, no `Plancherel` import.  ⚠️ Standing trap: `latticeNorm k`
is **not** `‖k‖` (the `Pi` sup norm); item 4a.5 is the only declaration in this slice where a
`‖·‖`/`latticeNorm` conversion happens, and it happens on `r • latticeToEuclidean k`, which does
live in `EuclideanSpace`. -/

/-- **Phase-3 slice 4, item 4a.3** (unlabelled helper).  The lattice embedding is additive:

`latticeToEuclidean (k₁ + k₂) = latticeToEuclidean k₁ + latticeToEuclidean k₂`.

Coordinatewise `Int.cast_add`.  The negation companion `latticeToEuclidean_neg` (same proof idiom)
lives in `SourceNormalized/Shear.lean`; this slice adds the additivity lemma beside its object and
leaves the negation lemma where it is. -/
theorem latticeToEuclidean_add (k₁ k₂ : Fin d → ℤ) :
    latticeToEuclidean (k₁ + k₂) = latticeToEuclidean k₁ + latticeToEuclidean k₂ := by
  refine PiLp.ext fun i => ?_
  simp

/-- **Phase-3 slice 4, item 4a.4** (unlabelled helper).  **The triangle inequality for the lattice
ℓ²-norm**:

`|k₁ + k₂| ≤ |k₁| + |k₂|`.

This is the norm-instance upgrade in one line: `latticeNorm` is *defined* as a `EuclideanSpace`
norm (item 18.3), so `norm_add_le` applies after `latticeToEuclidean_add`.  In the source, whose
ambient type carries the `Pi` **sup** norm, the corresponding steps are done by hand as
coordinatewise `Finset.sum_le_sum` estimates inside `mixedBracket_peetre`/`mixedBracket_add_le`. -/
theorem latticeNorm_add_le (k₁ k₂ : Fin d → ℤ) :
    latticeNorm (k₁ + k₂) ≤ latticeNorm k₁ + latticeNorm k₂ := by
  simp only [latticeNorm, latticeToEuclidean_add]
  exact norm_add_le _ _

/-- **Phase-3 slice 4, item 4a.5** (source `sum_sq_smul_latticeVecToX`,
`etaFreqSq_smul_latticeVecToX`, `sqrt_etaFreqSq_smul_latticeVecToX` — **all three collapse here**).
The Euclidean magnitude of a real multiple of an embedded lattice point:

`‖r • latticeToEuclidean k‖ = |r| · |k|`.

**Stronger than the source**, which states its `√`-form only for `r ≥ 0` and writes `r` where `|r|`
belongs: the `|r|` form holds for every real `r`.  The two squared forms the source states
separately follow from this by `mul_pow` and `sq_abs` at their point of use, so no squared variant
is stated here.  Same idiom as `norm_freqDir` (`SourceNormalized/LineChange.lean`). -/
theorem norm_smul_latticeToEuclidean (r : ℝ) (k : Fin d → ℤ) :
    ‖r • latticeToEuclidean k‖ = |r| * latticeNorm k := by
  rw [norm_smul, Real.norm_eq_abs, latticeNorm]

/-- **Phase-3 slice 4, item 4a.6** (source `one_le_latticeFreqSq`, milestone **R1**).  **The
integer-quantization lower bound**: a nonzero lattice frequency has squared ℓ²-norm at least `1`,

`1 ≤ |k|²`  for `k ≠ 0`.

This is where the *integrality* of `k` is used for the first time in `AnalysisBase`: some
coordinate `k j` is a nonzero integer, hence `1 ≤ |k j|` (`Int.one_le_abs`), hence `1 ≤ (k j)²`,
which is one term of the coordinate sum `|k|² = ∑ᵢ kᵢ²` (item 18.6).  Contrast
`latticeNorm_pos` (18.9), which gives only `0 < |k|` and holds for any normed lattice.

Vacuous at `d = 0`, where `k ≠ 0` is unsatisfiable — as in the source. -/
theorem one_le_latticeNorm_sq {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ latticeNorm k ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  rw [latticeNorm_sq]
  have habs : (1 : ℝ) ≤ |(k j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by simpa using hj)
  have h1 : (1 : ℝ) ≤ ((k j : ℝ)) ^ 2 := by
    nlinarith [habs, abs_nonneg ((k j : ℝ)), sq_abs ((k j : ℝ))]
  exact h1.trans (Finset.single_le_sum (f := fun i : Fin d => ((k i : ℝ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- **Phase-3 slice 4, item 4a.7** (source `one_le_sqrt_latticeFreqSq`, milestone **R1**).  The
unsquared integer-quantization bound,

`1 ≤ |k|`  for `k ≠ 0`.

The source writes this as `1 ≤ √(latticeFreqSq k)`; that **is** this statement, because
`latticeNorm k = √(∑ᵢ kᵢ²)` (item 18.5) — the repo's `√`-free spelling is the standing
`Multiplier/Bracket` invariant, so the substitution is exact modulo spelling and narrows nothing.

Vacuous at `d = 0`. -/
theorem one_le_latticeNorm {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ latticeNorm k := by
  nlinarith [one_le_latticeNorm_sq hk, latticeNorm_nonneg k]

/-- **Phase-3 slice 4, item 4a.8** (source `sqrt_two_le_mixedBracket`, milestone **R1**).  Off the
zero mode the mixed bracket is bounded below by `√2`, uniformly in the velocity frequency:

`√2 ≤ ⟨k, η⟩`  for `k ≠ 0`.

The hypothesis `k ≠ 0` is **essential** here, and this is the one place in the slice where it is:
`⟨k, η⟩² = 1 + |k|² + ‖η‖² ≥ 1 + 1 + 0`, where the second `1` is item 4a.6.  Off the lattice — i.e.
without `k ≠ 0` — only the universal `1 ≤ ⟨k, η⟩` (item 18.12) is available, and it is sharp at
`k = 0`, `η = 0`.

Vacuous at `d = 0`. -/
theorem sqrt_two_le_mixedBracket {k : Fin d → ℤ} (hk : k ≠ 0) (η : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt 2 ≤ mixedBracket k η := by
  rw [mixedBracket]
  exact Real.sqrt_le_sqrt (by nlinarith [one_le_latticeNorm_sq hk, sq_nonneg ‖η‖])

/-- **Phase-3 slice 4, item 4a.9.  The two-leg Peetre inequality for the mixed bracket** (source
`mixedBracket_peetre`), on the whole frequency range — every pair of lattice frequencies, every
pair of velocity frequencies:

`⟨k₁ + k₂, η₁ + η₂⟩ ≤ √2 · ⟨k₁, η₁⟩ · ⟨k₂, η₂⟩`.

**Strictly generalizes `mixedBracket_translate`** (Phase-3 slice 2), which is the case `k₂ = 0`
with only the velocity leg moving; the constant `√2` is the same and is not sharp (the sharp
one-leg constant is `2/√3`).  ⚠️ Not to be confused with `mixedBracket_add_le`, the *triangle*
inequality, whose right-hand side is a **sum** with constant `1`.

Proof: square both sides.  With `aᵢ = |kᵢ|`, `bᵢ = ‖ηᵢ‖`, `A = a₁² + b₁²`, `B = a₂² + b₂²`, the
triangle inequalities `latticeNorm_add_le` (4a.4) and `norm_add_le` reduce the goal to the identity

`2(1 + A)(1 + B) − (1 + (a₁ + a₂)² + (b₁ + b₂)²) = 1 + 2AB + (a₁ − a₂)² + (b₁ − b₂)²`,

whose right-hand side is a sum of nonnegative terms. -/
theorem mixedBracket_peetre (k₁ k₂ : Fin d → ℤ) (η₁ η₂ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (k₁ + k₂) (η₁ + η₂)
      ≤ Real.sqrt 2 * mixedBracket k₁ η₁ * mixedBracket k₂ η₂ := by
  have hR : 0 ≤ Real.sqrt 2 * mixedBracket k₁ η₁ * mixedBracket k₂ η₂ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (mixedBracket_nonneg k₁ η₁))
      (mixedBracket_nonneg k₂ η₂)
  have hL : latticeNorm (k₁ + k₂) ^ 2 ≤ (latticeNorm k₁ + latticeNorm k₂) ^ 2 := by
    have h := latticeNorm_add_le k₁ k₂
    nlinarith [latticeNorm_nonneg (k₁ + k₂), latticeNorm_nonneg k₁, latticeNorm_nonneg k₂]
  have hE : ‖η₁ + η₂‖ ^ 2 ≤ (‖η₁‖ + ‖η₂‖) ^ 2 := by
    have h := norm_add_le η₁ η₂
    nlinarith [norm_nonneg (η₁ + η₂), norm_nonneg η₁, norm_nonneg η₂]
  have hsq : mixedBracket (k₁ + k₂) (η₁ + η₂) ^ 2
      ≤ (Real.sqrt 2 * mixedBracket k₁ η₁ * mixedBracket k₂ η₂) ^ 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, mul_pow, h2]
    simp only [mixedBracket_sq]
    nlinarith [hL, hE, sq_nonneg (latticeNorm k₁ - latticeNorm k₂), sq_nonneg (‖η₁‖ - ‖η₂‖),
      mul_nonneg (by positivity : (0 : ℝ) ≤ latticeNorm k₁ ^ 2 + ‖η₁‖ ^ 2)
        (by positivity : (0 : ℝ) ≤ latticeNorm k₂ ^ 2 + ‖η₂‖ ^ 2)]
  calc mixedBracket (k₁ + k₂) (η₁ + η₂)
      = Real.sqrt (mixedBracket (k₁ + k₂) (η₁ + η₂) ^ 2) :=
        (Real.sqrt_sq (mixedBracket_nonneg _ _)).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * mixedBracket k₁ η₁ * mixedBracket k₂ η₂) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * mixedBracket k₁ η₁ * mixedBracket k₂ η₂ := Real.sqrt_sq hR

/-- **Phase-3 slice 4, item 4a.10.  The triangle (Minkowski) inequality for the mixed bracket**
(source `mixedBracket_add_le`):

`⟨k₁ + k₂, η₁ + η₂⟩ ≤ ⟨k₁, η₁⟩ + ⟨k₂, η₂⟩`.

⚠️ This is **not** in the `mixedBracket_translate`/`mixedBracket_peetre` family: the right-hand
side is a **sum**, the constant is `1`, and it is the statement that `(k, η) ↦ ⟨k, η⟩` is
subadditive rather than submultiplicative.  Neither bound implies the other.

**Proof-route divergence from the source, recorded for the audit.**  The source assembles the two
frequencies into single vectors `u, v : Fin d ⊕ Fin n → ℝ`, computes
`mixedFreqSq (k₁ + k₂) (η₁ + η₂) = A + B + 2⟪u, v⟫` through `Fintype.sum_sum_type`, and applies
`Real.sum_mul_le_sqrt_mul_sqrt` (≈70 source lines).  Here the Cauchy–Schwarz content is the
three-variable Lagrange identity (with `aᵢ = |kᵢ|`, `bᵢ = ‖ηᵢ‖`)

`(1 + a₁² + b₁²)(1 + a₂² + b₂²) − (1 + a₁a₂ + b₁b₂)² = (a₁−a₂)² + (b₁−b₂)² + (a₁b₂−a₂b₁)²`,

giving `1 + a₁a₂ + b₁b₂ ≤ ⟨k₁, η₁⟩ · ⟨k₂, η₂⟩` (`key` below, with the sign case-split that
un-squaring needs), after which the squared triangle inequality is linear in the atoms.  **No
`Sum`-type re-indexing, no `Real.sum_mul_le_sqrt_mul_sqrt`, and no `mixedFreqSq`** appears: the
statement is identical, the route is not. -/
theorem mixedBracket_add_le (k₁ k₂ : Fin d → ℤ) (η₁ η₂ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket (k₁ + k₂) (η₁ + η₂) ≤ mixedBracket k₁ η₁ + mixedBracket k₂ η₂ := by
  have hX0 : 0 ≤ mixedBracket k₁ η₁ := mixedBracket_nonneg k₁ η₁
  have hY0 : 0 ≤ mixedBracket k₂ η₂ := mixedBracket_nonneg k₂ η₂
  have hL : latticeNorm (k₁ + k₂) ^ 2 ≤ (latticeNorm k₁ + latticeNorm k₂) ^ 2 := by
    have h := latticeNorm_add_le k₁ k₂
    nlinarith [latticeNorm_nonneg (k₁ + k₂), latticeNorm_nonneg k₁, latticeNorm_nonneg k₂]
  have hE : ‖η₁ + η₂‖ ^ 2 ≤ (‖η₁‖ + ‖η₂‖) ^ 2 := by
    have h := norm_add_le η₁ η₂
    nlinarith [norm_nonneg (η₁ + η₂), norm_nonneg η₁, norm_nonneg η₂]
  -- Cauchy–Schwarz for the two frequency pairs, via the Lagrange identity.
  have key : 1 + latticeNorm k₁ * latticeNorm k₂ + ‖η₁‖ * ‖η₂‖
      ≤ mixedBracket k₁ η₁ * mixedBracket k₂ η₂ := by
    rcases le_or_gt (1 + latticeNorm k₁ * latticeNorm k₂ + ‖η₁‖ * ‖η₂‖) 0 with hc | hc
    · exact hc.trans (mul_nonneg hX0 hY0)
    · have hsq : (1 + latticeNorm k₁ * latticeNorm k₂ + ‖η₁‖ * ‖η₂‖) ^ 2
          ≤ (mixedBracket k₁ η₁ * mixedBracket k₂ η₂) ^ 2 := by
        rw [mul_pow, mixedBracket_sq, mixedBracket_sq]
        nlinarith [sq_nonneg (latticeNorm k₁ - latticeNorm k₂), sq_nonneg (‖η₁‖ - ‖η₂‖),
          sq_nonneg (latticeNorm k₁ * ‖η₂‖ - latticeNorm k₂ * ‖η₁‖)]
      nlinarith [hsq, mul_nonneg hX0 hY0, hc]
  have hsq2 : mixedBracket (k₁ + k₂) (η₁ + η₂) ^ 2
      ≤ (mixedBracket k₁ η₁ + mixedBracket k₂ η₂) ^ 2 := by
    nlinarith [hL, hE, key, mixedBracket_sq (k₁ + k₂) (η₁ + η₂), mixedBracket_sq k₁ η₁,
      mixedBracket_sq k₂ η₂]
  calc mixedBracket (k₁ + k₂) (η₁ + η₂)
      = Real.sqrt (mixedBracket (k₁ + k₂) (η₁ + η₂) ^ 2) :=
        (Real.sqrt_sq (mixedBracket_nonneg _ _)).symm
    _ ≤ Real.sqrt ((mixedBracket k₁ η₁ + mixedBracket k₂ η₂) ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = mixedBracket k₁ η₁ + mixedBracket k₂ η₂ := Real.sqrt_sq (by linarith)

/-! ## Addition for Phase-3 slice 5, group E — the lattice-only bracket

Phase-3 slice 5 items E3/E4 (source `latticeBracket`, in
`TestProject/PDE/HarmonicAnalysis/TrilinearShiftConvolution.lean`).  Decision **P3.5-F5-A**:
`latticeBracket` is defined as the **velocity-dimension-zero specialization of `mixedBracket`**,
exactly the way `velocityBracket` (item 25.1) is defined as the *lattice*-dimension-zero one.  The
two degenerate brackets are therefore mirror images and neither introduces a second `√(1 + …)`
encoding, which this file's docstring forbids.

The payoff is immediate: `0 ≤ ⟨k⟩`, `1 ≤ ⟨k⟩` and `0 < ⟨k⟩` — three declarations in the source —
are `mixedBracket_nonneg k 0`, `one_le_mixedBracket k 0` and `mixedBracket_pos k 0`, so they are
**not** re-emitted here. -/

/-- **Phase-3 slice 5, item E3.  The lattice Japanese bracket** (source `latticeBracket`):

`⟨k⟩ = (1 + |k|²)^{1/2}`   for `k ∈ ℤ^d`,

encoded as `mixedBracket k` at velocity-frequency dimension `0` (decision P3.5-F5-A).  Item E4 is
the display certificate that this is the intended real number; the source spells it
`√(1 + latticeFreqSq k)`, and `latticeFreqSq = latticeNorm ^ 2` is item 18.6 (`latticeNorm_sq`).

Positivity facts come from the mixed bracket directly: use `mixedBracket_nonneg k 0`,
`one_le_mixedBracket k 0`, `mixedBracket_pos k 0`. -/
noncomputable def latticeBracket (k : Fin d → ℤ) : ℝ :=
  mixedBracket k (0 : EuclideanSpace ℝ (Fin 0))

/-- **Phase-3 slice 5, item E4.**  The display certificate for `latticeBracket`: it *is*
`√(1 + |k|²)`, the source's own spelling.  Immediate from item 23.27
(`mixedBracket_of_velocity_dim_zero`). -/
theorem latticeBracket_eq_sqrt (k : Fin d → ℤ) :
    latticeBracket k = Real.sqrt (1 + latticeNorm k ^ 2) :=
  mixedBracket_of_velocity_dim_zero k 0

end CylinderFourier
