import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Words
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities

/-!
# The mixed bracket and the Sobolev–Gevrey weight along the frequency line  (`n = d`)

Phase-3 slice 4, run 4b — items 4b.1–4b.11.  The source's milestones **M003** (the on-line
bracket and the separation vector), **M004** (R3(i) increment bound), **M005** (R3(ii)
power-increment bound), **M006** (R3(iii) ratio bound), **M008** (R5(b) time-weight split, the
`C_β = 2^{β/2}` export) and **M009** (R4 Sobolev–Gevrey weight ratio bound, the `sgWeight`
export).

Throughout, with `k : Fin d → ℤ` a lattice frequency:

* the **on-line bracket** is `B(t, k) := mixedBracket k (t • latticeToEuclidean k)` — the mixed
  bracket evaluated on the velocity frequency `η = t·k`, i.e. *on the frequency line* through the
  origin in the direction of `k`;
* the **separation vector** is `k r := r • latticeToEuclidean k`, with velocity bracket
  `⟨k r⟩ = velocityBracket (r • latticeToEuclidean k)` and Euclidean magnitude
  `‖k r‖ = |r| · latticeNorm k` (`norm_smul_latticeToEuclidean`, item 4a.5).

## Equal dimensions, and why that is *not* a weakening here

Every declaration takes a **single** dimension parameter `d`: the frequency line feeds a
`d`-dimensional lattice vector into the velocity-frequency slot, so `mixedBracket k
(t • latticeToEuclidean k)` only typechecks at `n = d`.  ⚠️ Unlike
`SourceNormalized/LineChange.lean` (fork `F9-A`, weakening (l)), **this restriction is the
source's own**: its M003–M009 layer is
welded at `n = d` in exactly the same way, so every item here is an *exact* re-typing and **no
weakening is disclosed**.  The `d`/`n`-generic content of the same source file lives in
`Multiplier/Bracket.lean` (run 4a, items 4a.3–4a.10) and `SourceNormalized/Words.lean`
(items 4a.11, 4a.12).

## The norm instance does the source's coordinate work

On `EuclideanSpace ℝ (Fin d)` the ℓ²-norm satisfies `‖η‖² = ∑ⱼ ηⱼ²`, so the source's three
coordinatewise `smul` computations (`sum_sq_smul_latticeVecToX`, `etaFreqSq_smul_latticeVecToX`,
`sqrt_etaFreqSq_smul_latticeVecToX`) are the single `norm_smul_latticeToEuclidean` (item 4a.5), and
the sign case-split of `mul_latticeNorm_le_mixedBracket_onLine` collapses into
`norm_le_mixedBracket` (item 18.16).  The source's `Real.sqrt (latticeFreqSq k)` is `latticeNorm k`
(`latticeNorm_sq`, item 18.6) — `exact modulo spelling`, never a narrowing.  There are **no
integrals and no measurability statements** in this module.

## Positivity is always supplied by name

`positivity` and `gcongr` cannot see through `mixedBracket`, `velocityBracket` or
`sobolevGevreyWeight` (all three are `noncomputable def`s with no positivity extension), so every
bracket/weight nonnegativity side condition below is discharged explicitly by
`one_le_mixedBracket_onLine`, `mixedBracket_nonneg`, `mixedBracket_rpow_pos`,
`(velocityBracket_pos _).le` or `sobolevGevreyWeight_nonneg`.  Per fork **P3-16-A**, the
`0 ≤ velocityBracket …` side conditions come from `(velocityBracket_pos _).le` (`Words.lean`) and
**not** by importing `SourceNormalized/VelocityMoments`, which would pull measure theory into a
module with no integrals.

Every real power is `Real.rpow`, and every occurrence of the constant is written
`(2 : ℝ) ^ (σ / 2)` — the only natural exponents in this file are the `^ 2`s of items 4b.1/4b.2.

## Imports

`SourceNormalized.Words` (for `velocityBracket`), `Multiplier.Weight` (for `sobolevGevreyWeight`)
and `FunctionSpaces.GevreyScalarInequalities` (for `rpow_sub_rpow_le_rpow_sub` and `sqrt_rpow`,
items 4a.1/4a.2) — the repo's first `Cylinder/ → FunctionSpaces/` import edge, authorized by fork
**P3-21-A**.  No existing module sees both `velocityBracket` and `sobolevGevreyWeight`, which is
why item 4b.10 forces a new file (fork **P3-16-A**).

## Main declarations

* `mixedBracket_onLine_sq` (4b.1) — **A1**, `B(t,k)² = 1 + (1 + t²)|k|²`.  The most-cited
  declaration of the source file, and the only one Wave C's `TrilinearEstimate` consumes.
* `velocityBracket_smul_latticeToEuclidean_sq` (4b.2) — `⟨k r⟩² = 1 + r²|k|²`.
* `one_le_mixedBracket_onLine` (4b.3) — the named on-line instance of `one_le_mixedBracket`.
* `mixedBracket_onLine_mono` (4b.4) — **A3**, monotone in `t` on `[0, ∞)`.
* `mul_latticeNorm_le_mixedBracket_onLine` (4b.5) — `t|k| ≤ B(t,k)` for every real `t`.
* `mixedBracket_onLine_increment_le` (4b.6) — **M004 / R3(i)**.
* `mixedBracket_onLine_rpow_increment_le` (4b.7) — **M005 / R3(ii)**.
* `mixedBracket_onLine_ratio_rpow_le` (4b.8) — **M006 / R3(iii)**.
* `velocityBracket_onLine_time_weight_le` (4b.9) — **M008 / R5(b)**, the `C_β = 2^{β/2}` export.
* **`sobolevGevreyWeight_onLine_ratio_le` (4b.10)** — **M009 / R4**, the weight-ratio payoff.
* `sobolevGevreyWeight_onLine_self_bound` (4b.11) — the degenerate `r = 0` corollary.
* `mixedBracket_onLine_le_latticeBracket_mul` (T3) — **M005 step 2**, `B(t,k) ≤ ⟨k⟩·√(1+t²)`.

## Phase-3 slice 6 addendum — the on-line bracket split

Item **T3** at the foot of the file re-homes the `M005` step-2 inequality of
`TestProject/PDE/HarmonicAnalysis/TrilinearEstimate.lean`.  It sits here rather than in
`Cylinder/Trilinear/` because it is a pure bracket inequality whose **only** input is item 4b.1
`mixedBracket_onLine_sq` above (plus `latticeBracket_eq_sqrt`, item E4, already visible through
`SourceNormalized/Words → Multiplier/Bracket`): the file gains **no new import** for it, and there
are still no integrals and no measurability statements in this module.
-/

namespace CylinderFourier

variable {d : ℕ}

/-! ## Items 4b.1–4b.5 — the on-line bracket and the separation vector (source milestone M003)

Everything in this section is stated for a **general** `k` (no `k ≠ 0`): the on-line identities and
algebraic splits hold for all `k`, and only the universal `⟨·, ·⟩ ≥ 1` is used.  In particular all
five items are true and non-vacuous at `d = 0`, where `latticeNorm 0 = 0` and `B(t, 0) = 1`. -/

/-- **Phase-3 slice 4, item 4b.1** (source `mixedBracket_onLine_sq`, **A1**).  The on-line
bracket-squared identity:

`B(t,k)² = 1 + (1 + t²)·|k|²`,  where  `B(t,k) = mixedBracket k (t • latticeToEuclidean k)`.

⭐ The most-cited declaration of the source file, and the **only** one Wave C's `TrilinearEstimate`
consumes from this slice.  The source re-proves it locally "so this infra module stays in the
`HarmonicAnalysis` layer and does not import `Transport`"; the same reason applies here, and nothing
in `AnalysisBase/Transport/` states it.

sympy-verified: `1 + L + t²L = 1 + (1 + t²)L`, residual `0`. -/
theorem mixedBracket_onLine_sq (t : ℝ) (k : Fin d → ℤ) :
    mixedBracket k (t • latticeToEuclidean k) ^ 2 = 1 + (1 + t ^ 2) * latticeNorm k ^ 2 := by
  rw [mixedBracket_sq, norm_smul_latticeToEuclidean, mul_pow, sq_abs]
  ring

/-- **Phase-3 slice 4, item 4b.2** (source `velocityBracket_smul_latticeVecToX_sq`).  The
separation-vector velocity bracket squared:

`⟨k r⟩² = 1 + r²·|k|²`,  where  `⟨k r⟩ = velocityBracket (r • latticeToEuclidean k)`.

**No `Real.sqrt` side condition** is discharged: the source needs its
`velocityBracket_sq_arg_nonneg`, whereas `velocityBracket_sq` (item 25.1) is hypothesis-free.  This
is where slice 1's audit finding **F5** — "the slice that re-homes `MixedBracketGeometry` will need
to inline the one-line `positivity` call" — is discharged as *unnecessary*. -/
theorem velocityBracket_smul_latticeToEuclidean_sq (r : ℝ) (k : Fin d → ℤ) :
    velocityBracket (r • latticeToEuclidean k) ^ 2 = 1 + r ^ 2 * latticeNorm k ^ 2 := by
  rw [velocityBracket_sq, norm_smul_latticeToEuclidean, mul_pow, sq_abs]

/-- **Phase-3 slice 4, item 4b.3** (source `one_le_mixedBracket_onLine`).  The universal lower
bound on the frequency line:

`1 ≤ B(t,k)`  for every real `t` and every `k`.

A **named instance** of `one_le_mixedBracket` (item 18.12) at `η = t • latticeToEuclidean k`, with
zero new content — named because the source names it, because five proofs *inside* this slice cite
it, and because it is the on-line input with the most downstream cites (11).  Fork **P3-22-A**. -/
theorem one_le_mixedBracket_onLine (t : ℝ) (k : Fin d → ℤ) :
    1 ≤ mixedBracket k (t • latticeToEuclidean k) :=
  one_le_mixedBracket k (t • latticeToEuclidean k)

/-- **Phase-3 slice 4, item 4b.4** (source `mixedBracket_onLine_mono`, **A3**).  Monotonicity of
the on-line bracket on `[0, ∞)`:

`B(τ,k) ≤ B(t,k)`  for  `0 ≤ τ ≤ t`.

⚠️ **`hτ` is load-bearing here** (unlike items 4b.6 and 4b.8, fork **P3-17-A**, where the source's
`0 ≤ τ` is unused): at `τ = -2`, `t = 1` the conclusion is false, because the inner comparison is
`τ² ≤ t²`. -/
theorem mixedBracket_onLine_mono {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : τ ≤ t) (k : Fin d → ℤ) :
    mixedBracket k (τ • latticeToEuclidean k) ≤ mixedBracket k (t • latticeToEuclidean k) := by
  rw [mixedBracket, mixedBracket]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_smul_latticeToEuclidean, norm_smul_latticeToEuclidean, mul_pow, mul_pow, sq_abs,
    sq_abs]
  have hsq : τ ^ 2 ≤ t ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (latticeNorm k))]

/-- **Phase-3 slice 4, item 4b.5** (source `mul_sqrt_latticeFreqSq_le_mixedBracket_onLine`).  The
separation lower bound:

`t·|k| ≤ B(t,k)`  for **every** real `t` (for `t < 0` the left side is nonpositive while `B ≥ 1`).

**Proof-route divergence, disclosed**: the source splits on the sign of `t` and re-derives the
bound from `mixedBracket_def` in each branch, because on its ambient sup-normed `X d` the quantity
`t·√(latticeFreqSq k)` is *not* a norm.  Here it is `‖t • latticeToEuclidean k‖` (item 4a.5) and
`norm_le_mixedBracket` (18.16) already says a velocity-frequency norm is `≤` the bracket, so the
case split disappears into a three-step `calc`.  The **statement** is the source's, verbatim modulo
`latticeNorm k` for `√(latticeFreqSq k)`. -/
theorem mul_latticeNorm_le_mixedBracket_onLine (t : ℝ) (k : Fin d → ℤ) :
    t * latticeNorm k ≤ mixedBracket k (t • latticeToEuclidean k) := by
  calc t * latticeNorm k
      ≤ |t| * latticeNorm k :=
        mul_le_mul_of_nonneg_right (le_abs_self t) (latticeNorm_nonneg k)
    _ = ‖t • latticeToEuclidean k‖ := (norm_smul_latticeToEuclidean t k).symm
    _ ≤ mixedBracket k (t • latticeToEuclidean k) := norm_le_mixedBracket k _

/-! ## Items 4b.6–4b.8 — the increment chain M004 → M005 → M006

The three source milestones R3(i)/(ii)/(iii), in order: the bracket increment along the line is
controlled by the separation magnitude, then its `s`-power increment, then its `σ`-power ratio.
Each item consumes the previous one plus item 4b.5.

⚠️ Items 4b.6 and 4b.8 **drop the source's `(hτ : 0 ≤ τ)`** (fork **P3-17-A**): the source's own
proofs never mention it — both route through `mul_latticeNorm_le_mixedBracket_onLine`, which holds
for every real `t`, and through the universal `B(·,k) ≥ 1`, so only `τ ≤ t` is ever needed.  Item
4b.7 **keeps** it, because its route genuinely needs the monotonicity of item 4b.4. -/

/-- **Phase-3 slice 4, item 4b.6** (source `mixedBracket_onLine_increment_le`, milestone
**M004 / R3(i)**, `lemma_003`).  The increment difference bound:

`B(t,k) - B(τ,k) ≤ |k|·(t - τ)`  for  `τ ≤ t`.

The difference-of-squares route: item 4b.1 gives
`(B(t) - B(τ))·(B(t) + B(τ)) = (t² - τ²)|k|²`, item 4b.5 gives `(t + τ)|k| ≤ B(t) + B(τ)`, and the
sympy-verified factorization `(t² - τ²)|k|² = (|k|(t - τ))·((t + τ)|k|)` lets that lower bound be
multiplied by the nonnegative factor `|k|(t - τ)` before the positive factor `B(t) + B(τ)` is
cancelled.

**Stronger than the source**: its `(hτ : 0 ≤ τ)` is dropped as unnecessary (fork **P3-17-A**; its
own proof never uses it, and the statement was numerically re-checked at `τ < 0`).  Otherwise the
source's statement, with `latticeNorm k` for `√(latticeFreqSq k)`. -/
theorem mixedBracket_onLine_increment_le {τ t : ℝ} (hτt : τ ≤ t) (k : Fin d → ℤ) :
    mixedBracket k (t • latticeToEuclidean k) - mixedBracket k (τ • latticeToEuclidean k)
      ≤ latticeNorm k * (t - τ) := by
  have hBt1 : 1 ≤ mixedBracket k (t • latticeToEuclidean k) := one_le_mixedBracket_onLine t k
  have hBτ1 : 1 ≤ mixedBracket k (τ • latticeToEuclidean k) := one_le_mixedBracket_onLine τ k
  have hLBt := mul_latticeNorm_le_mixedBracket_onLine t k
  have hLBτ := mul_latticeNorm_le_mixedBracket_onLine τ k
  have hBt2 := mixedBracket_onLine_sq t k
  have hBτ2 := mixedBracket_onLine_sq τ k
  set L := latticeNorm k with hLdef
  set Bt := mixedBracket k (t • latticeToEuclidean k) with hBtdef
  set Bτ := mixedBracket k (τ • latticeToEuclidean k) with hBτdef
  -- difference of squares from the A1 identity
  have hsq : (Bt - Bτ) * (Bt + Bτ) = (t ^ 2 - τ ^ 2) * L ^ 2 := by
    rw [show (Bt - Bτ) * (Bt + Bτ) = Bt ^ 2 - Bτ ^ 2 by ring, hBt2, hBτ2]
    ring
  -- the two on-line lower bounds, summed
  have hsumlb : (t + τ) * L ≤ Bt + Bτ := by
    rw [add_mul]
    linarith
  -- the sympy-verified factorization of the right-hand side
  have hfac : (t ^ 2 - τ ^ 2) * L ^ 2 = (L * (t - τ)) * ((t + τ) * L) := by ring
  have hstep := mul_le_mul_of_nonneg_left hsumlb
    (mul_nonneg (latticeNorm_nonneg k) (sub_nonneg.mpr hτt))
  exact le_of_mul_le_mul_right (by rw [hsq, hfac]; exact hstep) (by linarith)

/-- **Phase-3 slice 4, item 4b.7** (source `mixedBracket_onLine_rpow_increment_le`, milestone
**M005 / R3(ii)**, `lemma_004`).  The power-increment bound: for `0 ≤ s ≤ 1` and `0 ≤ τ ≤ t`,

`B(t,k)^s - B(τ,k)^s ≤ (|k|·(t - τ))^s`   (`Real.rpow` throughout).

Chain: item 4b.4 orders the two brackets, `GevreyScalarInequalities.rpow_sub_rpow_le_rpow_sub`
(item 4a.1) turns the power increment into the power of the increment, item 4b.6 bounds the
increment, and `Real.rpow_le_rpow` raises that bound to `s`.

⚠️ `hτ` is **kept** here — item 4b.4's monotonicity is genuinely needed, so this is not one of the
two hypotheses fork **P3-17-A** drops. -/
theorem mixedBracket_onLine_rpow_increment_le {s τ t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) (k : Fin d → ℤ) :
    mixedBracket k (t • latticeToEuclidean k) ^ s
        - mixedBracket k (τ • latticeToEuclidean k) ^ s
      ≤ (latticeNorm k * (t - τ)) ^ s := by
  have hmono := mixedBracket_onLine_mono hτ hτt k
  have hb0 : 0 ≤ mixedBracket k (τ • latticeToEuclidean k) :=
    le_trans zero_le_one (one_le_mixedBracket_onLine τ k)
  have h1 := GevreyScalarInequalities.rpow_sub_rpow_le_rpow_sub hs0 hs1 hb0 hmono
  have h2 := Real.rpow_le_rpow (by linarith) (mixedBracket_onLine_increment_le hτt k) hs0
  linarith

/-- **Phase-3 slice 4, item 4b.8** (source `mixedBracket_onLine_ratio_rpow_le`, milestone
**M006 / R3(iii)**, `lemma_005`).  The ratio bound: for `0 ≤ σ` and `τ ≤ t`,

`(B(t,k) / B(τ,k))^σ ≤ 2^{σ/2}·⟨k(t-τ)⟩^σ`.

Three steps, as in the source.  (A) item 4b.6 plus the universal `B(τ,k) ≥ 1` give
`B(t,k)/B(τ,k) ≤ 1 + |k|(t-τ)`.  (B) the scalar Peetre step `1 + ρ ≤ √2·√(1 + ρ²)` at
`ρ = |k|(t-τ)`, proved by squaring — sympy: `2(1 + ρ²) - (1 + ρ)² = (1 - ρ)²` — with
`⟨k(t-τ)⟩² = 1 + (t-τ)²|k|²` from item 4b.2.  (C) `Real.rpow_le_rpow`, `Real.mul_rpow`, and
`GevreyScalarInequalities.sqrt_rpow` (item 4a.2) for `(√2)^σ = 2^{σ/2}`.

**Stronger than the source**: its `(hτ : 0 ≤ τ)` is dropped (fork **P3-17-A**).  Otherwise the
source's statement verbatim, including the constant `2^{σ/2}` and the `velocityBracket` spelling of
`⟨k r⟩`, with `latticeNorm k` for `√(latticeFreqSq k)`. -/
theorem mixedBracket_onLine_ratio_rpow_le {σ τ t : ℝ} (hσ : 0 ≤ σ) (hτt : τ ≤ t)
    (k : Fin d → ℤ) :
    (mixedBracket k (t • latticeToEuclidean k) / mixedBracket k (τ • latticeToEuclidean k)) ^ σ
      ≤ (2 : ℝ) ^ (σ / 2) * velocityBracket ((t - τ) • latticeToEuclidean k) ^ σ := by
  have hinc := mixedBracket_onLine_increment_le hτt k
  have hBτ1 : 1 ≤ mixedBracket k (τ • latticeToEuclidean k) := one_le_mixedBracket_onLine τ k
  have hBt0 : 0 ≤ mixedBracket k (t • latticeToEuclidean k) :=
    le_trans zero_le_one (one_le_mixedBracket_onLine t k)
  have hbrk2 := velocityBracket_smul_latticeToEuclidean_sq (t - τ) k
  have hL0 := latticeNorm_nonneg k
  set L := latticeNorm k with hLdef
  set Bt := mixedBracket k (t • latticeToEuclidean k) with hBtdef
  set Bτ := mixedBracket k (τ • latticeToEuclidean k) with hBτdef
  set Br := velocityBracket ((t - τ) • latticeToEuclidean k) with hBrdef
  have hr : (0 : ℝ) ≤ t - τ := sub_nonneg.mpr hτt
  have hBτpos : (0 : ℝ) < Bτ := lt_of_lt_of_le zero_lt_one hBτ1
  have hBr0 : (0 : ℝ) ≤ Br := (velocityBracket_pos _).le
  -- (A) the ratio is at most `1 + L·(t - τ)`
  have hstepA : Bt / Bτ ≤ 1 + L * (t - τ) := by
    rw [div_le_iff₀ hBτpos]
    nlinarith [hinc, mul_nonneg (mul_nonneg hL0 hr) (by linarith : (0 : ℝ) ≤ Bτ - 1)]
  -- (B) the scalar Peetre step, by squaring
  have hpeetre : 1 + L * (t - τ) ≤ Real.sqrt 2 * Br := by
    have hlhs0 : (0 : ℝ) ≤ 1 + L * (t - τ) := by linarith [mul_nonneg hL0 hr]
    have hrhs0 : (0 : ℝ) ≤ Real.sqrt 2 * Br := mul_nonneg (Real.sqrt_nonneg 2) hBr0
    have hRHS2 : (Real.sqrt 2 * Br) ^ 2 = 2 * (1 + (t - τ) ^ 2 * L ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hbrk2]
    have hsq : (1 + L * (t - τ)) ^ 2 ≤ (Real.sqrt 2 * Br) ^ 2 := by
      rw [hRHS2]
      nlinarith [sq_nonneg (1 - L * (t - τ))]
    calc 1 + L * (t - τ) = Real.sqrt ((1 + L * (t - τ)) ^ 2) := (Real.sqrt_sq hlhs0).symm
      _ ≤ Real.sqrt ((Real.sqrt 2 * Br) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Br := Real.sqrt_sq hrhs0
  -- (C) raise to the `σ`-power
  calc (Bt / Bτ) ^ σ
      ≤ (Real.sqrt 2 * Br) ^ σ :=
        Real.rpow_le_rpow (div_nonneg hBt0 hBτpos.le) (hstepA.trans hpeetre) hσ
    _ = Real.sqrt 2 ^ σ * Br ^ σ := Real.mul_rpow (Real.sqrt_nonneg 2) hBr0
    _ = (2 : ℝ) ^ (σ / 2) * Br ^ σ := by
        rw [GevreyScalarInequalities.sqrt_rpow (by norm_num : (0 : ℝ) ≤ 2) σ]

/-! ## Items 4b.9–4b.11 — the weight bounds M008 (R5(b)) and M009 (R4) -/

/-- **Phase-3 slice 4, item 4b.9** (source `velocityBracket_onLine_time_weight_le`, milestone
**M008 / R5(b)**, `lemma_008` — the `C_β = 2^{β/2}` export).  The on-line velocity weight splits
multiplicatively across the time interval: for `0 ≤ β`,

`⟨k t⟩^β ≤ 2^{β/2}·⟨k(t-τ)⟩^β·⟨k τ⟩^β`.

⚠️ **There is no hypothesis on `τ` or `t`**, and that is faithful: the source's *statement* carries
none either (only `0 ≤ β`), even though its docstring advertises `0 ≤ τ ≤ t`.  The statement is what
is re-homed, and it is true as stated, because the split `(t-τ)·k + τ·k = t·k` is an identity
(`add_smul`) rather than an ordering fact.

Route: item 4a.11 (`velocityBracket_add_le`, the source's M007/R5(a) Peetre submultiplicativity)
at the two time-split vectors, then `Real.rpow_le_rpow`, two `Real.mul_rpow` steps, and item 4a.2
for `(√2)^β = 2^{β/2}`. -/
theorem velocityBracket_onLine_time_weight_le {β τ t : ℝ} (hβ : 0 ≤ β) (k : Fin d → ℤ) :
    velocityBracket (t • latticeToEuclidean k) ^ β
      ≤ (2 : ℝ) ^ (β / 2) * velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
          * velocityBracket (τ • latticeToEuclidean k) ^ β := by
  have hadd : (t - τ) • latticeToEuclidean k + τ • latticeToEuclidean k
      = t • latticeToEuclidean k := by
    rw [← add_smul]
    ring_nf
  have hsub := velocityBracket_add_le ((t - τ) • latticeToEuclidean k)
    (τ • latticeToEuclidean k)
  rw [hadd] at hsub
  have hx0 : 0 ≤ velocityBracket ((t - τ) • latticeToEuclidean k) := (velocityBracket_pos _).le
  have hy0 : 0 ≤ velocityBracket (τ • latticeToEuclidean k) := (velocityBracket_pos _).le
  calc velocityBracket (t • latticeToEuclidean k) ^ β
      ≤ (Real.sqrt 2 * velocityBracket ((t - τ) • latticeToEuclidean k)
          * velocityBracket (τ • latticeToEuclidean k)) ^ β :=
        Real.rpow_le_rpow (velocityBracket_pos _).le hsub hβ
    _ = Real.sqrt 2 ^ β * velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
          * velocityBracket (τ • latticeToEuclidean k) ^ β := by
        rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg 2) hx0) hy0,
          Real.mul_rpow (Real.sqrt_nonneg 2) hx0]
    _ = (2 : ℝ) ^ (β / 2) * velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
          * velocityBracket (τ • latticeToEuclidean k) ^ β := by
        rw [GevreyScalarInequalities.sqrt_rpow (by norm_num : (0 : ℝ) ≤ 2) β]

/-- **Phase-3 slice 4, item 4b.10** (source `sgWeight_onLine_ratio_le`, milestone **M009 / R4**,
`lemma_006` — the `sgWeight` export).  ⭐ **The Sobolev–Gevrey weight-ratio bound**, uniform in `τ`:
for `0 ≤ σ`, `0 ≤ λ`, `0 ≤ s ≤ 1`, `0 ≤ τ`, `0 ≤ r`, and `t := τ + r`,

`W_{σ,λ,s}(k, k t) ≤ 2^{σ/2}·⟨k r⟩^σ·exp(λ·(|k| r)^s)·W_{σ,λ,s}(k, k τ)`.

Stated multiplicatively (the source's W4 form) rather than as a quotient, so no division side
condition is needed.  The proof bounds the weight's two factors separately and multiplies:

* **polynomial factor** `B(t,k)^σ ≤ 2^{σ/2}·⟨k r⟩^σ·B(τ,k)^σ` — item 4b.8 at `t = τ + r`, split by
  `Real.div_rpow` and cleared by `div_le_iff₀` against `mixedBracket_rpow_pos` (18.18);
* **Gevrey factor** `exp(λ·B(t,k)^s) ≤ exp(λ·(|k| r)^s)·exp(λ·B(τ,k)^s)` — item 4b.7 at
  `t = τ + r`, scaled by `0 ≤ λ`, then `Real.exp_le_exp` and `Real.exp_add`.

All six hypotheses are load-bearing: `hτ` because item 4b.7 needs it, and `hlam`, `hs0`, `hs1`,
`hr` for the two factors.  Faithful modulo the repo's spellings (`latticeNorm k` for
`√(latticeFreqSq k)`, `sobolevGevreyWeight` for `sgWeight` — the identical function with the
identical argument order). -/
theorem sobolevGevreyWeight_onLine_ratio_le {σ lam s τ r : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (hr : 0 ≤ r) (k : Fin d → ℤ) :
    sobolevGevreyWeight σ lam s k ((τ + r) • latticeToEuclidean k)
      ≤ (2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ σ
          * Real.exp (lam * (latticeNorm k * r) ^ s)
          * sobolevGevreyWeight σ lam s k (τ • latticeToEuclidean k) := by
  have hτt : τ ≤ τ + r := by linarith
  -- M006 (item 4b.8) and M005 (item 4b.7), both specialized to `t = τ + r`
  have hM006 := mixedBracket_onLine_ratio_rpow_le hσ hτt k
  rw [show τ + r - τ = r from by ring] at hM006
  have hM005 := mixedBracket_onLine_rpow_increment_le hs0 hs1 hτ hτt k
  rw [show τ + r - τ = r from by ring] at hM005
  rw [sobolevGevreyWeight_apply, sobolevGevreyWeight_apply]
  set Bt := mixedBracket k ((τ + r) • latticeToEuclidean k) with hBtdef
  set Bτ := mixedBracket k (τ • latticeToEuclidean k) with hBτdef
  set Br := velocityBracket (r • latticeToEuclidean k) with hBrdef
  set N := latticeNorm k * r with hNdef
  have hBt0 : 0 ≤ Bt := mixedBracket_nonneg _ _
  have hBr0 : 0 ≤ Br := (velocityBracket_pos _).le
  have hBτpos : 0 < Bτ := lt_of_lt_of_le zero_lt_one (one_le_mixedBracket_onLine τ k)
  have hBτσpos : 0 < Bτ ^ σ := mixedBracket_rpow_pos σ k _
  have hb0 : 0 ≤ (2 : ℝ) ^ (σ / 2) * Br ^ σ * Bτ ^ σ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hBr0 σ))
      hBτσpos.le
  -- polynomial factor
  rw [Real.div_rpow hBt0 hBτpos.le] at hM006
  have hpoly : Bt ^ σ ≤ (2 : ℝ) ^ (σ / 2) * Br ^ σ * Bτ ^ σ := (div_le_iff₀ hBτσpos).mp hM006
  -- Gevrey factor
  have hexp : Real.exp (lam * Bt ^ s) ≤ Real.exp (lam * N ^ s) * Real.exp (lam * Bτ ^ s) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hM005, hlam])
  calc Bt ^ σ * Real.exp (lam * Bt ^ s)
      ≤ ((2 : ℝ) ^ (σ / 2) * Br ^ σ * Bτ ^ σ)
          * (Real.exp (lam * N ^ s) * Real.exp (lam * Bτ ^ s)) :=
        mul_le_mul hpoly hexp (Real.exp_pos _).le hb0
    _ = (2 : ℝ) ^ (σ / 2) * Br ^ σ * Real.exp (lam * N ^ s)
          * (Bτ ^ σ * Real.exp (lam * Bτ ^ s)) := by ring

/-- **Phase-3 slice 4, item 4b.11** (source `sgWeight_onLine_self_bound`, the `r = 0` corollary of
`lemma_006`).  The degenerate self-bound:

`W_{σ,λ,s}(k, k τ) ≤ 2^{σ/2}·W_{σ,λ,s}(k, k τ)`  for  `0 ≤ σ`.

**Stronger than the source** (fork **P3-20-A**, the minimal honest form): five of the source's six
hypotheses are dropped (`0 ≤ λ`, `0 ≤ s`, `s ≤ 1`, `s ≠ 0`, `0 ≤ τ`).  The entire content of the
statement is `1 ≤ 2^{σ/2}` together with `0 ≤ W` (`sobolevGevreyWeight_nonneg`, 19.3); the source
reaches it as an R4 specialization at `r = 0`, which is why it inherits R4's hypothesis list and
additionally needs `s ≠ 0` for `0^s = 0`.  None of that is needed for the statement itself. -/
theorem sobolevGevreyWeight_onLine_self_bound {σ : ℝ} (hσ : 0 ≤ σ) (lam s τ : ℝ)
    (k : Fin d → ℤ) :
    sobolevGevreyWeight σ lam s k (τ • latticeToEuclidean k)
      ≤ (2 : ℝ) ^ (σ / 2) * sobolevGevreyWeight σ lam s k (τ • latticeToEuclidean k) := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (σ / 2) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ (σ / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact le_mul_of_one_le_left (sobolevGevreyWeight_nonneg σ lam s k _) h2

/-! ## Item T3 — the on-line bracket split (Phase-3 slice 6, source milestone M005 step 2)

The companion of item 4b.1 above: where `mixedBracket_onLine_sq` computes `B(t,k)²` exactly, this
splits it into the product of the *lattice* bracket `⟨k⟩ = latticeBracket k` and the *scalar time*
bracket `⟨t⟩ = √(1+t²)`.  It is the last piece of the on-line vocabulary the P05b field bound
needs, and its only inputs are 4b.1 and the display certificate `latticeBracket_eq_sqrt` (item E4)
— no new import. -/

/-- **Phase-3 slice 6, item T3** (source `mixedBracket_onLine_le_latticeBracket_mul`, **M005
step 2**).  The on-line bracket split:

`B(t,k) ≤ ⟨k⟩ · ⟨t⟩`,  where  `B(t,k) = mixedBracket k (t • latticeToEuclidean k)`,
`⟨k⟩ = latticeBracket k` and `⟨t⟩ = √(1 + t²)`.

Squaring both sides is exact on the left (`mixedBracket_onLine_sq`, item 4b.1, giving
`1 + (1+t²)|k|²`) and on the right (`latticeBracket_eq_sqrt`, item E4, plus two `Real.sq_sqrt`,
giving `(1 + |k|²)(1+t²)`), and the difference of the two is `t² ≥ 0` — sympy-verified, residual
`0`.  Both sides are nonnegative, so `Real.sqrt` monotonicity closes it.

Holds for **every** `k`; `k ≠ 0` is not needed, exactly as in the source. -/
theorem mixedBracket_onLine_le_latticeBracket_mul (t : ℝ) (k : Fin d → ℤ) :
    mixedBracket k (t • latticeToEuclidean k) ≤ latticeBracket k * Real.sqrt (1 + t ^ 2) := by
  have hB0 : 0 ≤ mixedBracket k (t • latticeToEuclidean k) := mixedBracket_nonneg _ _
  have hlb0 : 0 ≤ latticeBracket k := mixedBracket_nonneg k (0 : EuclideanSpace ℝ (Fin 0))
  have hR0 : 0 ≤ latticeBracket k * Real.sqrt (1 + t ^ 2) :=
    mul_nonneg hlb0 (Real.sqrt_nonneg _)
  have hRsq : (latticeBracket k * Real.sqrt (1 + t ^ 2)) ^ 2
      = (1 + latticeNorm k ^ 2) * (1 + t ^ 2) := by
    rw [mul_pow, latticeBracket_eq_sqrt,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + latticeNorm k ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)]
  have hsq : mixedBracket k (t • latticeToEuclidean k) ^ 2
      ≤ (latticeBracket k * Real.sqrt (1 + t ^ 2)) ^ 2 := by
    rw [mixedBracket_onLine_sq, hRsq]
    nlinarith [sq_nonneg t, sq_nonneg (latticeNorm k)]
  have hmono := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hB0, Real.sqrt_sq hR0] at hmono

end CylinderFourier
