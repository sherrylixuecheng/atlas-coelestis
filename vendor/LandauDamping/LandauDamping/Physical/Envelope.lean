import LandauDamping.Physical.CoeffMultiplier

/-!
# The weighted pointwise envelope on the mixed analysis map

This module lands the single estimate from which every *size* field of `Limit.UnregClassOn`
(`hL2`, `hfin`, `hbound`) and the polynomial envelope `Limit.HasPolynomialEnvelopeOn` follow by
Cauchy–Schwarz: a bound on

    ⟨k, ξ⟩ ^ (2N) * ‖physCoeff u k ξ‖

by a *fixed* constant times three `L¹` norms of `u` and of its pure one-directional derivatives of
order `2N`.

## The three steps

1. `mixedBracket_pow_le_sum_coord_pow` — pure real arithmetic, no analysis at all:
   `⟨k,ξ⟩^{2N} = (1 + |k|² + |ξ|²)^N ≤ (1+2d)^N · (1 + ∑ᵢ kᵢ^{2N} + ∑ᵢ ξᵢ^{2N})`.
   Only the `2d + 1` summands `1`, `kᵢ^{2N}`, `ξᵢ^{2N}` appear — **no mixed multi-index and no
   multinomial expansion.**  The general shape is `one_add_two_sums_pow_le`, the two-family
   analogue of `Limit.one_add_sum_pow_le_one_add_sum_pow`
   (`Physical/MomentIntegrability.lean`).
2. `physCoeff_iteratedPositionDeriv` / `physCoeff_iteratedVelocityDeriv` — the two single-step
   multipliers of `Physical/CoeffMultiplier.lean`, iterated `n` times:
   `physCoeff (∂_{xⱼ}^n u) k ξ = (i kⱼ)^n · physCoeff u k ξ` and its velocity twin with
   `(i ξⱼ)^n`.  At the even order `2N` the phase `(±i)^{2N} = (-1)^N` does not survive `‖·‖`.
3. `mixedBracket_pow_mul_norm_physCoeff_le` — the deliverable: (1) distributed across the three
   groups, each rewritten by (2) and closed by `Limit.norm_physCoeff_le`.

## Why *this* route and not `L²`/Plancherel

The obvious alternative bounds the weighted coefficient field in `L²` by Plancherel against the
physical `H^{2N}` norm.  It was considered and rejected on two counts.

* **Order floor.**  The Plancherel route needs the weight `⟨k,ξ⟩^{2N}` to be dominated by a
  *full* multi-index family `∂^α` with `|α| ≤ 2N`, hence by the whole `H^{2N}_{x,v}` norm — a
  strictly worse order floor than the `2d + 1` pure derivatives `∂_{xᵢ}^{2N}`, `∂_{vᵢ}^{2N}`
  used here, and a `card (multiIndexLeDeg d (2N))`-term constant rather than a `2d + 1`-term
  one.  The same trade-off is recorded, one layer down, in the docstring of
  `Limit.one_add_sum_pow_le_one_add_sum_pow`.
* **Missing bridge.**  Plancherel in the *mixed* (lattice × Euclidean) variable is not available
  in this repository: the position direction is a box Fourier series and the velocity direction a
  Euclidean transform, and nothing pairs the two isometries.  The `L¹` sup bound
  `Limit.norm_physCoeff_le` needs no such bridge — both characters are unimodular, so the only
  surviving constant is `Limit.boxCoeffConst d = (2π)^{-d/2}`.

**What the route costs.**  It is an `L¹`-in, sup-out estimate, so the right-hand side is a sum of
`L¹` norms rather than `L²` norms; a consumer that holds an `H^K` bound pays one Cauchy–Schwarz
(against a negative power of the velocity bracket) to enter, which is the `d < 2(L - |β|)` slack
already priced in `Physical/MomentIntegrability.lean`.  The order floor this fixes is
`2N` **pure** derivatives in each of the `2d` coordinate directions — i.e. a consumer asking for
the weight `⟨k,ξ⟩^{σ}` must take `2N ≥ σ`, and pays nothing for mixed derivatives.

## The hypothesis packages

The two iterated multipliers are proved by induction on the order, and each step re-applies the
corresponding single-step lemma of `Physical/CoeffMultiplier.lean` to the *previous* iterate.  So
the hypotheses are quantified over the iterates below the order, packaged as
`Limit.VelocityMultiplierHyp` (three clauses, no data) and `Limit.PositionMultiplierHyp` (nine
clauses, two dominating functions `G`, `G₀`).  The dominating functions genuinely change with the
order — a derivative of order `m` is dominated by a different `L¹` function than one of order
`m + 1` — so the position package is consumed through the existential wrapper
`Limit.HasPositionMultiplierHyp`.  That is a *hypothesis*, not a constant: the constant of the
conclusion, `(1 + 2d)^N · boxCoeffConst d`, depends on `d` and `N` only and is bound outside every
quantifier.

**What the hypotheses actually cost — read this before computing an order floor.**  "Only pure
one-directional derivatives appear" is a statement about the *conclusion* and about the arithmetic
step, and it is exactly true there.  It is **not** true of the hypothesis packages.  Both
single-step lemmas control a *full* Fréchet derivative, not a one-dimensional one — on the
sup-normed carrier `Geometry.X d` the vehicle is
`MeasureTheory.hasFDerivAt_integral_of_dominated_of_fderiv_le`, whose dominating hypothesis must
cover every coordinate (module docstring of `Physical/CoeffMultiplier.lean`).  So
`PositionMultiplierHyp j G G₀ (∂_{xⱼ}^m u)` asks for `∂_{xᵢ} ∂_{xⱼ}^m u` for **every** `i`, and
`VelocityMultiplierHyp (∂_{vⱼ}^m u)` for the full `fderiv` of `∂_{vⱼ}^m u`.  Running `m` from `0`
to `2N - 1`, the derivatives the hypotheses touch are exactly those of multi-index shape
`eᵢ + m·eⱼ` with `m + 1 ≤ 2N`, separately in position and in velocity.

That is still strictly cheaper than the `L²`/Plancherel route's *full* multi-index family
`{∂^α : |α| ≤ 2N}` — there is no mixed `x`–`v` derivative anywhere, and no multi-index with three
or more distinct active directions — but a consumer's order floor must be computed against
`{eᵢ + m·eⱼ : m < 2N}`, **not** against `{2N·eⱼ}`.  A jointly `C^{2N}` competitor with all such
derivatives `L¹`-dominated meets every clause.

## Regime

Every `d` (including `d = 0`, where both coordinate sums are empty and the arithmetic inequality
reads `1 ≤ 1`), every `N`, every `k`, every `ξ`.

## Fidelity

Helpers throughout; no source label, hence no `alignment:` row.  The deliverable feeds blueprint
items 19.21–19.23 of `_formalization/r10_physical_uniqueness.blueprint.md` (Layer C).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The arithmetic inequality -/

/-- **The two-family power inequality.**  For nonnegative families `a, b : Fin d → ℝ`,

    (1 + ∑ⱼ aⱼ + ∑ⱼ bⱼ)^N ≤ (1 + 2d)^N · (1 + ∑ⱼ aⱼ^N + ∑ⱼ bⱼ^N) .

Exactly `Limit.one_add_sum_pow_le_one_add_sum_pow` with two families instead of one; the constant
`1 + 2d` is the cardinality of `{1} ∪ {aⱼ} ∪ {bⱼ}` and is crude on purpose.  Proved by bounding
every summand by `r := max 1 (maxⱼ max (aⱼ) (bⱼ))` and recognising `r^N` as one of the `2d + 1`
summands on the right.

Regime: every `d` (at `d = 0` both sums are empty and the statement is `1 ≤ 1`), every `N`. -/
theorem one_add_two_sums_pow_le (N : ℕ) (a b : Fin d → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    (1 + (∑ j, a j) + ∑ j, b j) ^ N
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * (1 + (∑ j, a j ^ N) + ∑ j, b j ^ N) := by
  classical
  have hsa : (0 : ℝ) ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hsb : (0 : ℝ) ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb j
  have hsaN : (0 : ℝ) ≤ ∑ j, a j ^ N := Finset.sum_nonneg fun j _ => pow_nonneg (ha j) N
  have hsbN : (0 : ℝ) ≤ ∑ j, b j ^ N := Finset.sum_nonneg fun j _ => pow_nonneg (hb j) N
  have hcast : ((1 + 2 * d : ℕ) : ℝ) = 1 + 2 * (d : ℝ) := by push_cast; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
  · haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
    set f : Fin d → ℝ := fun j => max (a j) (b j) with hf
    set M : ℝ := Finset.univ.sup' hne f with hM
    set r : ℝ := max 1 M with hr
    have hr1 : (1 : ℝ) ≤ r := le_max_left _ _
    have hfr : ∀ j, f j ≤ r := fun j =>
      (Finset.le_sup' f (Finset.mem_univ j)).trans (le_max_right _ _)
    have har : ∀ j, a j ≤ r := fun j => (le_max_left (a j) (b j)).trans (hfr j)
    have hbr : ∀ j, b j ≤ r := fun j => (le_max_right (a j) (b j)).trans (hfr j)
    have hlea : ∑ j, a j ≤ (d : ℝ) * r := by
      calc ∑ j, a j ≤ ∑ _j : Fin d, r := Finset.sum_le_sum fun j _ => har j
        _ = (d : ℝ) * r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hleb : ∑ j, b j ≤ (d : ℝ) * r := by
      calc ∑ j, b j ≤ ∑ _j : Fin d, r := Finset.sum_le_sum fun j _ => hbr j
        _ = (d : ℝ) * r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum : 1 + (∑ j, a j) + ∑ j, b j ≤ ((1 + 2 * d : ℕ) : ℝ) * r := by
      rw [hcast]
      nlinarith [hr1, hlea, hleb]
    have hrN : r ^ N ≤ 1 + (∑ j, a j ^ N) + ∑ j, b j ^ N := by
      rcases le_or_gt M 1 with hM1 | hM1
      · rw [show r = 1 from max_eq_left hM1, one_pow]
        linarith
      · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne f
        have hre : r = f j₀ := by
          rw [hr, ← hj₀]
          exact max_eq_right hM1.le
        rcases max_choice (a j₀) (b j₀) with hc | hc
        · have hra : r = a j₀ := by
            rw [hre]
            simpa only [hf] using hc
          have hsingle : a j₀ ^ N ≤ ∑ j, a j ^ N :=
            Finset.single_le_sum (f := fun j : Fin d => a j ^ N)
              (fun j _ => pow_nonneg (ha j) N) (Finset.mem_univ j₀)
          rw [hra]
          linarith
        · have hrb : r = b j₀ := by
            rw [hre]
            simpa only [hf] using hc
          have hsingle : b j₀ ^ N ≤ ∑ j, b j ^ N :=
            Finset.single_le_sum (f := fun j : Fin d => b j ^ N)
              (fun j _ => pow_nonneg (hb j) N) (Finset.mem_univ j₀)
          rw [hrb]
          linarith
    calc (1 + (∑ j, a j) + ∑ j, b j) ^ N ≤ (((1 + 2 * d : ℕ) : ℝ) * r) ^ N :=
          pow_le_pow_left₀ (by linarith) hsum N
      _ = ((1 + 2 * d : ℕ) : ℝ) ^ N * r ^ N := by rw [mul_pow]
      _ ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * (1 + (∑ j, a j ^ N) + ∑ j, b j ^ N) :=
          mul_le_mul_of_nonneg_left hrN (by positivity)

/-- **The mixed bracket, bounded by pure coordinate powers.**

    ⟨k, ξ⟩^{2N} ≤ (1 + 2d)^N · (1 + ∑ᵢ kᵢ^{2N} + ∑ᵢ ξᵢ^{2N}) .

This is what makes the whole envelope affordable: **only pure one-directional powers of order
`2N` appear on the right**, so only the `2d` pure derivatives `∂_{xᵢ}^{2N}`, `∂_{vᵢ}^{2N}` (plus
`u` itself) are ever needed — no mixed multi-index, no multinomial expansion.

The exponent is a natural number and the bracket is nonnegative, so this is `Monoid.npow`
throughout, never `Real.rpow`.

Regime: every `d`, `N`, `k`, `ξ`.  Unconditional. -/
theorem mixedBracket_pow_le_sum_coord_pow (N : ℕ) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k xi ^ (2 * N : ℕ)
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N *
        (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) + ∑ i : Fin d, (xi i) ^ (2 * N)) := by
  have hxi : ‖xi‖ ^ 2 = ∑ i, (xi i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsq : mixedBracket k xi ^ 2 = 1 + (∑ i, ((k i : ℝ)) ^ 2) + ∑ i, (xi i) ^ 2 := by
    rw [mixedBracket_sq, latticeNorm_sq, hxi]
  have hpow : mixedBracket k xi ^ (2 * N)
      = (1 + (∑ i, ((k i : ℝ)) ^ 2) + ∑ i, (xi i) ^ 2) ^ N := by
    rw [pow_mul, hsq]
  rw [hpow]
  refine (one_add_two_sums_pow_le N (fun i => ((k i : ℝ)) ^ 2) (fun i => (xi i) ^ 2)
    (fun i => sq_nonneg _) (fun i => sq_nonneg _)).trans_eq ?_
  simp only [← pow_mul]

/-! ## The two one-directional iterates -/

/-- One velocity derivative in the direction `eⱼ`, as an operator on functions of `v` alone. -/
def velocityStepDeriv (j : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  fun v => fderiv ℝ g v (EuclideanSpace.single j (1 : ℝ))

/-- **The `n`-fold pure velocity derivative `∂_{vⱼ}^n`**, applied fibrewise in the position
variable.  The position integral of `Limit.physCoeff` never sees it, which is why the velocity
multiplier is the cheap one. -/
def iteratedVelocityDeriv (j : Fin d) (n : ℕ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    X d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x => (velocityStepDeriv j)^[n] (u x)

/-- **The `n`-fold pure position derivative `∂_{xⱼ}^n`**, applied fibrewise in the velocity
variable.  `CoordSobolev.coordDerivX j` is `fderiv` read at `Geometry.coordinateDirection j`,
hence carries the junk value `0` where the fibre is not differentiable. -/
def iteratedPositionDeriv (j : Fin d) (n : ℕ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    X d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun x v => (CoordSobolev.coordDerivX j)^[n] (fun y : X d => u y v) x

theorem iteratedVelocityDeriv_zero (j : Fin d) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedVelocityDeriv j 0 u = u := rfl

theorem iteratedPositionDeriv_zero (j : Fin d) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedPositionDeriv j 0 u = u := rfl

/-- The recursion the induction of `physCoeff_iteratedVelocityDeriv` runs on: the *outermost*
derivative is the new one, so the step lemma is applied to the previous iterate. -/
theorem iteratedVelocityDeriv_succ (j : Fin d) (n : ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedVelocityDeriv j (n + 1) u
      = fun x v =>
          fderiv ℝ (iteratedVelocityDeriv j n u x) v (EuclideanSpace.single j (1 : ℝ)) := by
  funext x v
  simp only [iteratedVelocityDeriv, Function.iterate_succ_apply', velocityStepDeriv]

/-- The position twin of `iteratedVelocityDeriv_succ`. -/
theorem iteratedPositionDeriv_succ (j : Fin d) (n : ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    iteratedPositionDeriv j (n + 1) u
      = fun x v => CoordSobolev.coordDerivX j
          (fun y : X d => iteratedPositionDeriv j n u y v) x := by
  funext x v
  simp only [iteratedPositionDeriv, Function.iterate_succ_apply']

/-! ## The hypothesis packages of the two single-step multipliers -/

/-- **What `Limit.physCoeff_fderiv_velocity` asks of its input**, verbatim and in one object.  No
direction and no dominating function occur: the velocity multiplier is proved fibrewise in `x` by
Mathlib's `Real.fourier_fderiv` package. -/
structure VelocityMultiplierHyp (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop where
  /-- Every velocity fibre is integrable. -/
  integrable : ∀ x : X d, Integrable (u x) volume
  /-- Every velocity fibre is differentiable. -/
  differentiable : ∀ x : X d, Differentiable ℝ (u x)
  /-- Every fibre's derivative is integrable. -/
  integrable_fderiv : ∀ x : X d, Integrable (fderiv ℝ (u x)) volume

/-- **What `Limit.physCoeff_coordDerivX` asks of its input**, verbatim and in one object, at a
fixed pair of dominating functions `G` (for the coordinate derivatives) and `G₀` (for the
function).  The direction `j` enters only through `continuous_coordDerivX`. -/
structure PositionMultiplierHyp (j : Fin d) (G G₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop where
  /-- The derivative dominating function is integrable. -/
  integrable_dom : Integrable G volume
  /-- The function's dominating function is integrable. -/
  integrable_dom₀ : Integrable G₀ volume
  /-- Every velocity fibre is measurable. -/
  measurable_fibre : ∀ x : X d, AEStronglyMeasurable (u x) volume
  /-- `G₀` dominates the function. -/
  norm_le : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), ‖u x v‖ ≤ G₀ v
  /-- Every position fibre is differentiable. -/
  differentiableAt : ∀ (v : EuclideanSpace ℝ (Fin d)) (x : X d),
    DifferentiableAt ℝ (fun y : X d => u y v) x
  /-- Every coordinate derivative is measurable in the velocity. -/
  measurable_coordDerivX : ∀ (i : Fin d) (x : X d), AEStronglyMeasurable
    (fun v => CoordSobolev.coordDerivX i (fun y : X d => u y v) x) volume
  /-- `G` dominates **every** coordinate derivative, not only the `j`-th — see the module
  docstring of `Physical/CoeffMultiplier.lean` for why. -/
  norm_coordDerivX_le : ∀ (i : Fin d) (x : X d) (v : EuclideanSpace ℝ (Fin d)),
    ‖CoordSobolev.coordDerivX i (fun y : X d => u y v) x‖ ≤ G v
  /-- The `j`-th coordinate derivative is continuous in the position. -/
  continuous_coordDerivX : ∀ v : EuclideanSpace ℝ (Fin d),
    Continuous fun y : X d => CoordSobolev.coordDerivX j (fun z : X d => u z v) y
  /-- Every velocity fibre is `2π`-periodic in the position. -/
  periodic : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v

/-- `PositionMultiplierHyp` with its two dominating functions existentially bound.  They change
with the differentiation order, so the iterated multiplier quantifies over this predicate rather
than over a single pair `(G, G₀)`. -/
def HasPositionMultiplierHyp (j : Fin d) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ G G₀ : EuclideanSpace ℝ (Fin d) → ℝ, PositionMultiplierHyp j G G₀ u

/-! ## The iterated multipliers -/

/-- **The iterated velocity multiplier.**

    physCoeff (∂_{vⱼ}^n u) k ξ = (i ξⱼ)^n · physCoeff u k ξ .

`Limit.physCoeff_fderiv_velocity`, applied `n` times; the hypothesis is that package, asked of
every iterate *strictly below* the order `n` — which is exactly the set of functions the induction
differentiates.

Regime: every `d`, `j`, `n`, `k`, `ξ`. -/
theorem physCoeff_iteratedVelocityDeriv {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (j : Fin d)
    (n : ℕ) (hstep : ∀ m, m < n → VelocityMultiplierHyp (iteratedVelocityDeriv j m u))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (iteratedVelocityDeriv j n u) k xi
      = (Complex.I * ((xi j : ℝ) : ℂ)) ^ n * physCoeff u k xi := by
  revert hstep
  induction n with
  | zero =>
    intro _
    rw [iteratedVelocityDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    intro hstep
    have hn : VelocityMultiplierHyp (iteratedVelocityDeriv j n u) := hstep n (Nat.lt_succ_self n)
    have hIH := ih fun m hm => hstep m (Nat.lt_succ_of_lt hm)
    rw [iteratedVelocityDeriv_succ, physCoeff_fderiv_velocity hn.integrable hn.differentiable
      hn.integrable_fderiv j k xi, hIH, pow_succ]
    ring

/-- **The iterated position multiplier.**

    physCoeff (∂_{xⱼ}^n u) k ξ = (i kⱼ)^n · physCoeff u k ξ .

`Limit.physCoeff_coordDerivX`, applied `n` times, with its dominating functions re-chosen at each
order through `Limit.HasPositionMultiplierHyp`.

Regime: every `d`, `j`, `n`, `k`, `ξ`. -/
theorem physCoeff_iteratedPositionDeriv {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (j : Fin d)
    (n : ℕ) (hstep : ∀ m, m < n → HasPositionMultiplierHyp j (iteratedPositionDeriv j m u))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (iteratedPositionDeriv j n u) k xi
      = (Complex.I * ((k j : ℝ) : ℂ)) ^ n * physCoeff u k xi := by
  revert hstep
  induction n with
  | zero =>
    intro _
    rw [iteratedPositionDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    intro hstep
    obtain ⟨G, G₀, hG⟩ := hstep n (Nat.lt_succ_self n)
    have hIH := ih fun m hm => hstep m (Nat.lt_succ_of_lt hm)
    rw [iteratedPositionDeriv_succ, physCoeff_coordDerivX j hG.integrable_dom hG.integrable_dom₀
      hG.measurable_fibre hG.norm_le hG.differentiableAt hG.measurable_coordDerivX
      hG.norm_coordDerivX_le hG.continuous_coordDerivX hG.periodic k xi, hIH, pow_succ]
    ring

/-! ## The two one-directional pieces of the envelope -/

/-- **One position direction of the envelope.**  At the *even* order `2N` the phase
`(i kⱼ)^{2N}` has modulus `kⱼ^{2N}`, so no sign survives `‖·‖`:

    kⱼ^{2N} · ‖physCoeff u k ξ‖ ≤ boxCoeffConst d · ∫ ‖∂_{xⱼ}^{2N} u‖ .

Regime: every `d`, `j`, `N`, `k`, `ξ`; `∂_{xⱼ}^{2N} u` jointly integrable on `Q_d × ℝ^d`. -/
theorem pow_mul_norm_physCoeff_le_position {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (j : Fin d)
    (N : ℕ) (hstep : ∀ m, m < 2 * N → HasPositionMultiplierHyp j (iteratedPositionDeriv j m u))
    (hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j (2 * N) u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    ((k j : ℝ)) ^ (2 * N) * ‖physCoeff u k xi‖
      ≤ boxCoeffConst d *
        ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d) := by
  have hmul : ‖physCoeff (iteratedPositionDeriv j (2 * N) u) k xi‖
      = ((k j : ℝ)) ^ (2 * N) * ‖physCoeff u k xi‖ := by
    rw [physCoeff_iteratedPositionDeriv j (2 * N) hstep k xi, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    rw [pow_mul, sq_abs, ← pow_mul]
  rw [← hmul]
  exact norm_physCoeff_le hint k xi

/-- **One velocity direction of the envelope**, the twin of
`pow_mul_norm_physCoeff_le_position`:

    ξⱼ^{2N} · ‖physCoeff u k ξ‖ ≤ boxCoeffConst d · ∫ ‖∂_{vⱼ}^{2N} u‖ .

Regime: every `d`, `j`, `N`, `k`, `ξ`; `∂_{vⱼ}^{2N} u` jointly integrable on `Q_d × ℝ^d`. -/
theorem pow_mul_norm_physCoeff_le_velocity {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (j : Fin d)
    (N : ℕ) (hstep : ∀ m, m < 2 * N → VelocityMultiplierHyp (iteratedVelocityDeriv j m u))
    (hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedVelocityDeriv j (2 * N) u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    (xi j) ^ (2 * N) * ‖physCoeff u k xi‖
      ≤ boxCoeffConst d *
        ∫ p, ‖iteratedVelocityDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d) := by
  have hmul : ‖physCoeff (iteratedVelocityDeriv j (2 * N) u) k xi‖
      = (xi j) ^ (2 * N) * ‖physCoeff u k xi‖ := by
    rw [physCoeff_iteratedVelocityDeriv j (2 * N) hstep k xi, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    rw [pow_mul, sq_abs, ← pow_mul]
  rw [← hmul]
  exact norm_physCoeff_le hint k xi

/-! ## The envelope -/

/-- **The weighted pointwise envelope on the mixed analysis map.**

    ⟨k,ξ⟩^{2N} · ‖physCoeff u k ξ‖
      ≤ (1 + 2d)^N · boxCoeffConst d ·
          (∫‖u‖ + ∑ᵢ ∫‖∂_{xᵢ}^{2N} u‖ + ∑ᵢ ∫‖∂_{vᵢ}^{2N} u‖) ,

uniformly in `(k, ξ)`: the constant `(1 + 2d)^N · boxCoeffConst d` depends on `d` and `N` alone
and is bound outside every quantifier.

Only **pure one-directional** derivatives of order `2N` appear — the whole point of this route
over the `L²`/Plancherel one (module docstring).

Regime: every `d`, `N`, `k`, `ξ`; `u` and its `2d` pure derivatives of order `2N` jointly
integrable on `Q_d × ℝ^d`, and the multiplier packages available at every order below `2N`. -/
theorem mixedBracket_pow_mul_norm_physCoeff_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (N : ℕ)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hpos : ∀ i : Fin d, Integrable
      (fun p : X d × EuclideanSpace ℝ (Fin d) => iteratedPositionDeriv i (2 * N) u p.1 p.2)
      (physProdMeasure d))
    (hvel : ∀ i : Fin d, Integrable
      (fun p : X d × EuclideanSpace ℝ (Fin d) => iteratedVelocityDeriv i (2 * N) u p.1 p.2)
      (physProdMeasure d))
    (hposstep : ∀ (i : Fin d), ∀ m, m < 2 * N →
      HasPositionMultiplierHyp i (iteratedPositionDeriv i m u))
    (hvelstep : ∀ (i : Fin d), ∀ m, m < 2 * N →
      VelocityMultiplierHyp (iteratedVelocityDeriv i m u))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k xi ^ (2 * N : ℕ) * ‖physCoeff u k xi‖
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d *
        ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
          + (∑ i : Fin d, ∫ p, ‖iteratedPositionDeriv i (2 * N) u p.1 p.2‖ ∂(physProdMeasure d))
          + ∑ i : Fin d, ∫ p, ‖iteratedVelocityDeriv i (2 * N) u p.1 p.2‖
              ∂(physProdMeasure d)) := by
  classical
  have hA0 : (0 : ℝ) ≤ ‖physCoeff u k xi‖ := norm_nonneg _
  have hC0 : (0 : ℝ) ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N := by positivity
  have h0 : ‖physCoeff u k xi‖
      ≤ boxCoeffConst d * ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) := norm_physCoeff_le hu k xi
  have hsk : (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) * ‖physCoeff u k xi‖
      ≤ boxCoeffConst d *
        ∑ i : Fin d, ∫ p, ‖iteratedPositionDeriv i (2 * N) u p.1 p.2‖ ∂(physProdMeasure d) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      pow_mul_norm_physCoeff_le_position i N (hposstep i) (hpos i) k xi
  have hsx : (∑ i : Fin d, (xi i) ^ (2 * N)) * ‖physCoeff u k xi‖
      ≤ boxCoeffConst d *
        ∑ i : Fin d, ∫ p, ‖iteratedVelocityDeriv i (2 * N) u p.1 p.2‖ ∂(physProdMeasure d) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      pow_mul_norm_physCoeff_le_velocity i N (hvelstep i) (hvel i) k xi
  have hgroup : (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) + ∑ i : Fin d, (xi i) ^ (2 * N))
        * ‖physCoeff u k xi‖
      ≤ boxCoeffConst d *
        ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
          + (∑ i : Fin d, ∫ p, ‖iteratedPositionDeriv i (2 * N) u p.1 p.2‖ ∂(physProdMeasure d))
          + ∑ i : Fin d, ∫ p, ‖iteratedVelocityDeriv i (2 * N) u p.1 p.2‖
              ∂(physProdMeasure d)) := by
    have hring : (1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) + ∑ i : Fin d, (xi i) ^ (2 * N))
          * ‖physCoeff u k xi‖
        = ‖physCoeff u k xi‖
            + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) * ‖physCoeff u k xi‖
            + (∑ i : Fin d, (xi i) ^ (2 * N)) * ‖physCoeff u k xi‖ := by ring
    rw [hring, mul_add, mul_add]
    linarith
  calc mixedBracket k xi ^ (2 * N : ℕ) * ‖physCoeff u k xi‖
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N
          * ((1 + (∑ i : Fin d, ((k i : ℝ)) ^ (2 * N)) + ∑ i : Fin d, (xi i) ^ (2 * N))
              * ‖physCoeff u k xi‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mixedBracket_pow_le_sum_coord_pow N k xi) hA0
    _ ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * (boxCoeffConst d *
          ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
            + (∑ i : Fin d, ∫ p, ‖iteratedPositionDeriv i (2 * N) u p.1 p.2‖
                ∂(physProdMeasure d))
            + ∑ i : Fin d, ∫ p, ‖iteratedVelocityDeriv i (2 * N) u p.1 p.2‖
                ∂(physProdMeasure d))) := mul_le_mul_of_nonneg_left hgroup hC0
    _ = ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d *
          ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
            + (∑ i : Fin d, ∫ p, ‖iteratedPositionDeriv i (2 * N) u p.1 p.2‖
                ∂(physProdMeasure d))
            + ∑ i : Fin d, ∫ p, ‖iteratedVelocityDeriv i (2 * N) u p.1 p.2‖
                ∂(physProdMeasure d)) := by rw [mul_assoc]

/-! ## The degenerate-dimension probe

The two dimensions where a `Finset (Fin d)` argument can silently degenerate.  At `d = 0` both
coordinate sums are empty and `mixedBracket_pow_le_sum_coord_pow` collapses to `⟨k,ξ⟩^{2N} ≤ 1`
— true, and non-vacuous, because `mixedBracket k ξ = 1` there.  At `d = 1` the constant is
`(1 + 2·1)^N = 3^N` and each sum is the single term `i = 0`.  Kept as `example`s so that a later
edit to the constant or to the index set fails here rather than downstream. -/

example (N : ℕ) (k : LatticeVec 0) (xi : EuclideanSpace ℝ (Fin 0)) :
    mixedBracket k xi ^ (2 * N : ℕ) ≤ 1 := by
  simpa using mixedBracket_pow_le_sum_coord_pow (d := 0) N k xi

example (N : ℕ) (k : LatticeVec 1) (xi : EuclideanSpace ℝ (Fin 1)) :
    mixedBracket k xi ^ (2 * N : ℕ)
      ≤ (3 : ℝ) ^ N * (1 + ((k 0 : ℝ)) ^ (2 * N) + (xi 0) ^ (2 * N)) := by
  have h := mixedBracket_pow_le_sum_coord_pow (d := 1) N k xi
  norm_num at h
  exact h

end

end Limit

end LandauDamping
