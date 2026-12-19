import LandauDamping.Gevrey.Radius

/-!
# Gevrey commutator -- the E-symbol and the segment-derivative machinery

The derivative machinery behind the load-bearing commutator estimate (`lem:B-comm`). Everything
here runs on `E = EuclideanSpace ℝ (Fin n)` for a **generic** `n` -- with `n = 2d` at the point of
use -- against the repo's generic Japanese bracket `jbr X = √(1 + ‖X‖²)`, which is stated over any
`SeminormedAddGroup` and specializes to the inner-product structure here.

Four blocks, in dependency order:

* **B1 (`lem:B-path`)** -- the affine segment `θ ↦ Y + θ • Z`: its bracket's chain-rule
  derivative, the derivative-magnitude bound `≤ ‖Z‖`, and the localization window.
* **B2.1** -- the Gevrey E-symbol `B(W) = exp(λ⟨W⟩ˢ)⟨W⟩^{σ+1}` factored through a one-variable
  radial profile, so its segment derivative is a product rule composed with B1.
* **B2.3 (exponential factor)** -- the tangent estimate `rˢ ≤ Pˢ + c₀⟨Z⟩ˢ` with the fixed
  constant `c₀ = s·8^{s-1}`.
* **B2.3/B2.4 (polynomial factor + collect)** -- the θ-uniform pointwise bound on the profile
  derivative, which is what `Core` integrates.

## Why the profile factorization is the right move

Packaging the symbol as `hProfile ∘ jbr` buys a specific thing: the profile is differentiable at
**every** `r > 0`, and `jbr ≥ 1 > 0` always, so `symbolBE_segment_hasDerivAt` needs **no
localization window**. The window enters only later, in the pointwise bound `hProfileDeriv_le`.
Differentiating the symbol directly would have entangled the two.

## Migration notes -- none needed

Unusually for this migration, **nothing is re-typed**. The source already works on
`EuclideanSpace ℝ (Fin n)` with a generic `n` and no lattice or velocity-frequency slot, so there
is no `X n`, no `latticeVecToX`, and no `n = d` welding anywhere in this module. The port is
verbatim; only the imports narrow.

The source imports `MixedBracketGeometry`, which this module does not need: its two used symbols
(`mixedBracket_onLine_sq`, `one_le_latticeFreqSq`) are consumed only in the later B4/M004 blocks
of the source file, which land in this stage's slice 4.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 1-407 at TestProject tag
`phase4-reference` -- the first of four pieces the 960-line source splits into, cut on its own
`/-! ### -/` section boundaries. All 17 declarations carried over under their own names, in source
order; statements and proofs verbatim.
-/

namespace LandauDamping

open scoped InnerProductSpace

variable {n : ℕ}

/-! ## B1 (`lem:B-path`): the affine segment -/

/-- **B1.1 (`lem:B-path`, derivative).** The Japanese bracket along the affine segment
`θ ↦ Y + θ • Z` is differentiable with
`d/dθ ⟨Y + θ•Z⟩ = ⟪Y + θ•Z, Z⟫_ℝ / ⟨Y + θ•Z⟩`.

Route: differentiate the inner square `θ ↦ ⟪Y+θ•Z, Y+θ•Z⟫_ℝ` (bilinearity, `HasDerivAt.inner`),
rewrite it as `1 + ‖·‖²` (`real_inner_self_eq_norm_sq`), and chain through `√`
(`HasDerivAt.sqrt`).

Regime: **every** `Y`, `Z`, `θ` -- no window, no sign hypothesis. The denominator is safe because
`jbr ≥ 1 > 0` always, and the explicit continuous derivative formula is what makes the segment
path `C¹`. -/
theorem jbr_segment_hasDerivAt (Y Z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => jbr (Y + θ • Z))
      (⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)) θ := by
  -- derivative of the affine path
  have hpath : HasDerivAt (fun θ : ℝ => Y + θ • Z) Z θ := by
    simpa using ((hasDerivAt_id θ).smul_const Z).const_add Y
  -- derivative of the inner square, folded to `2 • ⟪W, Z⟫`
  have hin2 : HasDerivAt (fun θ : ℝ => (⟪Y + θ • Z, Y + θ • Z⟫_ℝ : ℝ))
      (2 * ⟪Y + θ • Z, Z⟫_ℝ) θ := by
    have h := hpath.inner ℝ hpath
    have he : ⟪Y + θ • Z, Z⟫_ℝ + ⟪Z, Y + θ • Z⟫_ℝ = 2 * ⟪Y + θ • Z, Z⟫_ℝ := by
      rw [real_inner_comm Z (Y + θ • Z)]; ring
    rwa [he] at h
  -- rewrite the inner square as `1 + ‖·‖²`
  have hnorm : (fun θ : ℝ => (1 : ℝ) + ⟪Y + θ • Z, Y + θ • Z⟫_ℝ)
      = fun θ : ℝ => 1 + ‖Y + θ • Z‖ ^ 2 := by
    funext t; rw [real_inner_self_eq_norm_sq]
  have hconst : HasDerivAt (fun θ : ℝ => (1 : ℝ) + ‖Y + θ • Z‖ ^ 2)
      (2 * ⟪Y + θ • Z, Z⟫_ℝ) θ := by
    have := hin2.const_add (1 : ℝ)
    rwa [hnorm] at this
  have hpos : (0 : ℝ) < 1 + ‖Y + θ • Z‖ ^ 2 := by positivity
  have hsqrt := hconst.sqrt hpos.ne'
  -- identify `√(1 + ‖·‖²)` with `jbr` and reconcile the derivative
  have hjbr : (fun θ : ℝ => jbr (Y + θ • Z))
      = fun θ : ℝ => Real.sqrt (1 + ‖Y + θ • Z‖ ^ 2) := by
    funext t; simp only [jbr]
  rw [hjbr]
  convert hsqrt using 1
  simp only [jbr]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **B1.2 (`lem:B-path`, derivative bound).** The segment-derivative factor is bounded by `‖Z‖`.
Cauchy--Schwarz gives `|⟪W, Z⟫_ℝ| ≤ ‖W‖·‖Z‖`, and `‖W‖ ≤ ⟨W⟩` absorbs the bracket denominator.

Regime: every `Y`, `Z`, `θ`. Note the bound is by `‖Z‖`, **not** `⟨Z⟩` -- that sharper form is
what `Core`'s integrand bound spends. -/
theorem abs_jbr_segment_deriv_le (Y Z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| ≤ ‖Z‖ := by
  rw [abs_div, abs_of_pos (jbr_pos _), div_le_iff₀ (jbr_pos _)]
  calc |⟪Y + θ • Z, Z⟫_ℝ| ≤ ‖Y + θ • Z‖ * ‖Z‖ := abs_real_inner_le_norm _ _
    _ ≤ jbr (Y + θ • Z) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (norm_le_jbr _) (norm_nonneg _)
    _ = ‖Z‖ * jbr (Y + θ • Z) := by ring

/-- **B1.2, weakened form.** The same factor bounded by the bracket `⟨Z⟩`, chaining the previous
bound with `‖Z‖ ≤ ⟨Z⟩`. Kept as a named corollary because downstream callers hold bracket data. -/
theorem abs_jbr_segment_deriv_le_jbr (Y Z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| ≤ jbr Z :=
  (abs_jbr_segment_deriv_le Y Z θ).trans (norm_le_jbr Z)

/-- **B1.3 (`lem:B-path`, window).** If `‖Z‖ ≤ (1/8)·⟨Y⟩` then the bracket stays in
`[(7/8)·⟨Y⟩, (9/8)·⟨Y⟩]` along the whole segment.

The reverse-triangle inequality `abs_jbr_sub_le` bounds `|⟨Y+θ•Z⟩ − ⟨Y⟩|` by
`‖θ•Z‖ = θ‖Z‖ ≤ ‖Z‖`, hence by `(1/8)·⟨Y⟩`.

Regime: `θ ∈ [0,1]` and the support hypothesis. **The hypothesis is deliberately on `‖Z‖`, not
`⟨Z⟩`** -- a caller holding `⟨Z⟩ ≤ (1/8)⟨Y⟩` supplies `‖Z‖ ≤ ⟨Z⟩` via `norm_le_jbr`, which is
strictly the weaker requirement of the two. -/
theorem jbr_segment_mem_window (Y Z : EuclideanSpace ℝ (Fin n)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hZ : ‖Z‖ ≤ (1 / 8) * jbr Y) :
    (7 / 8) * jbr Y ≤ jbr (Y + θ • Z) ∧ jbr (Y + θ • Z) ≤ (9 / 8) * jbr Y := by
  have hstep : (Y + θ • Z) - Y = θ • Z := by abel
  have hdiff : ‖(Y + θ • Z) - Y‖ ≤ (1 / 8) * jbr Y := by
    rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
    calc θ * ‖Z‖ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)
      _ = ‖Z‖ := one_mul _
      _ ≤ (1 / 8) * jbr Y := hZ
  have hb : |jbr (Y + θ • Z) - jbr Y| ≤ (1 / 8) * jbr Y :=
    (abs_jbr_sub_le (Y + θ • Z) Y).trans hdiff
  rw [abs_le] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-! ## B2.1: the E-symbol, its radial profile, and the segment derivative -/

/-- **B2.1 symbol.** The Gevrey commutator E-symbol `B_{λ,s,σ}(W) = exp(λ⟨W⟩ˢ)·⟨W⟩^{σ+1}`, all
powers `Real.rpow`. Bridged to the repository `symbolB` in slice 4's `FieldBridge`. -/
noncomputable def symbolBE (lam s σ : ℝ) (W : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (lam * jbr W ^ s) * jbr W ^ (σ + 1)

/-- **B2.1 scalar profile.** The one-variable radial profile `h(r) = exp(λ·rˢ)·r^{σ+1}` with
`symbolBE lam s σ W = hProfile lam s σ (jbr W)`. -/
noncomputable def hProfile (lam s σ r : ℝ) : ℝ :=
  Real.exp (lam * r ^ s) * r ^ (σ + 1)

/-- **B2.1 profile derivative.** `h'(r) = exp(λ·rˢ)·(λ·s·r^{σ+s} + (σ+1)·r^σ)`, the product/chain
rule of the profile, named so the bound `hProfileDeriv_le` has a subject. -/
noncomputable def hProfileDeriv (lam s σ r : ℝ) : ℝ :=
  Real.exp (lam * r ^ s) * (lam * s * r ^ (σ + s) + (σ + 1) * r ^ σ)

/-- The E-symbol factors through the scalar profile and the bracket -- definitional, `rfl`. -/
theorem symbolBE_eq_hProfile_jbr (lam s σ : ℝ) (W : EuclideanSpace ℝ (Fin n)) :
    symbolBE lam s σ W = hProfile lam s σ (jbr W) := rfl

/-- **B2.1 profile differentiability.** For `r > 0`, `hProfile lam s σ` has derivative
`hProfileDeriv lam s σ r`.

`d/dr exp(λrˢ) = exp(λrˢ)·λ·s·r^{s-1}` and `d/dr r^{σ+1} = (σ+1)r^σ`, then the product rule with
`Real.rpow_add` to combine `r^{s-1}·r^{σ+1} = r^{σ+s}`.

Regime: `0 < r` is the only hypothesis and it is essential -- `Real.rpow` is not differentiable at
`0` for general exponents. **No parameter signs are needed**, which is why the derivative exists
before any window is imposed. -/
theorem hProfile_hasDerivAt (lam s σ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (hProfile lam s σ) (hProfileDeriv lam s σ r) r := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (lam * r ^ s))
      (Real.exp (lam * r ^ s) * (lam * (s * r ^ (s - 1)))) r :=
    ((Real.hasDerivAt_rpow_const (Or.inl hrne)).const_mul lam).exp
  have hpow : HasDerivAt (fun r : ℝ => r ^ (σ + 1)) ((σ + 1) * r ^ (σ + 1 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hrne)
  have key : hProfileDeriv lam s σ r
      = Real.exp (lam * r ^ s) * (lam * (s * r ^ (s - 1))) * r ^ (σ + 1)
        + Real.exp (lam * r ^ s) * ((σ + 1) * r ^ (σ + 1 - 1)) := by
    have e1 : r ^ (σ + s) = r ^ (s - 1) * r ^ (σ + 1) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have e2 : r ^ (σ + 1 - 1 : ℝ) = r ^ σ := by
      rw [show (σ + 1 - 1 : ℝ) = σ by ring]
    unfold hProfileDeriv
    rw [e1, e2]; ring
  rw [key]
  exact hexp.mul hpow

/-- **B2.1 profile-derivative sign.** With nonnegative parameters and `r > 0` the profile
derivative is nonnegative -- which is what lets the absolute value drop out of the FTC integrand
in `Core`. -/
theorem hProfileDeriv_nonneg (lam s σ : ℝ) {r : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hσ : 0 ≤ σ) (hr : 0 < r) :
    0 ≤ hProfileDeriv lam s σ r := by
  unfold hProfileDeriv
  positivity

/-- **B2.1 segment derivative engine.** `d/dθ symbolBE(Y+θ•Z) = hProfileDeriv(⟨Y+θ•Z⟩) ·
(⟪Y+θ•Z, Z⟫_ℝ / ⟨Y+θ•Z⟩)`, by composing `hProfile_hasDerivAt` at `r = ⟨Y+θ•Z⟩ > 0` with
`jbr_segment_hasDerivAt`.

Regime: **every** `Y`, `Z`, `θ` and all parameters -- no window and no signs. That is the payoff
of the profile factorization: `jbr ≥ 1 > 0` supplies `hProfile_hasDerivAt`'s only hypothesis
unconditionally. -/
theorem symbolBE_segment_hasDerivAt (lam s σ : ℝ) (Y Z : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => symbolBE lam s σ (Y + θ • Z))
      (hProfileDeriv lam s σ (jbr (Y + θ • Z))
        * (⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z))) θ := by
  have hr : 0 < jbr (Y + θ • Z) := jbr_pos _
  have hinner := hProfile_hasDerivAt lam s σ hr
  have hjbr := jbr_segment_hasDerivAt Y Z θ
  exact hinner.comp θ hjbr

/-- **B2.1 refined window.** For `θ ∈ [0,1]`, `|⟨Y + θ•Z⟩ − ⟨Y⟩| ≤ ‖Z‖`.

This is the `|r − P| ≤ ‖Z‖` tangent input the pointwise bound needs, and it is **sharper than**
`jbr_segment_mem_window`'s `[7/8, 9/8]` bracket: it needs no support hypothesis at all, only
`θ ∈ [0,1]`. Both are used -- the window for the polynomial factor, this for the exponential. -/
theorem abs_jbr_segment_sub_le (Y Z : EuclideanSpace ℝ (Fin n)) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    |jbr (Y + θ • Z) - jbr Y| ≤ ‖Z‖ := by
  have hstep : (Y + θ • Z) - Y = θ • Z := by abel
  calc |jbr (Y + θ • Z) - jbr Y| ≤ ‖(Y + θ • Z) - Y‖ := abs_jbr_sub_le _ _
    _ = ‖θ • Z‖ := by rw [hstep]
    _ = θ * ‖Z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
    _ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)
    _ = ‖Z‖ := one_mul _

/-! ## B2.3: the exponential factor and the constant `c₀ = s·8^{s-1}` -/

/-- **B2.3 constant, positivity.** `0 < c₀ = s·8^{s-1}` for `0 < s`. -/
theorem c0_pos {s : ℝ} (hs : 0 < s) : 0 < s * (8 : ℝ) ^ (s - 1) :=
  mul_pos hs (Real.rpow_pos_of_pos (by norm_num) _)

/-- **B2.3 constant, `< 1`.** `c₀ < 1` for `0 < s < 1`, via `c₀ ≤ s·1 = s < 1` using
`8^{s-1} ≤ 8^0 = 1` (base `≥ 1`, exponent `≤ 0`). A packet-approved shortcut
(`representation_choices` Q4/R4) rather than a sharp estimate. -/
theorem c0_lt_one {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : s * (8 : ℝ) ^ (s - 1) < 1 := by
  have h8 : (8 : ℝ) ^ (s - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  calc s * (8 : ℝ) ^ (s - 1) ≤ s * 1 := mul_le_mul_of_nonneg_left h8 hs.le
    _ = s := mul_one s
    _ < 1 := hs1

/-- **B2.3 exponential-argument tangent bound.** For `0 < s < 1`, `0 < P`, and `Z`-data
`0 ≤ nZ`, `1 ≤ bZ`, `nZ ≤ bZ`, `bZ ≤ (1/8)·P`, any `0 < r ≤ P + nZ` satisfies
`rˢ ≤ Pˢ + c₀·bZˢ` with the **fixed** constant `c₀ = s·8^{s-1}`.

Route: `rˢ ≤ (P+nZ)ˢ` (monotonicity); `(P+nZ)ˢ − Pˢ ≤ s·P^{s-1}·nZ` (concavity, the base's
`rpow_concave_tangent_bound`); `nZ ≤ bZ` in the slope; then the rpow identity
`P^{s-1}·bZ = bZˢ·(bZ/P)^{1-s}` with `(bZ/P)^{1-s} ≤ (1/8)^{1-s} = 8^{s-1}`.

Regime: the constant is `P`-**independent**, which is the whole point -- it is what makes the
downstream bound θ-uniform. `bZ ≤ (1/8)·P` is what converts the `P`-dependent tangent slope into
that fixed constant. -/
theorem rpow_exp_arg_bound {s P nZ bZ r : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hP : 0 < P) (hnZ : 0 ≤ nZ) (hbZ : 1 ≤ bZ)
    (hnZbZ : nZ ≤ bZ) (hbZP : bZ ≤ (1 / 8) * P) (hr : r ≤ P + nZ) (hr0 : 0 < r) :
    r ^ s ≤ P ^ s + (s * (8 : ℝ) ^ (s - 1)) * bZ ^ s := by
  have hbZ0 : (0 : ℝ) < bZ := lt_of_lt_of_le one_pos hbZ
  have h1s : (0 : ℝ) ≤ 1 - s := by linarith
  -- Step 1: monotonicity of `r ↦ r^s`.
  have step1 : r ^ s ≤ (P + nZ) ^ s := Real.rpow_le_rpow hr0.le hr hs.le
  -- Step 2: concavity tangent bound at `P`.
  have step2 : (P + nZ) ^ s - P ^ s ≤ s * P ^ (s - 1) * nZ :=
    GevreyScalarInequalities.rpow_concave_tangent_bound hs hs1.le hP hnZ
  -- Step 3: replace `nZ` by `bZ` in the tangent slope (slope `≥ 0`).
  have hsP : (0 : ℝ) ≤ s * P ^ (s - 1) := by positivity
  have step3 : s * P ^ (s - 1) * nZ ≤ s * P ^ (s - 1) * bZ :=
    mul_le_mul_of_nonneg_left hnZbZ hsP
  -- rpow bookkeeping: `P^(s-1) = (P^(1-s))⁻¹`.
  have hPneg : P ^ (s - 1) = (P ^ (1 - s))⁻¹ := by
    rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg hP.le]
  -- `bZ^s · bZ^(1-s) = bZ`.
  have hbZsplit : bZ ^ s * bZ ^ (1 - s) = bZ := by
    rw [← Real.rpow_add hbZ0, show s + (1 - s) = 1 by ring, Real.rpow_one]
  -- `(bZ/P)^(1-s) = bZ^(1-s) · P^(s-1)`.
  have hdiv : (bZ / P) ^ (1 - s) = bZ ^ (1 - s) * P ^ (s - 1) := by
    rw [Real.div_rpow hbZ0.le hP.le, hPneg, div_eq_mul_inv]
  -- `(1/8)^(1-s) = 8^(s-1)`.
  have h18 : (1 / 8 : ℝ) ^ (1 - s) = (8 : ℝ) ^ (s - 1) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 8), show s - 1 = -(1 - s) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
  -- `bZ/P ≤ 1/8` and hence `(bZ/P)^(1-s) ≤ (1/8)^(1-s)`.
  have hratio : bZ / P ≤ 1 / 8 := by rw [div_le_iff₀ hP]; linarith
  have hratiorpow : (bZ / P) ^ (1 - s) ≤ (1 / 8 : ℝ) ^ (1 - s) :=
    Real.rpow_le_rpow (by positivity) hratio h1s
  -- Assemble the key identity/inequality `P^(s-1)·bZ ≤ 8^(s-1)·bZ^s`.
  have keyP : P ^ (s - 1) * bZ = bZ ^ s * (bZ / P) ^ (1 - s) := by
    rw [hdiv, ← mul_assoc, hbZsplit]; ring
  have keyineq : P ^ (s - 1) * bZ ≤ (8 : ℝ) ^ (s - 1) * bZ ^ s := by
    rw [keyP, mul_comm ((8 : ℝ) ^ (s - 1)) (bZ ^ s)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← h18]; exact hratiorpow
  have step4 : s * P ^ (s - 1) * bZ ≤ s * (8 : ℝ) ^ (s - 1) * bZ ^ s := by
    have h := mul_le_mul_of_nonneg_left keyineq hs.le
    calc s * P ^ (s - 1) * bZ = s * (P ^ (s - 1) * bZ) := by ring
      _ ≤ s * ((8 : ℝ) ^ (s - 1) * bZ ^ s) := h
      _ = s * (8 : ℝ) ^ (s - 1) * bZ ^ s := by ring
  -- Combine all steps.
  calc r ^ s ≤ (P + nZ) ^ s := step1
    _ ≤ P ^ s + s * P ^ (s - 1) * nZ := by linarith [step2]
    _ ≤ P ^ s + s * P ^ (s - 1) * bZ := by linarith [step3]
    _ ≤ P ^ s + s * (8 : ℝ) ^ (s - 1) * bZ ^ s := by linarith [step4]

/-! ## B2.3/B2.4: the polynomial factor and the θ-uniform pointwise bound -/

/-- **B2.4 constant.** `C_{s,σ} = (9/8)^{σ+1}·max(s, σ+1)`. Preserved verbatim (theorem-drift
firewall) as the canonical constant of the commutator core estimate. -/
noncomputable def profileDerivConst (s σ : ℝ) : ℝ :=
  (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1)

/-- **B2.3 polynomial factor + B2.4 collect (`lem:B-comm` pointwise core).** On the localization
window `(7/8)·P ≤ r ≤ (9/8)·P`, with the refined tangent input `r ≤ P + nZ` and support data
`1 ≤ bZ`, `nZ ≤ bZ`, `bZ ≤ (1/8)·P`,
`hProfileDeriv lam s σ r ≤ C_{s,σ}·exp(λPˢ)·exp(c₀λbZˢ)·(λP^{σ+s} + P^σ)`.

Route: the exponential factor via `rpow_exp_arg_bound` + `Real.exp_add`; the polynomial factors
`r^{σ+s}, r^σ ≤ (9/8)^{σ+1}·P^{·}` from `r ≤ (9/8)P` with the exponent merged up to `σ+1` (base
`9/8 ≥ 1`); then `s, σ+1 ≤ max s (σ+1)`.

Regime: stated in a **free scalar** `r` with the window as hypotheses, precisely so `Core` can
instantiate `r = ⟨Y+θ•Z⟩` and get a θ-**independent** right-hand side. `P > 0` is not assumed --
it is recovered from `1 ≤ bZ ≤ (1/8)·P`. -/
theorem hProfileDeriv_le {lam s σ P nZ bZ r : ℝ}
    (hlam : 0 ≤ lam) (hs : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ)
    (hbZ : 1 ≤ bZ) (hnZ : 0 ≤ nZ) (hnZbZ : nZ ≤ bZ) (hbZP : bZ ≤ (1 / 8) * P)
    (hlow : (7 / 8) * P ≤ r) (hupp : r ≤ (9 / 8) * P) (hrPnZ : r ≤ P + nZ) (hr0 : 0 < r) :
    hProfileDeriv lam s σ r ≤
      profileDerivConst s σ * Real.exp (lam * P ^ s)
        * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * bZ ^ s)
        * (lam * P ^ (σ + s) + P ^ σ) := by
  -- `P > 0` from `1 ≤ bZ ≤ (1/8)·P`.
  have hP : 0 < P := by linarith
  have hr_nn : 0 ≤ r := hr0.le
  have hP_nn : 0 ≤ P := hP.le
  have h98 : (1 : ℝ) ≤ 9 / 8 := by norm_num
  have hA98 : 0 ≤ (9 / 8 : ℝ) ^ (σ + 1) := Real.rpow_nonneg (by norm_num) (σ + 1)
  have hPσs : 0 ≤ P ^ (σ + s) := Real.rpow_nonneg hP_nn (σ + s)
  have hPσ : 0 ≤ P ^ σ := Real.rpow_nonneg hP_nn σ
  -- Polynomial factor bounds from `r ≤ (9/8)·P`, then merge exponent to `σ+1`.
  have hpow1' : r ^ (σ + s) ≤ (9 / 8 : ℝ) ^ (σ + 1) * P ^ (σ + s) := by
    calc r ^ (σ + s)
        ≤ (9 / 8 * P) ^ (σ + s) := Real.rpow_le_rpow hr_nn hupp (by linarith)
      _ = (9 / 8 : ℝ) ^ (σ + s) * P ^ (σ + s) := Real.mul_rpow (by norm_num) hP_nn
      _ ≤ (9 / 8 : ℝ) ^ (σ + 1) * P ^ (σ + s) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le h98 (by linarith)) hPσs
  have hpow2' : r ^ σ ≤ (9 / 8 : ℝ) ^ (σ + 1) * P ^ σ := by
    calc r ^ σ
        ≤ (9 / 8 * P) ^ σ := Real.rpow_le_rpow hr_nn hupp hσ
      _ = (9 / 8 : ℝ) ^ σ * P ^ σ := Real.mul_rpow (by norm_num) hP_nn
      _ ≤ (9 / 8 : ℝ) ^ (σ + 1) * P ^ σ :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le h98 (by linarith)) hPσ
  have hsmax : s ≤ max s (σ + 1) := le_max_left _ _
  have hσmax : σ + 1 ≤ max s (σ + 1) := le_max_right _ _
  -- Polynomial factor B, term by term, into the merged constant.
  have hB1 : lam * s * r ^ (σ + s)
      ≤ (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * lam * P ^ (σ + s) := by
    calc lam * s * r ^ (σ + s)
        ≤ lam * s * ((9 / 8 : ℝ) ^ (σ + 1) * P ^ (σ + s)) :=
          mul_le_mul_of_nonneg_left hpow1' (mul_nonneg hlam hs.le)
      _ ≤ lam * max s (σ + 1) * ((9 / 8 : ℝ) ^ (σ + 1) * P ^ (σ + s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmax hlam)
            (mul_nonneg hA98 hPσs)
      _ = (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * lam * P ^ (σ + s) := by ring
  have hB2 : (σ + 1) * r ^ σ
      ≤ (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * P ^ σ := by
    calc (σ + 1) * r ^ σ
        ≤ (σ + 1) * ((9 / 8 : ℝ) ^ (σ + 1) * P ^ σ) :=
          mul_le_mul_of_nonneg_left hpow2' (by linarith)
      _ ≤ max s (σ + 1) * ((9 / 8 : ℝ) ^ (σ + 1) * P ^ σ) :=
          mul_le_mul_of_nonneg_right hσmax (mul_nonneg hA98 hPσ)
      _ = (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * P ^ σ := by ring
  have hB : lam * s * r ^ (σ + s) + (σ + 1) * r ^ σ
      ≤ profileDerivConst s σ * (lam * P ^ (σ + s) + P ^ σ) := by
    unfold profileDerivConst
    calc lam * s * r ^ (σ + s) + (σ + 1) * r ^ σ
        ≤ (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * lam * P ^ (σ + s)
            + (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * P ^ σ := add_le_add hB1 hB2
      _ = (9 / 8 : ℝ) ^ (σ + 1) * max s (σ + 1) * (lam * P ^ (σ + s) + P ^ σ) := by ring
  -- Exponential factor A from the tangent bound.
  have hexpbound : lam * r ^ s
      ≤ lam * P ^ s + s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s := by
    have hrs := rpow_exp_arg_bound hs hs1 hP hnZ hbZ hnZbZ hbZP hrPnZ hr0
    calc lam * r ^ s
        ≤ lam * (P ^ s + s * (8 : ℝ) ^ (s - 1) * bZ ^ s) :=
          mul_le_mul_of_nonneg_left hrs hlam
      _ = lam * P ^ s + s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s := by ring
  have hA : Real.exp (lam * r ^ s)
      ≤ Real.exp (lam * P ^ s) * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s) := by
    calc Real.exp (lam * r ^ s)
        ≤ Real.exp (lam * P ^ s + s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s) :=
          Real.exp_le_exp.mpr hexpbound
      _ = Real.exp (lam * P ^ s) * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s) :=
          Real.exp_add _ _
  -- Nonnegativity of the multiplied factors.
  have hInner_nonneg : 0 ≤ lam * s * r ^ (σ + s) + (σ + 1) * r ^ σ := by
    have hrσs : 0 ≤ r ^ (σ + s) := Real.rpow_nonneg hr_nn (σ + s)
    have hrσ : 0 ≤ r ^ σ := Real.rpow_nonneg hr_nn σ
    have h1 : 0 ≤ lam * s * r ^ (σ + s) := mul_nonneg (mul_nonneg hlam hs.le) hrσs
    have h2 : 0 ≤ (σ + 1) * r ^ σ := mul_nonneg (by linarith) hrσ
    linarith
  have hb_nonneg :
      0 ≤ Real.exp (lam * P ^ s) * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s) :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  -- Collect: product of the two factor bounds, then rearrange to the stated shape.
  unfold hProfileDeriv
  calc Real.exp (lam * r ^ s) * (lam * s * r ^ (σ + s) + (σ + 1) * r ^ σ)
      ≤ (Real.exp (lam * P ^ s) * Real.exp (s * (8 : ℝ) ^ (s - 1) * lam * bZ ^ s))
          * (profileDerivConst s σ * (lam * P ^ (σ + s) + P ^ σ)) :=
        mul_le_mul hA hB hInner_nonneg hb_nonneg
    _ = profileDerivConst s σ * Real.exp (lam * P ^ s)
          * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * bZ ^ s) * (lam * P ^ (σ + s) + P ^ σ) := by
        ring

end LandauDamping
