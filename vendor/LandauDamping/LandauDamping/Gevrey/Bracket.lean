import Mathlib
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities
import LandauDamping.Parameters

/-!
# Inequalities for the Japanese bracket `jbr`

Everything in this file is a statement about `jbr` alone: no `LDParameters`, no Gevrey radius.
Three groups, in dependency order.

* **P03 infra A1** (`lem:A-triangle`, `lem:A-peetre`, packet `p03a-scalar-bracket-multiplier`):
  the one-sided and reverse triangle inequalities and Peetre submultiplicativity, over an
  arbitrary `[SeminormedAddGroup E]`.
* **P03 infra A3b** (`lem:A-lipbelow`): the Lipschitz-below bound `⟨t⟩ − ⟨τ⟩ ≥ ¼(t − τ)` on the
  real line, for `t ≥ 1` and `0 ≤ τ ≤ t`.
* **The two scalar time-gap engines.** `jbr_rpow_neg_sub_ge_quarter` and
  `jbr_rpow_neg_sub_ge_fallback` lower-bound the decrement `⟨τ⟩^{-a} − ⟨t⟩^{-a}` of P01's
  *closed-form* radius profile. They were extracted from the proofs of `lam_sub_ge_timegap`
  and `lam_sub_ge_timegap_fallback` when P09 Slice B (`DEC-10`) redefined `lam` as a tail
  integral: the Gevrey-radius statements are now derived by comparing the new integrand with
  the old one (`LandauDamping/Gevrey/Radius.lean`), and the arithmetic they used to consume
  lives here, `lam`-free.

## Provenance

The A1/A3b results were migrated from `PDE/Asymptotics/LandauDamping/GevreyRadius.lean` at
TestProject tag `phase4-reference` and moved here from `LandauDamping/Gevrey/Radius.lean` by the
P09 Slice B packet; statements and proofs are unchanged. The two scalar engines and
`hasDerivAt_jbr_rpow_neg` are that packet's `lam`-free restatements of proofs that were
previously inlined in `Radius.lean`.
-/

namespace LandauDamping

open Filter Topology

/-! ### Generic bracket triangle inequalities (`lem:A-triangle`, P03 packet_001 MR-A1.1)

The Japanese bracket obeys a one-sided triangle inequality with the norm on the second slot, and a
reverse triangle inequality controlled by the norm (hence by the bracket) of the difference. These
hold over any `SeminormedAddGroup` (the underlying `jbr` is stated there), so they apply both to the
real time variable and to general frequency vectors downstream. Everything is proved by comparing
squares (both sides `≥ 1 > 0`) via the norm triangle inequality, `‖X‖ ≤ ⟨X⟩`, and `Real.sqrt`
monotonicity. -/

/-- `‖X‖ ≤ ⟨X⟩`, from `⟨X⟩² = 1 + ‖X‖² ≥ ‖X‖²`. -/
theorem norm_le_jbr {E : Type*} [SeminormedAddGroup E] (X : E) : ‖X‖ ≤ jbr X := by
  change ‖X‖ ≤ Real.sqrt (1 + ‖X‖ ^ 2)
  calc ‖X‖ = Real.sqrt (‖X‖ ^ 2) := (Real.sqrt_sq (norm_nonneg X)).symm
    _ ≤ Real.sqrt (1 + ‖X‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg X])

/-- **`lem:A-triangle` (i).** One-sided bracket triangle inequality: `⟨X + Y⟩ ≤ ⟨X⟩ + ‖Y‖`. -/
theorem jbr_add_le {E : Type*} [SeminormedAddGroup E] (X Y : E) :
    jbr (X + Y) ≤ jbr X + ‖Y‖ := by
  have hX : ‖X‖ ≤ jbr X := norm_le_jbr X
  have hsq : jbr X ^ 2 = 1 + ‖X‖ ^ 2 := by unfold jbr; exact Real.sq_sqrt (by positivity)
  have hpos : (0 : ℝ) ≤ jbr X + ‖Y‖ := add_nonneg (le_trans (norm_nonneg X) hX) (norm_nonneg Y)
  change Real.sqrt (1 + ‖X + Y‖ ^ 2) ≤ jbr X + ‖Y‖
  rw [show jbr X + ‖Y‖ = Real.sqrt ((jbr X + ‖Y‖) ^ 2) from (Real.sqrt_sq hpos).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [norm_add_le X Y, norm_nonneg (X + Y), norm_nonneg X, norm_nonneg Y, hsq, hX,
    mul_nonneg (norm_nonneg Y) (sub_nonneg.mpr hX),
    mul_nonneg (sub_nonneg.mpr (norm_add_le X Y))
      (add_nonneg (norm_nonneg (X + Y)) (add_nonneg (norm_nonneg X) (norm_nonneg Y)))]

/-- One-sided reverse bracket bound `⟨X⟩ ≤ ⟨Y⟩ + ‖X - Y‖`, from `‖X‖ - ‖Y‖ ≤ ‖X - Y‖`
(`norm_sub_norm_le`). Valid over any `SeminormedAddGroup` (no commutativity needed). -/
theorem jbr_le_jbr_add_norm_sub {E : Type*} [SeminormedAddGroup E] (X Y : E) :
    jbr X ≤ jbr Y + ‖X - Y‖ := by
  have hY : ‖Y‖ ≤ jbr Y := norm_le_jbr Y
  have hsq : jbr Y ^ 2 = 1 + ‖Y‖ ^ 2 := by unfold jbr; exact Real.sq_sqrt (by positivity)
  have hnorm : ‖X‖ ≤ ‖Y‖ + ‖X - Y‖ :=
    calc ‖X‖ = ‖(X - Y) + Y‖ := by rw [sub_add_cancel]
      _ ≤ ‖X - Y‖ + ‖Y‖ := norm_add_le _ _
      _ = ‖Y‖ + ‖X - Y‖ := by ring
  have hpos : (0 : ℝ) ≤ jbr Y + ‖X - Y‖ :=
    add_nonneg (le_trans (norm_nonneg Y) hY) (norm_nonneg _)
  change Real.sqrt (1 + ‖X‖ ^ 2) ≤ jbr Y + ‖X - Y‖
  rw [show jbr Y + ‖X - Y‖ = Real.sqrt ((jbr Y + ‖X - Y‖) ^ 2) from (Real.sqrt_sq hpos).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [hnorm, norm_nonneg X, norm_nonneg Y, norm_nonneg (X - Y), hsq, hY,
    mul_nonneg (norm_nonneg (X - Y)) (sub_nonneg.mpr hY),
    mul_nonneg (sub_nonneg.mpr hnorm)
      (add_nonneg (norm_nonneg X) (add_nonneg (norm_nonneg Y) (norm_nonneg (X - Y))))]

/-- **`lem:A-triangle` (ii), reverse triangle.** `|⟨X⟩ - ⟨Y⟩| ≤ ‖X - Y‖`. -/
theorem abs_jbr_sub_le {E : Type*} [SeminormedAddGroup E] (X Y : E) :
    |jbr X - jbr Y| ≤ ‖X - Y‖ := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [jbr_le_jbr_add_norm_sub X Y], ?_⟩
  have h := jbr_le_jbr_add_norm_sub Y X
  rw [norm_sub_rev] at h
  linarith [h]

/-- **`lem:A-triangle` (ii), second half.** `‖X - Y‖ ≤ ⟨X - Y⟩` (a special case of
`norm_le_jbr` at `X - Y`). -/
theorem norm_sub_le_jbr_sub {E : Type*} [SeminormedAddGroup E] (X Y : E) :
    ‖X - Y‖ ≤ jbr (X - Y) := norm_le_jbr (X - Y)

/-!
### Peetre submultiplicativity of the Japanese bracket (MR-A1.2)

The bracket is submultiplicative up to a `√2` constant: `⟨X + Y⟩ ≤ √2 · ⟨X⟩ · ⟨Y⟩`, with the
`rpow` power form `⟨X + Y⟩^β ≤ 2^(β/2) · ⟨X⟩^β · ⟨Y⟩^β` for `β ≥ 0`. Both hold over any
`SeminormedAddGroup`. The base case compares squares via `‖X + Y‖² ≤ 2‖X‖² + 2‖Y‖²`, which yields
`1 + ‖X + Y‖² ≤ 2(1 + ‖X‖²)(1 + ‖Y‖²)`; the power form propagates it through `Real.rpow_le_rpow`,
`Real.mul_rpow`, and `(√2)^β = 2^(β/2)`. -/

/-- **`lem:A-peetre` (i).** Peetre submultiplicativity: `⟨X + Y⟩ ≤ √2 · ⟨X⟩ · ⟨Y⟩`. -/
theorem jbr_add_le_sqrt_two_mul {E : Type*} [SeminormedAddGroup E] (X Y : E) :
    jbr (X + Y) ≤ Real.sqrt 2 * jbr X * jbr Y := by
  have hsqX : jbr X ^ 2 = 1 + ‖X‖ ^ 2 := by unfold jbr; exact Real.sq_sqrt (by positivity)
  have hsqY : jbr Y ^ 2 = 1 + ‖Y‖ ^ 2 := by unfold jbr; exact Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRHSpos : (0 : ℝ) ≤ Real.sqrt 2 * jbr X * jbr Y :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos X).le) (jbr_pos Y).le
  change Real.sqrt (1 + ‖X + Y‖ ^ 2) ≤ Real.sqrt 2 * jbr X * jbr Y
  rw [show Real.sqrt 2 * jbr X * jbr Y = Real.sqrt ((Real.sqrt 2 * jbr X * jbr Y) ^ 2) from
      (Real.sqrt_sq hRHSpos).symm]
  apply Real.sqrt_le_sqrt
  have hexp : (Real.sqrt 2 * jbr X * jbr Y) ^ 2 = 2 * jbr X ^ 2 * jbr Y ^ 2 := by
    rw [mul_pow, mul_pow, hs2]
  rw [hexp, hsqX, hsqY]
  nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg (X + Y), sq_nonneg (‖X‖ - ‖Y‖),
    mul_nonneg (sub_nonneg.mpr (norm_add_le X Y))
      (add_nonneg (add_nonneg (norm_nonneg X) (norm_nonneg Y)) (norm_nonneg (X + Y))),
    mul_nonneg (sq_nonneg ‖X‖) (sq_nonneg ‖Y‖)]

/-- **`lem:A-peetre` (ii), power form.** For `β ≥ 0`, `⟨X + Y⟩^β ≤ 2^(β/2) · ⟨X⟩^β · ⟨Y⟩^β`
(`rpow`). Propagates `jbr_add_le_sqrt_two_mul` through `Real.rpow_le_rpow`, `Real.mul_rpow`, and the
identity `(√2)^β = 2^(β/2)`. -/
theorem jbr_rpow_add_le {E : Type*} [SeminormedAddGroup E] (X Y : E) {β : ℝ} (hβ : 0 ≤ β) :
    jbr (X + Y) ^ β ≤ 2 ^ (β / 2) * jbr X ^ β * jbr Y ^ β := by
  have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hXpos : (0 : ℝ) ≤ jbr X := (jbr_pos X).le
  have hYpos : (0 : ℝ) ≤ jbr Y := (jbr_pos Y).le
  have hconst : Real.sqrt 2 ^ β = 2 ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc jbr (X + Y) ^ β
      ≤ (Real.sqrt 2 * jbr X * jbr Y) ^ β :=
        Real.rpow_le_rpow (jbr_pos (X + Y)).le (jbr_add_le_sqrt_two_mul X Y) hβ
    _ = Real.sqrt 2 ^ β * jbr X ^ β * jbr Y ^ β := by
        rw [Real.mul_rpow (mul_nonneg hs2 hXpos) hYpos, Real.mul_rpow hs2 hXpos]
    _ = 2 ^ (β / 2) * jbr X ^ β * jbr Y ^ β := by rw [hconst]

/-! ### Lipschitz-below bound for the scalar bracket (`lem:A-lipbelow`, P03 packet_001 A3b)

For `t ≥ 1` the bracket increment `⟨t⟩ − ⟨τ⟩` grows at least linearly, `⟨t⟩ − ⟨τ⟩ ≥ ¼(t − τ)`, on
`0 ≤ τ ≤ t`. The `t ≥ 1` hypothesis is essential (it is what makes `⟨t⟩ ≤ 2t` hold). Proved by a
squares-only route that avoids all `Real.sqrt` numerics: writing `A = ⟨t⟩`, `B = ⟨τ⟩`, one has
`(A − B)(A + B) = A² − B² = t² − τ² = (t − τ)(t + τ)`, so it suffices that `A + B ≤ 4(t + τ)`, which
follows from `A ≤ 2t` (needs `t ≥ 1`) and `B ≤ 1 + τ`; dividing by `A + B > 0` gives the claim. This
is the linear engine behind `jbr_rpow_neg_sub_ge_quarter`. -/

/-- **`lem:A-lipbelow`.** Lipschitz-below bracket bound: for `t ≥ 1` and `0 ≤ τ ≤ t`,
`⟨t⟩ − ⟨τ⟩ ≥ ¼(t − τ)`. -/
theorem jbr_sub_ge_quarter {t τ : ℝ} (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    jbr t - jbr τ ≥ (1 / 4) * (t - τ) := by
  rw [jbr_real t, jbr_real τ]
  have hA2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have hApos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hBpos : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  -- `⟨t⟩ = √(1 + t²) ≤ 2t` for `t ≥ 1` (since `1 + t² ≤ 4t² ⟺ 1 ≤ 3t²`)
  have hAle : Real.sqrt (1 + t ^ 2) ≤ 2 * t := by
    rw [show (2 * t) = Real.sqrt ((2 * t) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [ht])
  -- `⟨τ⟩ = √(1 + τ²) ≤ 1 + τ` for `τ ≥ 0` (since `1 + τ² ≤ (1 + τ)²`)
  have hBle : Real.sqrt (1 + τ ^ 2) ≤ 1 + τ := by
    rw [show (1 + τ) = Real.sqrt ((1 + τ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ0])
  set A := Real.sqrt (1 + t ^ 2)
  set B := Real.sqrt (1 + τ ^ 2)
  have hAB : 0 < A + B := by linarith
  -- difference of squares: `(A − B)(A + B) = t² − τ²`
  have hdiff : (A - B) * (A + B) = t ^ 2 - τ ^ 2 := by
    have h : (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
    rw [h, hA2, hB2]; ring
  -- `A + B ≤ 4(t + τ)`, so `(A − B)(A + B) = (t − τ)(t + τ) ≥ ¼(t − τ)(A + B)`
  have hmul : (1 / 4) * (t - τ) * (A + B) ≤ (A - B) * (A + B) := by
    rw [hdiff]
    nlinarith [mul_nonneg (sub_nonneg.mpr hτt) (show (0 : ℝ) ≤ 4 * (t + τ) - (A + B) by linarith)]
  exact le_of_mul_le_mul_right hmul hAB

/-! ### The scalar radius profile `t ↦ ⟨t⟩^{-a}` and its two decrement bounds

`⟨t⟩^{-a}` is P01's radius profile — the closed form that `lam` used before P09 Slice B replaced
it by a tail integral. All three lemmas below are about that profile alone. They survive the
redefinition because the new integrand dominates the old one pointwise on `[0,∞)`:
`r·⟨r⟩^{-a-2} = (r/⟨r⟩)·⟨r⟩^{-1-a} ≤ ⟨r⟩^{-1-a}`, which is `Radius.lean`'s
`lam_sub_ge_delta_mul_jbr_rpow_sub`. -/

/-- **The chain rule for the scalar radius profile.** `d/dt ⟨t⟩^{-a} = -(a·t·⟨t⟩^{-a-2})`, through
`⟨t⟩ = √(1 + t²)`; valid at every real `t` because `⟨t⟩ > 0`. Formerly the body of
`hasDerivAt_lam`, which under P09 Slice B is an FTC-2 statement instead. -/
theorem hasDerivAt_jbr_rpow_neg (a t : ℝ) :
    HasDerivAt (fun r : ℝ => jbr r ^ (-a)) (-(a * t * jbr t ^ (-a - 2))) t := by
  have hjbrpos := jbr_pos t
  have hvpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  -- derivative of the inner polynomial `1 + t²`
  have hv : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  -- derivative of `⟨t⟩ = √(1 + t²)`
  have hjbr0 := hv.sqrt hvpos.ne'
  rw [show (fun y : ℝ => Real.sqrt (1 + y ^ 2)) = (fun y : ℝ => jbr y) from by
      funext y; rw [jbr_real]] at hjbr0
  rw [← jbr_real t] at hjbr0
  -- derivative of `⟨t⟩^(-a)` via `rpow_const`
  have hg := hjbr0.rpow_const (p := -a) (Or.inl hjbrpos.ne')
  have hpow : (jbr t)⁻¹ * jbr t ^ (-a - 1) = jbr t ^ (-a - 2) := by
    rw [show (jbr t)⁻¹ = jbr t ^ (-1 : ℝ) from (Real.rpow_neg_one (jbr t)).symm,
      ← Real.rpow_add hjbrpos]
    congr 1
    ring
  have hderiv_eq : 2 * t / (2 * jbr t) * (-a) * jbr t ^ (-a - 1)
      = -(a * t * jbr t ^ (-a - 2)) := by
    rw [show 2 * t / (2 * jbr t) = t * (jbr t)⁻¹ from by
        rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]]
    rw [show t * (jbr t)⁻¹ * (-a) * jbr t ^ (-a - 1)
          = -a * t * ((jbr t)⁻¹ * jbr t ^ (-a - 1)) from by ring, hpow]
    ring
  rw [← hderiv_eq]
  exact hg

/-- The real-line bracket is continuous, hence so is `r ↦ a·r·⟨r⟩^(-a-2)` — the integrand of the
scalar radius profile's fundamental theorem of calculus. -/
theorem continuous_jbr_rpow_mul (a : ℝ) :
    Continuous (fun r : ℝ => a * r * jbr r ^ (-a - 2)) := by
  have hcont_jbr : Continuous (fun r : ℝ => jbr r) := by
    have hEq : (fun r : ℝ => jbr r) = fun r : ℝ => Real.sqrt (1 + r ^ 2) := funext jbr_real
    rw [hEq]; fun_prop
  have hcont_pow : Continuous (fun r : ℝ => jbr r ^ (-a - 2)) :=
    hcont_jbr.rpow_const (fun r => Or.inl (jbr_pos r).ne')
  exact (by fun_prop : Continuous (fun r : ℝ => a * r)).mul hcont_pow

/-- **The scalar radius profile's FTC representation.**
`⟨τ⟩^(-a) − ⟨t⟩^(-a) = ∫_τ^t a·r·⟨r⟩^(-a-2)`, at every pair of reals. This is what lets the
P09 Slice B radius be compared with P01's closed form: the two decrements are integrals of the
two integrands, and `r·⟨r⟩^(-a-2) ≤ ⟨r⟩^(-1-a)` on `[0,∞)`. -/
theorem jbr_rpow_neg_sub_eq_intervalIntegral (a τ t : ℝ) :
    jbr τ ^ (-a) - jbr t ^ (-a) = ∫ r in τ..t, a * r * jbr r ^ (-a - 2) := by
  have hFTC : ∫ r in τ..t, -(a * r * jbr r ^ (-a - 2)) = jbr t ^ (-a) - jbr τ ^ (-a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_jbr_rpow_neg a r)
      ((continuous_jbr_rpow_mul a).neg.intervalIntegrable τ t)
  rw [intervalIntegral.integral_neg] at hFTC
  linarith

/-- **`lem:A-timegap`, the scalar core.** For `a ∈ (0,1]`, `t ≥ 1` and `0 ≤ τ ≤ t`,

`⟨τ⟩^(-a) − ⟨t⟩^(-a) ≥ (a/4)·(t − τ)/(⟨τ⟩^a·⟨t⟩)`.

Writing `A = ⟨t⟩`, `B = ⟨τ⟩` and `u = B/A ∈ (0,1]`, the concave Bernoulli inequality
`GevreyScalarInequalities.rpow_bernoulli_lower` gives `a·(A − B)/A ≤ (A^a − B^a)/A^a`, whence
`⟨τ⟩^(-a) − ⟨t⟩^(-a) ≥ a·(A − B)/(A·B^a)`; the Lipschitz-below bound `A − B ≥ ¼(t − τ)`
(`jbr_sub_ge_quarter`) closes it. The `t ≥ 1` hypothesis is **essential** and enters only through
`jbr_sub_ge_quarter`. -/
theorem jbr_rpow_neg_sub_ge_quarter {a t τ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    jbr τ ^ (-a) - jbr t ^ (-a) ≥ (a / 4) * (t - τ) / (jbr τ ^ a * jbr t) := by
  have hApos : 0 < jbr t := jbr_pos t
  have hBpos : 0 < jbr τ := jbr_pos τ
  -- monotonicity `⟨τ⟩ ≤ ⟨t⟩` from `0 ≤ τ ≤ t`
  have hBA : jbr τ ≤ jbr t := by
    rw [jbr_real τ, jbr_real t]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ0, hτt])
  set A := jbr t with hAdef
  set B := jbr τ with hBdef
  have hAa : 0 < A ^ a := Real.rpow_pos_of_pos hApos _
  have hBa : 0 < B ^ a := Real.rpow_pos_of_pos hBpos _
  -- concave Bernoulli with `u = B/A ∈ (0,1]`
  have hu0 : 0 < B / A := div_pos hBpos hApos
  have hu1 : B / A ≤ 1 := (div_le_one hApos).mpr hBA
  have hbern := GevreyScalarInequalities.rpow_bernoulli_lower
    (a := a) (u := B / A) ⟨ha0, ha1⟩ ⟨hu0, hu1⟩
  rw [Real.div_rpow hBpos.le hApos.le] at hbern
  -- clear denominators of Bernoulli: `a·(A − B)·A^a ≤ (A^a − B^a)·A`
  have hbern'' : a * (A - B) * A ^ a ≤ (A ^ a - B ^ a) * A := by
    have hAne : A ≠ 0 := hApos.ne'
    have e1 : a * (1 - B / A) = a * (A - B) / A := by field_simp
    have e2 : 1 - B ^ a / A ^ a = (A ^ a - B ^ a) / A ^ a := by field_simp
    rw [e1, e2, div_le_div_iff₀ hApos hAa] at hbern
    exact hbern
  -- Lipschitz-below `A − B ≥ ¼·(t − τ)`
  have hlip : (1 / 4) * (t - τ) ≤ A - B := jbr_sub_ge_quarter ht hτ0 hτt
  -- core: `a·(A − B)/(A·B^a) ≤ ⟨τ⟩^(−a) − ⟨t⟩^(−a)`
  have key : a * (A - B) / (A * B ^ a) ≤ B ^ (-a) - A ^ (-a) := by
    rw [Real.rpow_neg hBpos.le, Real.rpow_neg hApos.le, inv_sub_inv hBa.ne' hAa.ne',
      div_le_div_iff₀ (mul_pos hApos hBa) (mul_pos hBa hAa)]
    nlinarith [mul_le_mul_of_nonneg_right hbern'' hBa.le]
  rw [ge_iff_le]
  calc (a / 4) * (t - τ) / (B ^ a * A)
      ≤ a * (A - B) / (A * B ^ a) := by
        rw [div_le_div_iff₀ (mul_pos hBa hApos) (mul_pos hApos hBa)]
        nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip ha0.le)
          (mul_pos hApos hBa).le]
    _ ≤ B ^ (-a) - A ^ (-a) := key

/-- **`rem:A-timegap-fallback`, the scalar core.** For `a > 0`, `0 ≤ τ ≤ t`,

`⟨τ⟩^(-a) − ⟨t⟩^(-a) ≥ (a/2)·(t² − τ²)/⟨t⟩^(a+2)`,

with **no** `t ≥ 1` gate. Route (FTC): `hasDerivAt_jbr_rpow_neg` gives
`⟨τ⟩^(-a) − ⟨t⟩^(-a) = ∫_τ^t a·r·⟨r⟩^(-a-2) dr`; on `[τ,t]` with `r ≥ 0` one has `⟨r⟩ ≤ ⟨t⟩` and the
exponent is negative, so the integrand is `≥ a·⟨t⟩^(-a-2)·r`, and `∫_τ^t r dr = (t² − τ²)/2`. -/
theorem jbr_rpow_neg_sub_ge_fallback {a t τ : ℝ} (ha0 : 0 < a)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) :
    jbr τ ^ (-a) - jbr t ^ (-a) ≥ (a / 2) * (t ^ 2 - τ ^ 2) / jbr t ^ (a + 2) := by
  have hcont_g : Continuous (fun r : ℝ => a * r * jbr r ^ (-a - 2)) := continuous_jbr_rpow_mul a
  have hrep := jbr_rpow_neg_sub_eq_intervalIntegral a τ t
  -- lower bound the integrand by the constant-`⟨t⟩` version, then integrate
  have hmono : (∫ r in τ..t, a * jbr t ^ (-a - 2) * r)
      ≤ ∫ r in τ..t, a * r * jbr r ^ (-a - 2) := by
    refine intervalIntegral.integral_mono_on hτt
      ((by fun_prop : Continuous (fun r : ℝ => a * jbr t ^ (-a - 2) * r)).intervalIntegrable τ t)
      (hcont_g.intervalIntegrable τ t) ?_
    intro x hx
    simp only [Set.mem_Icc] at hx
    obtain ⟨hxτ, hxt⟩ := hx
    have hx0 : 0 ≤ x := le_trans hτ0 hxτ
    have hbrx : jbr x ≤ jbr t := by
      rw [jbr_real x, jbr_real t]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hpow : jbr t ^ (-a - 2) ≤ jbr x ^ (-a - 2) :=
      Real.rpow_le_rpow_of_nonpos (jbr_pos x) hbrx (by linarith)
    have hpre : 0 ≤ a * x := mul_nonneg ha0.le hx0
    calc a * jbr t ^ (-a - 2) * x
        = a * x * jbr t ^ (-a - 2) := by ring
      _ ≤ a * x * jbr x ^ (-a - 2) := mul_le_mul_of_nonneg_left hpow hpre
  -- evaluate the lower integral: `∫_τ^t C·r = C·(t² − τ²)/2`
  have hlow : (∫ r in τ..t, a * jbr t ^ (-a - 2) * r)
      = a * jbr t ^ (-a - 2) * ((t ^ 2 - τ ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  -- `⟨t⟩^(−a−2) = (⟨t⟩^(a+2))⁻¹`
  have hexp : jbr t ^ (-a - 2) = (jbr t ^ (a + 2))⁻¹ := by
    rw [← Real.rpow_neg (jbr_pos t).le]; congr 1; ring
  have hne : jbr t ^ (a + 2) ≠ 0 := (Real.rpow_pos_of_pos (jbr_pos t) _).ne'
  rw [ge_iff_le, hrep]
  calc (a / 2) * (t ^ 2 - τ ^ 2) / jbr t ^ (a + 2)
      = ∫ r in τ..t, a * jbr t ^ (-a - 2) * r := by
        rw [hlow, hexp]; field_simp
    _ ≤ ∫ r in τ..t, a * r * jbr r ^ (-a - 2) := hmono

end LandauDamping
