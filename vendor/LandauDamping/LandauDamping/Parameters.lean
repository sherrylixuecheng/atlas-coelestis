import Mathlib
import AnalysisBase.FunctionSpaces.OneDimIntegralEstimates

/-!
# Landau-damping parameter hierarchy (`LDParameters`)

Definition **D1** of packet P01 (`p01-bootstrap-norms`): the `LDParameters` structure
carrying the real parameters and *all* of the proof obligations used by the Landau-damping
bootstrap, together with the derived Gevrey radius `lam` and the Japanese bracket `jbr`.

This is the foundational structure every later module imports. Every inequality of the
source hierarchy is carried verbatim, including ones P01 itself does not consume (`lam2`
bounds, `a < 1`, `m > d/2`, `sigma > b + d + 10`, `1/3 < s`, `s_* <= 1`), so that later
packets can `import` rather than restate them. No smallness hypothesis is added beyond
`(1 + a) * delta < lam1 - lamInf`, the only nontrivial smallness the source actually uses.

## The derivative-first Gevrey radius `lam` (P09 Slice B, register entry `DEC-10`)

`lam` is **not** P01's closed form `lamInf + delta * <t> ^ (-a)`. It is P09's
*derivative-first* radius `lambda_dagger` of `eq:P09-lamdagger`,

`lam P t = P.lamInf + P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a)`,

whose defining property is its derivative `-a * delta * <t> ^ (-1 - a)` (`hasDerivAt_lam`,
`LandauDamping/Gevrey/Radius.lean`). The reason for the change is `DEC-10`: under the closed
form the dissipation `-lambda-dot` vanishes at `t = 0`, so P08/P09's absorption hypothesis
`(Lambda)` — `c_lambda * <t> ^ (-2) <= -lambda-dot t` — is false at the origin for every
`c_lambda > 0`. For `lam` as defined here it holds at every `t >= 0` with `c_lambda = a * delta`
(`neg_deriv_lam_ge`).

Two consequences a reader of P01 should know about:

* `lam P 0 = lamInf + delta` is **no longer an equation** — the normalizing integral has no
  elementary closed form. What survives is the bound `lam_zero_le`,
  `lam P 0 - lamInf <= (1 + a) * delta` (`eq:P09-lamdagger-sup`), and it is why the field
  `hdelta_top` now carries the `(1 + a)` factor.
* `lam` is *strictly decreasing on all of `ℝ`*, so `lam P t <= lam P 0` needs `0 <= t`
  (`lam_le_lam_zero`). Below the origin the tail integral grows without bound.

## The `jbr` norm caution

`jbr` is stated over any `SeminormedAddGroup` so it applies to the real time variable `t`.
**Do not apply it to a lattice frequency.** `PeriodicBox.LatticeVec d = Fin d -> Int` carries
Mathlib's Pi *sup* norm, so `jbr k` would silently be the wrong object; the correct
ell-2 bracket for a lattice vector is `AnalysisBase`'s `CylinderFourier.latticeBracket`.
Every use in this development is at `E = R`.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/Parameters.lean` at TestProject tag
`phase4-reference`; `lam`, `hdelta_top` and `lam_zero` were then edited by the P09 Slice B
packet as recorded above.
-/

namespace LandauDamping

open MeasureTheory

/-- **D1 — `LDParameters`.** The Landau-damping parameter hierarchy in dimension `d ≥ 1`.

Real fields `s, sstar, m, b, sigma, lam1, lamInf, lam2, a, delta` together with all the
proof obligations of `ass:P01-params`. Every inequality is carried, including those not
consumed by P01 (they are needed by downstream packets); no extra smallness hypothesis is
added beyond `hdelta_top : (1 + a) * delta < lam1 - lamInf`. Following Q-LEAN-6, `m : ℝ`. -/
structure LDParameters (d : ℕ) where
  /-- The dimension is at least one. -/
  hd : 1 ≤ d
  /-- Gevrey regularity exponent. -/
  s : ℝ
  /-- Initial-data Gevrey exponent `s_∗`. -/
  sstar : ℝ
  /-- Velocity-moment order (real, per Q-LEAN-6). -/
  m : ℝ
  /-- Time-weight exponent. -/
  b : ℝ
  /-- Sobolev order. -/
  sigma : ℝ
  /-- Largest Gevrey radius `λ₁`. -/
  lam1 : ℝ
  /-- Limiting Gevrey radius `λ_∞`. -/
  lamInf : ℝ
  /-- Auxiliary radius `λ₂` (carried for downstream packets; unused in P01). -/
  lam2 : ℝ
  /-- Radius-decay exponent. -/
  a : ℝ
  /-- Radius drop `δ`. -/
  delta : ℝ
  /-- `1/3 < s`. -/
  hs_lo : 1 / 3 < s
  /-- `s < s_∗`. -/
  hs : s < sstar
  /-- `s_∗ ≤ 1`. -/
  hsstar : sstar ≤ 1
  /-- `m > d/2`. -/
  hm : (d : ℝ) / 2 < m
  /-- `b > 6`. -/
  hb : 6 < b
  /-- `σ > b + d + 10`. -/
  hsigma : (b + d + 10 : ℝ) < sigma
  /-- `0 < λ₂`. -/
  hlam2 : 0 < lam2
  /-- `λ₂ < λ_∞`. -/
  hlam2inf : lam2 < lamInf
  /-- `λ_∞ < λ₁`. -/
  hlaminf1 : lamInf < lam1
  /-- `0 < a`. -/
  ha_lo : 0 < a
  /-- `a < 1`. -/
  ha_hi : a < 1
  /-- `0 < δ`. -/
  hdelta : 0 < delta
  /-- `(1 + a)·δ < λ₁ - λ_∞`, the only smallness actually used by P01.

  The `(1 + a)` factor is P09 Slice B's (`DEC-10`'s) tightening: the derivative-first radius
  `lam` gives only the *bound* `lam P 0 - λ_∞ ≤ (1 + a)δ` (`eq:P09-lamdagger-sup`) where P01's
  closed form gave the equation `λ(0) = λ_∞ + δ`, so the field must absorb the factor for
  `lam_zero_lt_lam1` to survive. It is strictly stronger than P01's `δ < λ₁ - λ_∞`. -/
  hdelta_top : (1 + a) * delta < lam1 - lamInf

/-- The Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)`. Stated over any seminormed additive group so
that it applies both to the real time variable `t` (for `lam`) and to general frequency
vectors downstream. -/
noncomputable def jbr {E : Type*} [SeminormedAddGroup E] (x : E) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

/-- `1 ≤ ⟨x⟩`. -/
theorem one_le_jbr {E : Type*} [SeminormedAddGroup E] (x : E) : 1 ≤ jbr x := by
  change (1 : ℝ) ≤ Real.sqrt (1 + ‖x‖ ^ 2)
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x‖])

/-- `0 < ⟨x⟩`. -/
theorem jbr_pos {E : Type*} [SeminormedAddGroup E] (x : E) : 0 < jbr x :=
  lt_of_lt_of_le one_pos (one_le_jbr x)

/-- `⟨0⟩ = 1`. -/
@[simp] theorem jbr_zero {E : Type*} [SeminormedAddGroup E] : jbr (0 : E) = 1 := by
  simp [jbr]

/-- Over the reals the Japanese bracket simplifies to `⟨t⟩ = √(1 + t²)` (the norm square
`‖t‖² = |t|² = t²` is differentiable, unlike `‖t‖`). -/
theorem jbr_real (t : ℝ) : jbr t = Real.sqrt (1 + t ^ 2) := by
  unfold jbr
  rw [Real.norm_eq_abs, sq_abs]

/-- Every real power of the scalar bracket is a power of `1 + t²`: `⟨t⟩^β = (1 + t²)^(β/2)`.
The bridge between this development's `jbr` and `AnalysisBase`'s `(1 + u²)`-power integral
estimates. -/
theorem jbr_rpow_eq_one_add_sq_rpow (t β : ℝ) : jbr t ^ β = (1 + t ^ 2) ^ (β / 2) := by
  have hnn : (0 : ℝ) ≤ 1 + t ^ 2 := by positivity
  rw [jbr_real, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
  congr 1
  ring

/-! ## The tail integral defining the Gevrey radius

`lam` below is the *derivative-first* radius `λ†` of `eq:P09-lamdagger`, so its value is a tail
integral rather than a closed form. The three facts a consumer needs about that integral —
integrability, nonnegativity, and the explicit bound `a·∫_0^∞⟨u⟩^{-1-a} ≤ 1 + a` — are proved
here, before the definition, out of `AnalysisBase`'s `(1 + u²)`-power estimates. -/

/-- **Integrability of the bracket power.** `u ↦ ⟨u⟩^β` is integrable on all of `ℝ` as soon as
`β < -1`: after `jbr_rpow_eq_one_add_sq_rpow` this is Mathlib's
`integrable_rpow_neg_one_add_norm_sq` at `E = ℝ` (where `finrank ℝ ℝ = 1 < -β`). -/
theorem integrable_jbr_rpow {β : ℝ} (hβ : β < -1) :
    Integrable (fun u : ℝ => jbr u ^ β) := by
  have hnr : ((Module.finrank ℝ ℝ : ℕ) : ℝ) < -β := by
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hnr
  have heq : (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(-β) / 2)) = fun u : ℝ => jbr u ^ β := by
    funext u
    rw [jbr_rpow_eq_one_add_sq_rpow, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [heq] at h
  exact h

/-- **Item 3 of the P09 Slice B blueprint.** The integrand of `lam` is integrable on every
tail `Set.Ioi t`, because it is integrable on all of `ℝ` (`integrable_jbr_rpow` at
`β = -1 - a < -1`, which is `P.ha_lo`). -/
theorem integrableOn_jbr_rpow_Ioi {d : ℕ} (P : LDParameters d) (t : ℝ) :
    IntegrableOn (fun u : ℝ => jbr u ^ (-1 - P.a)) (Set.Ioi t) :=
  (integrable_jbr_rpow (by linarith [P.ha_lo] : (-1 : ℝ) - P.a < -1)).integrableOn

/-- The tail integral defining `lam` is nonnegative (the integrand is a positive `rpow`). -/
theorem integral_jbr_rpow_Ioi_nonneg {d : ℕ} (P : LDParameters d) (t : ℝ) :
    0 ≤ ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) :=
  setIntegral_nonneg measurableSet_Ioi fun u _ => (Real.rpow_pos_of_pos (jbr_pos u) _).le

/-- The tail integral defining `lam` is *strictly* positive: the integrand is everywhere
positive and `Set.Ioi t` has infinite volume. This is what makes `lamInf < lam P t` strict at
every real `t`. -/
theorem integral_jbr_rpow_Ioi_pos {d : ℕ} (P : LDParameters d) (t : ℝ) :
    0 < ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_jbr_rpow_Ioi P t)).mpr ?_
  · exact Filter.Eventually.of_forall fun u => (Real.rpow_pos_of_pos (jbr_pos u) _).le
  · have hsupp : Function.support (fun u : ℝ => jbr u ^ (-1 - P.a)) = Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
      exact (Real.rpow_pos_of_pos (jbr_pos u) _).ne'
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- **`eq:P09-tailbound`.** `a · ∫_0^∞ ⟨u⟩^{-1-a} ≤ 1 + a`: `AnalysisBase`'s
`integral_one_add_sq_rpow_le` at `β = 1 + a > 1` gives `∫ ≤ 1 + 1/a`, and multiplying by `a > 0`
clears the `1/a`. This is the only quantitative input to `lam_zero_le`. -/
theorem mul_integral_jbr_rpow_Ioi_zero_le {d : ℕ} (P : LDParameters d) :
    P.a * ∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a) ≤ 1 + P.a := by
  have ha : 0 < P.a := P.ha_lo
  have hane : P.a ≠ 0 := ha.ne'
  have hβ : (1 : ℝ) < 1 + P.a := by linarith
  have hrw : (fun u : ℝ => jbr u ^ (-1 - P.a)) = fun u : ℝ => (1 + u ^ 2) ^ (-(1 + P.a) / 2) := by
    funext u
    rw [jbr_rpow_eq_one_add_sq_rpow]
    congr 1
    ring
  have hbd : (∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a)) ≤ 1 + 1 / P.a := by
    rw [hrw]
    have h := OneDimIntegralEstimates.integral_one_add_sq_rpow_le hβ
    have hden : (1 : ℝ) + P.a - 1 = P.a := by ring
    rw [hden] at h
    exact h
  calc P.a * ∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a)
      ≤ P.a * (1 + 1 / P.a) := mul_le_mul_of_nonneg_left hbd ha.le
    _ = 1 + P.a := by field_simp; ring

/-- **The Gevrey radius `λ†`** (`eq:P09-lamdagger`, the P09 Slice B redefinition; register entry
`DEC-10`).

`lam P t = λ_∞ + a·δ·∫_t^∞ ⟨u⟩^{-1-a} du`, the *derivative-first* radius: it is specified by
`λ̇†(t) = -a·δ·⟨t⟩^{-1-a}` (`hasDerivAt_lam`), which is a fundamental-theorem-of-calculus
statement about a continuous integrand rather than a chain rule through an `rpow`. That
derivative is what makes P08/P09's absorption hypothesis `(Λ)` true at `t = 0`
(`neg_deriv_lam_ge`, with `c_λ = a·δ`), which P01's closed form `λ_∞ + δ⟨t⟩^{-a}` cannot do. -/
noncomputable def lam {d : ℕ} (P : LDParameters d) (t : ℝ) : ℝ :=
  P.lamInf + P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a)

/-- The definitional unfolding of `lam`, so that consumers never have to `unfold`. -/
theorem lam_def {d : ℕ} (P : LDParameters d) (t : ℝ) :
    lam P t = P.lamInf + P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) := rfl

/-- **`eq:P09-lamdagger-sup`.** `λ†(0) - λ_∞ ≤ (1 + a)·δ`.

This *replaces* P01's equation `λ(0) = λ_∞ + δ`, which is false for the derivative-first radius
(the normalizing integral `a∫_0^∞⟨u⟩^{-1-a}` has no elementary closed form; its exact value is
`√π·Γ(1 + a/2)/Γ((1+a)/2)`). Every downstream consumer used the equation only in the `≤`
direction. -/
theorem lam_zero_le {d : ℕ} (P : LDParameters d) : lam P 0 - P.lamInf ≤ (1 + P.a) * P.delta := by
  have hkey := mul_integral_jbr_rpow_Ioi_zero_le P
  have hδ : 0 < P.delta := P.hdelta
  have hdiff : lam P 0 - P.lamInf
      = P.delta * (P.a * ∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a)) := by
    rw [lam_def]; ring
  calc lam P 0 - P.lamInf
      = P.delta * (P.a * ∫ u in Set.Ioi (0 : ℝ), jbr u ^ (-1 - P.a)) := hdiff
    _ ≤ P.delta * (1 + P.a) := mul_le_mul_of_nonneg_left hkey hδ.le
    _ = (1 + P.a) * P.delta := by ring

/-- `λ(0) < λ₁`, from the strengthened field `(1 + a)·δ < λ₁ - λ_∞` and the bound
`lam_zero_le`. The statement is P01's; only the proof changed with `DEC-10`. -/
theorem lam_zero_lt_lam1 {d : ℕ} (P : LDParameters d) : lam P 0 < P.lam1 := by
  have h := lam_zero_le P
  have := P.hdelta_top
  linarith

/-! ## The four sign facts the hierarchy supplies

`ass:P07-params` is the sub-list `0 < s ≤ 1`, `0 ≤ σ`, `0 < λ(t)` — every P07 statement is
proved from *these* rather than from `LDParameters`, per `rem:P07-unused-params`, and the four
lemmas below are the bridge a caller holding an `LDParameters` uses to discharge them. They are
pure field arithmetic: nothing here is specific to P07. -/

/-- `0 < s`, from `1/3 < s`. -/
theorem s_pos {d : ℕ} (P : LDParameters d) : 0 < P.s := by
  have := P.hs_lo
  linarith

/-- `s ≤ 1`, from `s < s_∗ ≤ 1`. -/
theorem s_le_one {d : ℕ} (P : LDParameters d) : P.s ≤ 1 :=
  (P.hs.trans_le P.hsstar).le

/-- `0 ≤ σ`, from `σ > b + d + 10`, `b > 6` and `d ≥ 1`. -/
theorem sigma_nonneg {d : ℕ} (P : LDParameters d) : 0 ≤ P.sigma := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  linarith [P.hsigma, P.hb]

/-- `0 < λ_∞`, from `0 < λ₂ < λ_∞`. -/
theorem lamInf_pos {d : ℕ} (P : LDParameters d) : 0 < P.lamInf :=
  lt_trans P.hlam2 P.hlam2inf

/-- `0 < λ(t)` for **every** real `t`: `λ† = λ_∞ + (a·δ)·(a nonnegative tail integral)` and
`λ_∞ > 0`. Unlike the upper bound `lam_le_lam_zero`, this needs no sign restriction on `t` —
the tail integral is nonnegative everywhere. -/
theorem lam_pos {d : ℕ} (P : LDParameters d) (t : ℝ) : 0 < lam P t := by
  have hterm : 0 ≤ P.a * P.delta * ∫ u in Set.Ioi t, jbr u ^ (-1 - P.a) :=
    mul_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (integral_jbr_rpow_Ioi_nonneg P t)
  have hinf := lamInf_pos P
  rw [lam_def]
  linarith

end LandauDamping
