import Mathlib
import LandauDamping.Parameters

/-!
# Rescaling the Gevrey radius (`lem:P12-rescale`)

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`, `lem:P12-rescale` and
`rem:P12-rescale-lean`).

The pointwise majorant of P12's Layer C does not produce the reaction kernel `Echo.Sch` at the
packet's own Gevrey radius `λ`: it produces one whose *gain* exponent carries an extra factor
`θ₀ = (2/3)^s ∈ (0, 1]`.  The repair is to run the landed P06 machine at the rescaled radius
`λ^θ = θ · λ`.

In Lean `λ` is not a free function — it is
`lam P t = P.lamInf + P.a · P.delta · ∫_t^∞ ⟨u⟩^(-1-P.a) du`,
determined by the `LDParameters` bundle `P`.  So `eq:P12-rescale` is a **construction on
`LDParameters`** (`rem:P12-rescale-lean`): scale the three radius fields `lam2`, `lamInf`, `delta`
by `θ` and copy everything else.  The alternative — generalizing `Echo.Sch` over an abstract
nonincreasing `λ` — would touch the 261 landed declarations of `LandauDamping/Echo/` and is refused
by the source itself.

**`a` and `s` are copied unchanged.**  That is the whole point of the construction: the four landed
Echo Schur bounds carry the threshold hypothesis `ha' : P.a < (3 * s - 1) / 2`, which mentions only
`P.a`, so it survives the rescaling verbatim (source flag F2).

This is the repo's **first `LDParameters` construction**; every other module consumes an abstract
`P`.  The five nontrivial fields are the order relations among `lam2`, `lamInf`, `lam1` and `delta`
(`lem:P12-rescale`(i)); the remaining nine hypotheses are literally `P`'s own, because their
statements do not mention a rescaled field.

## Main declarations

* `LandauDamping.LDParameters.scaleRadius` — the rescaled bundle `P^θ` (`lem:P12-rescale`(i)).
* `LandauDamping.lam_scaleRadius` — `lam P^θ t = θ · lam P t` (`rem:P12-rescale-lean`).
* the projection lemmas `scaleRadius_s`, `scaleRadius_a`, `scaleRadius_b`, `scaleRadius_sigma`,
  `scaleRadius_lam1`, `scaleRadius_lamInf`, `scaleRadius_delta`, `scaleRadius_lam2`.

## What is *not* here

`lem:P12-rescale`(iii), the identity `Sch_{c/θ, λ^θ} = ⟨t⟩^b/⟨τ⟩^b · amp · (t-τ) ·
e^{-cλ(τ)⟨M'⟩^s} · e^{-θΔ⟨K⟩^s}`, is not stated: with `lam_scaleRadius` in hand it is a `ring`
rewrite inside whichever consumer needs it, and stating it separately would fix the spelling of the
two brackets in a module that has no business knowing them.
-/

namespace LandauDamping

variable {d : ℕ}

/-- **`lem:P12-rescale`(i) — the rescaled parameter bundle `P^θ`.**

For `θ ∈ (0, 1]`, `P.scaleRadius hθ0 hθ1` is `P` with the three radius fields scaled,
`λ₂ ↦ θλ₂`, `λ_∞ ↦ θλ_∞`, `δ ↦ θδ`, and every other field — in particular `s`, `a`, `b`, `σ`, `m`
and `λ₁` — copied unchanged.  Its Gevrey radius is `θ · lam P` (`lam_scaleRadius`).

The five order fields that change statement are discharged as in the source proof:
`0 < θλ₂` and `θλ₂ < θλ_∞` are `θ > 0` applied to `0 < λ₂ < λ_∞`; `θλ_∞ ≤ λ_∞ < λ₁` and
`(1+a)θδ ≤ (1+a)δ < λ₁ - λ_∞ ≤ λ₁ - θλ_∞` both use `θ ≤ 1` together with the positivity of `λ_∞`
resp. `δ`. (`hdelta_top` carries the `(1+a)` factor since P09 Slice B; `a` is not rescaled, so the
factor is the same on both sides and the discharge is unchanged in shape.) -/
noncomputable def LDParameters.scaleRadius (P : LDParameters d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : LDParameters d :=
  { P with
    lam2 := θ * P.lam2
    lamInf := θ * P.lamInf
    delta := θ * P.delta
    hlam2 := mul_pos hθ0 P.hlam2
    hlam2inf := mul_lt_mul_of_pos_left P.hlam2inf hθ0
    hlaminf1 := by
      have hinf : 0 < P.lamInf := lamInf_pos P
      have hle : θ * P.lamInf ≤ P.lamInf := by nlinarith
      exact lt_of_le_of_lt hle P.hlaminf1
    hdelta := mul_pos hθ0 P.hdelta
    hdelta_top := by
      have hinf : 0 < P.lamInf := lamInf_pos P
      have hdel : 0 < P.delta := P.hdelta
      have ha1 : (0 : ℝ) < 1 + P.a := by linarith [P.ha_lo]
      have hdle : θ * P.delta ≤ P.delta := by nlinarith
      have hile : θ * P.lamInf ≤ P.lamInf := by nlinarith
      have htop : (1 + P.a) * P.delta < P.lam1 - P.lamInf := P.hdelta_top
      have hstep : (1 + P.a) * (θ * P.delta) ≤ (1 + P.a) * P.delta :=
        mul_le_mul_of_nonneg_left hdle ha1.le
      linarith }

/-! ### Projections

The rescaling touches exactly three fields.  Every other projection is definitionally `P`'s own;
the eight that P12's downstream items actually read are recorded as `simp` lemmas so that a
consumer never has to unfold `scaleRadius`. -/

/-- `s` is not rescaled. -/
@[simp] theorem scaleRadius_s (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).s = P.s := rfl

/-- `a` is not rescaled — this is what makes the landed Echo threshold `P.a < (3s-1)/2` survive. -/
@[simp] theorem scaleRadius_a (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).a = P.a := rfl

/-- `b` is not rescaled. -/
@[simp] theorem scaleRadius_b (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).b = P.b := rfl

/-- `σ` is not rescaled. -/
@[simp] theorem scaleRadius_sigma (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).sigma = P.sigma := rfl

/-- `λ₁` is not rescaled. -/
@[simp] theorem scaleRadius_lam1 (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).lam1 = P.lam1 := rfl

/-- `λ_∞ ↦ θλ_∞`. -/
@[simp] theorem scaleRadius_lamInf (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).lamInf = θ * P.lamInf := rfl

/-- `δ ↦ θδ`. -/
@[simp] theorem scaleRadius_delta (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).delta = θ * P.delta := rfl

/-- `λ₂ ↦ θλ₂`. -/
@[simp] theorem scaleRadius_lam2 (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (P.scaleRadius hθ0 hθ1).lam2 = θ * P.lam2 := rfl

/-- **`rem:P12-rescale-lean` — the one rewriting lemma.**  The Gevrey radius of the rescaled
bundle is `θ` times the original one, at *every* real time `t`:
`λ^θ(t) = θλ_∞ + a·(θδ)·∫_t^∞⟨u⟩^{-1-a} = θ(λ_∞ + aδ∫_t^∞⟨u⟩^{-1-a}) = θλ(t)`.

Both the exponent `a` and the bracket `⟨t⟩` are untouched by `scaleRadius`, so after
`scaleRadius_a` the two tail integrals are the *same* term and the identity is a `ring` step,
exactly as `rem:P12-rescale-lean` predicts.  (This survived P09 Slice B's redefinition of `lam`
unchanged, for that reason: `θ` multiplies only `λ_∞` and `δ`, both of which sit outside the
integral.)  This is the only lemma a consumer of the rescaling needs: it turns the rescaled
kernel's decay rate `c/θ` into `c` and its gain `λ^θ(t) - λ^θ(τ)` into `θ(λ(t) - λ(τ))`. -/
@[simp] theorem lam_scaleRadius (P : LDParameters d) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (t : ℝ) :
    lam (P.scaleRadius hθ0 hθ1) t = θ * lam P t := by
  simp only [lam_def, scaleRadius_lamInf, scaleRadius_delta, scaleRadius_a]
  ring

end LandauDamping
