/-
# Layer D, the shared base: constants, the drift split, and the pointwise majorant

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`), `sec:P12-remainder`, the parts
that the row bound (`Reaction/Remainder/Row.lean`) and the column bound
(`Reaction/Remainder/Col.lean`) genuinely share:

* the constants of `def:P12-remconst` that survive into a Lean statement — `β_* = c_*λ_∞/2`,
  `c₂ = c₁/(2√2)` with the P03 constant `c₁ = aδ/4`, `γ = θ₀c₂/2` and `c₄ = γ2^{-a/2}`;
* **`lem:P12-driftsplit`** (P12 item 21), the one place `λ_∞ > 0` is spent;
* `remPre`, the time-weight-times-gain factor of `eq:P12-rowbase`, and the pointwise majorant
  `RemK_le_remPre_mul` itself;
* the far-region form of the P03 time gap, `Δ ≥ c₂⟨τ⟩^{-a}` on `t ≥ max(2τ,1)`, from which both
  directions' far cases start (the row weakens it to `c₂⟨t⟩^{-a}`, the column keeps `⟨τ⟩^{-a}`);
* the two Gevrey lattice-tail sums, `∑_{ℓ≠0} e^{-β⟨k−ℓ⟩^s} ≤ S₁` and its `k`-sum twin, both
  obtained from the landed `Echo.echoLatConstD` by a shift, which is an injection of the nonzero
  modes into `ℤ^d` — the source's "reindexing `ℓ ↦ m = k−ℓ`, a bijection of `ℤ^d`, and enlarging
  the index set".

## Layer D is self-contained

`sec:P12-remainder` opens by saying so: it uses the bracket lemmas, the exp/poly integrals, the
Gevrey lattice tail, the drift window and the P03 time gap, and **nothing else** — no echo
geometry, no amplitude comparability, no resonant core. In particular `eq:P12-athreshold` is not
used beyond `a < s`, which is why every statement below and in the two sibling modules carries
`has : P.a < P.s` rather than the sharper Echo threshold. See `rem:P12-rem-ledger`.

## The constants are named, not computed

`def:P12-remconst`'s closed forms are reproduced here only where they are short and forced
(`β_*`, `c₂`, `γ`, `c₄`); the finiteness constants `S₁`, `W_*`, `M₁`, `C₅`, `M₂`, `M₃` are the
existential witnesses of the landed lemmas they come from, and the headline row/column constants
`A_R`, `B_R` are existential, as every constant in this packet is.
-/
import Mathlib
import AnalysisBase.FunctionSpaces.DriftWindowIntegral
import LandauDamping.Echo.ExponentAlgebra
import LandauDamping.Gevrey.Density.Reaction.Majorant
import LandauDamping.Gevrey.Nonlinear.Regions

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The constants of `def:P12-remconst` -/

/-- **`β_* = c_*λ_∞/2`** of `eq:P12-remconst`: the Gevrey rate that the drift split
(`lem:P12-driftsplit`) leaves on each of the two half-brackets. -/
noncomputable def betastar (P : LDParameters d) : ℝ := cstar P.s * P.lamInf / 2

theorem betastar_pos (P : LDParameters d) : 0 < betastar P := by
  have hc : 0 < cstar P.s := cstar_pos (s_pos P) (s_lt_one P)
  have hl : 0 < P.lamInf := lamInf_pos P
  rw [betastar]
  positivity

/-- **`c₂ = c₁/(2√2)`** of `eq:P12-remconst`, with `c₁ = aδ/4` the P03 time-gap constant of
`LandauDamping.lam_sub_ge_timegap_quarter`. -/
noncomputable def remC2 (P : LDParameters d) : ℝ := P.a * P.delta / 4 / (2 * Real.sqrt 2)

theorem remC2_pos (P : LDParameters d) : 0 < remC2 P := by
  have ha : 0 < P.a := P.ha_lo
  have hd : 0 < P.delta := P.hdelta
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [remC2]
  positivity

/-- **`γ = θ₀c₂/2`** of `eq:P12-remconst`: half the far-tail gain rate, the half that survives for
the `t`-integral of `eq:P12-tint`. -/
noncomputable def remGamma (P : LDParameters d) : ℝ := thetazero P.s * remC2 P / 2

theorem remGamma_pos (P : LDParameters d) : 0 < remGamma P := by
  have h1 : 0 < thetazero P.s := thetazero_pos P.s
  have h2 : 0 < remC2 P := remC2_pos P
  rw [remGamma]
  positivity

/-- **`c₄ = γ2^{-a/2}`** of `eq:P12-remconst`: the rate of the *far-time extraction*
`eq:P12-colgain`, the other half of the gain. -/
noncomputable def remC4 (P : LDParameters d) : ℝ := remGamma P * (2 : ℝ) ^ (-P.a / 2)

theorem remC4_pos (P : LDParameters d) : 0 < remC4 P := by
  have h1 : 0 < remGamma P := remGamma_pos P
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-P.a / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [remC4]
  positivity

/-! ## Item 21 — `lem:P12-driftsplit` -/

set_option linter.unusedVariables false in
/-- **`lem:P12-driftsplit` (`eq:P12-driftsplit`) — P12 item 21.**  For `0 ≤ τ`,

`e^{−c·λ(τ)·⟨k−ℓ, kt−ℓτ⟩^s} ≤ e^{−β_*|k−ℓ|^s}·e^{−β_*‖kt−ℓτ‖^s}`,  `β_* = cλ_∞/2`.

Two inputs and nothing else: `λ(τ) ≥ λ_∞ > 0` (`lamInf_lt_lam`, `lamInf_pos`) and the landed
half-bracket inequality `Echo.half_add_rpow_le_mixedBracket_rpow`, which is P06's `lem:subadd` and
the source's `lem:P12-bracket`(vi).

**This is the only place `λ_∞ > 0` is spent in Layer D** (`rem:P12-rem-ledger`): it is the
phase-mixing input, and it is why `λ` may not be allowed to decay to `0`.

The hypotheses `hs1 : s ≤ 1` and `hτ : 0 ≤ τ` are the source's — `lem:P12-bracket`(vi) is stated
for `s ≤ 1` and `lem:P12-driftsplit` for `0 ≤ τ ≤ t`.  The landed Lean bracket lemma needs only
`0 ≤ s`, and `lamInf_lt_lam` holds at every real `τ`, so neither is consumed here; they are kept so
that the statement is the source's statement. -/
theorem driftsplit (P : LDParameters d) {s c : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hs1 : s ≤ 1)
    {t tau : ℝ} (htau : 0 ≤ tau) (k l : LatticeVec d) :
    Real.exp (-(c * lam P tau)
        * mixedBracket (k - l) (t • latticeToEuclidean k - tau • latticeToEuclidean l) ^ s)
      ≤ Real.exp (-(c * P.lamInf / 2) * latticeNorm (k - l) ^ s)
        * Real.exp (-(c * P.lamInf / 2)
            * ‖t • latticeToEuclidean k - tau • latticeToEuclidean l‖ ^ s) := by
  set v : EuclideanSpace ℝ (Fin d) :=
    t • latticeToEuclidean k - tau • latticeToEuclidean l with hv
  have hlam : P.lamInf ≤ lam P tau := (lamInf_lt_lam P tau).le
  have hlinf : 0 < P.lamInf := lamInf_pos P
  have hB0 : 0 ≤ mixedBracket (k - l) v ^ s := Real.rpow_nonneg (mixedBracket_pos _ _).le s
  have hhalf : (1 / 2 : ℝ) * (latticeNorm (k - l) ^ s + ‖v‖ ^ s)
      ≤ mixedBracket (k - l) v ^ s :=
    Echo.half_add_rpow_le_mixedBracket_rpow hs0.le (k - l) v
  have h1 : c * P.lamInf / 2 * latticeNorm (k - l) ^ s + c * P.lamInf / 2 * ‖v‖ ^ s
      ≤ c * P.lamInf * mixedBracket (k - l) v ^ s := by
    calc c * P.lamInf / 2 * latticeNorm (k - l) ^ s + c * P.lamInf / 2 * ‖v‖ ^ s
        = c * P.lamInf * ((1 / 2 : ℝ) * (latticeNorm (k - l) ^ s + ‖v‖ ^ s)) := by ring
      _ ≤ c * P.lamInf * mixedBracket (k - l) v ^ s :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
  have h2 : c * P.lamInf * mixedBracket (k - l) v ^ s
      ≤ c * lam P tau * mixedBracket (k - l) v ^ s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam hc.le) hB0
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  linarith

/-! ## `eq:P12-rowbase` — the pointwise majorant -/

/-- The **time-weight-times-gain factor** of `eq:P12-rowbase`,

`remPre(t,τ,k) = (⟨t⟩^b/⟨τ⟩^b)·e^{−θ₀Δ(t,τ)⟨k,kt⟩^s}`.

This is exactly the quantity the source bounds by a constant on each of its time windows
(`eq:P12-rowtemplate`); naming it lets the three row cases and the two column ranges be stated as
bounds on one scalar function rather than on the whole kernel. -/
noncomputable def remPre (P : LDParameters d) (t tau : ℝ) (k : SchurTest.Lat d) : ℝ :=
  jbr t ^ P.b / jbr tau ^ P.b
    * Real.exp (-(thetazero P.s * (lam P tau - lam P t))
        * mixedBracket k.val (Echo.modeVel t k) ^ P.s)

theorem remPre_nonneg (P : LDParameters d) (t tau : ℝ) (k : SchurTest.Lat d) :
    0 ≤ remPre P t tau k := by
  have h1 : 0 ≤ jbr t ^ P.b := Real.rpow_nonneg (jbr_pos t).le _
  have h2 : 0 ≤ jbr tau ^ P.b := Real.rpow_nonneg (jbr_pos tau).le _
  rw [remPre]
  exact mul_nonneg (div_nonneg h1 h2) (Real.exp_pos _).le

/-- **`eq:P12-rowbase`.**  On the kernel's support `0 ≤ τ ≤ t`,

`Rem(t,τ,k,ℓ) ≤ remPre(t,τ,k)·|ℓ|^{-1}·e^{−β_*|k−ℓ|^s}·e^{−β_*‖kt−ℓτ‖^s}`,

i.e. `lem:P12-driftsplit` applied to the middle exponential of `eq:P12-Rem` and nothing else.  Both
the row and the column proof start here. -/
theorem RemK_le_remPre_mul (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (k l : SchurTest.Lat d) :
    RemK P P.s (cstar P.s) (thetazero P.s) t tau k l
      ≤ remPre P t tau k
        * ((latticeNorm l.val)⁻¹
          * (Real.exp (-(betastar P) * latticeNorm (k.val - l.val) ^ P.s)
            * Real.exp (-(betastar P) * ‖Echo.modeVel t k - Echo.modeVel tau l‖ ^ P.s))) := by
  have key : ∀ A B C D E : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D → C ≤ E →
      A * B * C * D ≤ A * D * (B * E) := by
    intro A B C D E hA hB hD hCE
    calc A * B * C * D = A * D * (B * C) := by ring
      _ ≤ A * D * (B * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCE hB) (mul_nonneg hA hD)
  have hsplit := driftsplit P (cstar_pos (s_pos P) (s_lt_one P)) (s_pos P) (s_le_one P) h0
    k.val l.val (t := t)
  have hA : 0 ≤ jbr t ^ P.b / jbr tau ^ P.b :=
    div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos tau).le _)
  have hB : 0 ≤ (latticeNorm l.val)⁻¹ := inv_nonneg.mpr (latticeNorm_nonneg _)
  rw [RemK, if_pos (⟨h0, hle⟩ : 0 ≤ tau ∧ tau ≤ t), remPre, betastar]
  simp only [Echo.modeVel]
  exact key _ _ _ _ _ hA hB (Real.exp_pos _).le hsplit

/-- Off the kernel's support the kernel is `0`; stated in the `ℝ≥0∞` shape both Schur masses
integrate. -/
theorem kernelE_RemK_eq_zero (P : LDParameters d) {t tau : ℝ} (h : ¬ (0 ≤ tau ∧ tau ≤ t))
    (k l : SchurTest.Lat d) :
    SchurTest.kernelE (RemK P P.s (cstar P.s) (thetazero P.s)) t tau k l = 0 := by
  change ENNReal.ofReal (RemK P P.s (cstar P.s) (thetazero P.s) t tau k l) = 0
  rw [RemK, if_neg h, ENNReal.ofReal_zero]

/-! ## Elementary `⟨·⟩` comparisons -/

/-- `⟨·⟩` is monotone on `[0,∞)`. -/
theorem jbr_le_jbr_of_le {tau t : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t) : jbr tau ≤ jbr t := by
  rw [jbr_real, jbr_real]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- `⟨t⟩ ≤ 2⟨τ⟩` on the resonant window `t ≤ 2τ` (`t ≥ 0`): the source's `⟨t⟩ ≤ ⟨2τ⟩ ≤ 2⟨τ⟩`.

The hypothesis is `0 ≤ t`, not `0 ≤ τ`: at `t < 0` the conclusion still holds but `t ≤ 2τ` alone
does not bound `t²`, and every use here has `0 ≤ τ ≤ t`. -/
theorem jbr_le_two_mul_jbr {t tau : ℝ} (h0 : 0 ≤ t) (hle : t ≤ 2 * tau) :
    jbr t ≤ 2 * jbr tau := by
  rw [jbr_real, jbr_real]
  have h4 : 2 * Real.sqrt (1 + tau ^ 2) = Real.sqrt (4 * (1 + tau ^ 2)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [h4]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- `⟨t⟩ ≤ √2` for `0 ≤ t ≤ 1`. -/
theorem jbr_le_sqrt_two {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : jbr t ≤ Real.sqrt 2 := by
  rw [jbr_real]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- `1 ≤ ⟨t⟩^b`, since `⟨t⟩ ≥ 1` and `b > 6 > 0`.  This is the source's `⟨τ⟩^{-b} ≤ 1`, used in
every one of the five time cases. -/
theorem one_le_jbr_rpow_b (P : LDParameters d) (t : ℝ) : 1 ≤ jbr t ^ P.b := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  calc (1 : ℝ) = (1 : ℝ) ^ P.b := (Real.one_rpow _).symm
    _ ≤ jbr t ^ P.b := Real.rpow_le_rpow zero_le_one (one_le_jbr t) hb0

/-- **`Δ ≥ 0`.**  The only use `sec:P12-remainder` makes of `λ` being nonincreasing
(`rem:P12-rem-ledger`); it is what makes the gain factor `≤ 1` on the two near windows. -/
theorem gain_nonneg (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t) :
    0 ≤ lam P tau - lam P t := by
  have h := antitoneOn_lam P (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (le_trans h0 hle)) hle
  linarith

/-- On the **near** region — `t ≤ 1` or `t ≤ 2τ` — the two windows of the source collapse to one
comparison, `⟨t⟩ ≤ 2⟨τ⟩`: for `t ≤ 2τ` it is `jbr_le_two_mul_jbr`, and for `t ≤ 1` it is
`⟨t⟩ ≤ √2 ≤ 2 ≤ 2⟨τ⟩`. -/
theorem jbr_le_two_mul_jbr_near {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (hnear : t ≤ 1 ∨ t ≤ 2 * tau) : jbr t ≤ 2 * jbr tau := by
  rcases hnear with h | h
  · have h1 : jbr t ≤ Real.sqrt 2 := jbr_le_sqrt_two (le_trans h0 hle) h
    have h2 : (1 : ℝ) ≤ jbr tau := one_le_jbr tau
    have h3 : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  · exact jbr_le_two_mul_jbr (le_trans h0 hle) h

/-- **The near-window bound on `remPre`, `remPre ≤ 2^b`.**  This one statement carries the first
two cases of `lem:P12-rem-row` (`0 ≤ t ≤ 1` with `2^{b/2}`, and `t > 1, τ ∈ [t/2,t]` with `2^b`)
and case (a)+(b) of `lem:P12-rem-col` (`t ∈ [τ,2τ]` and `2τ ≤ t ≤ 1`): in every one of them the
gain is discarded (`Δ ≥ 0`) and the time-weight ratio is bounded by `⟨t⟩ ≤ 2⟨τ⟩`.  The source's
`2^{b/2}` is weakened to `2^b` (`b > 0`), which costs nothing since every constant here is
existential. -/
theorem remPre_le_near (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (hnear : t ≤ 1 ∨ t ≤ 2 * tau) (k : SchurTest.Lat d) : remPre P t tau k ≤ 2 ^ P.b := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have hjt : 0 < jbr t := jbr_pos t
  have hjtau : 0 < jbr tau := jbr_pos tau
  have hden : (0 : ℝ) < jbr tau ^ P.b := Real.rpow_pos_of_pos hjtau _
  have hratio : jbr t ^ P.b / jbr tau ^ P.b ≤ 2 ^ P.b := by
    rw [div_le_iff₀ hden]
    calc jbr t ^ P.b ≤ (2 * jbr tau) ^ P.b :=
          Real.rpow_le_rpow hjt.le (jbr_le_two_mul_jbr_near h0 hle hnear) hb0
      _ = 2 ^ P.b * jbr tau ^ P.b := Real.mul_rpow (by norm_num) hjtau.le
  have hgain : Real.exp (-(thetazero P.s * (lam P tau - lam P t))
      * mixedBracket k.val (Echo.modeVel t k) ^ P.s) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have h1 : 0 ≤ lam P tau - lam P t := gain_nonneg P h0 hle
    have h2 : 0 ≤ mixedBracket k.val (Echo.modeVel t k) ^ P.s :=
      Real.rpow_nonneg (mixedBracket_pos _ _).le _
    have h3 : 0 < thetazero P.s := thetazero_pos P.s
    have h4 : 0 ≤ thetazero P.s * (lam P tau - lam P t)
        * mixedBracket k.val (Echo.modeVel t k) ^ P.s :=
      mul_nonneg (mul_nonneg h3.le h1) h2
    linarith
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
  rw [remPre]
  have hmul := mul_le_mul hratio hgain (Real.exp_pos _).le hpos
  linarith

/-! ## The far-region time gap -/

/-- **The P03 time gap in the far region.**  For `t ≥ 1` and `0 ≤ 2τ ≤ t`,

`Δ(t,τ) = λ(τ) − λ(t) ≥ c₂⟨τ⟩^{-a}`,   `c₂ = c₁/(2√2)`, `c₁ = aδ/4`.

This is the *column*'s form of the estimate (`lem:P12-rem-col`(c)): from
`LandauDamping.lam_sub_ge_timegap_quarter` with `t − τ ≥ t/2` and `⟨t⟩ ≤ √2 t`.  The *row*'s form
(`⟨t⟩^{-a}` in place of `⟨τ⟩^{-a}`, `lem:P12-rem-row`, third case) is strictly weaker and is
derived from this one by `⟨τ⟩ ≤ ⟨t⟩` — which is why the two far cases share a lemma even though
the source writes two different chains. -/
theorem timegap_far (P : LDParameters d) {t tau : ℝ} (ht : 1 ≤ t) (h0 : 0 ≤ tau)
    (h2 : 2 * tau ≤ t) : remC2 P * jbr tau ^ (-P.a) ≤ lam P tau - lam P t := by
  have hjt : 0 < jbr t := jbr_pos t
  have hjtau : 0 < jbr tau := jbr_pos tau
  have hpow : 0 < jbr tau ^ P.a := Real.rpow_pos_of_pos hjtau _
  have htaut : tau ≤ t := by linarith
  have hgap := lam_sub_ge_timegap_quarter P ht h0 htaut
  have hrewrite : ∀ A x u v : ℝ, 0 < u → 0 < v → A * x / (u * v) = A * (x / v) * u⁻¹ := by
    intro A x u v hu hv
    field_simp
  rw [hrewrite _ _ _ _ hpow hjt] at hgap
  -- `⟨t⟩ ≤ 2√2·(t − τ)`, from `t − τ ≥ t/2` and `⟨t⟩ ≤ √2·t`.
  have hkey : jbr t ≤ 2 * Real.sqrt 2 * (t - tau) := by
    have hst := Echo.jbr_le_sqrt_two_mul ht
    have hs2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hfrac : 1 / (2 * Real.sqrt 2) ≤ (t - tau) / jbr t := by
    have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ (by positivity) hjt]
    nlinarith
  have hAD : (0 : ℝ) ≤ P.a * P.delta / 4 := by
    have := P.ha_lo
    have := P.hdelta
    positivity
  have hstep : remC2 P ≤ P.a * P.delta / 4 * ((t - tau) / jbr t) := by
    have hmul := mul_le_mul_of_nonneg_left hfrac hAD
    calc remC2 P = P.a * P.delta / 4 * (1 / (2 * Real.sqrt 2)) := by rw [remC2]; ring
      _ ≤ P.a * P.delta / 4 * ((t - tau) / jbr t) := hmul
  rw [Real.rpow_neg hjtau.le]
  refine le_trans ?_ hgap
  exact mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hpow.le)

/-- The row's weakening of `timegap_far`: `Δ ≥ c₂⟨t⟩^{-a}` on the same region, by `⟨τ⟩ ≤ ⟨t⟩` and
`-a < 0`. -/
theorem timegap_far_of_t (P : LDParameters d) {t tau : ℝ} (ht : 1 ≤ t) (h0 : 0 ≤ tau)
    (h2 : 2 * tau ≤ t) : remC2 P * jbr t ^ (-P.a) ≤ lam P tau - lam P t := by
  refine le_trans ?_ (timegap_far P ht h0 h2)
  have hjt : 0 < jbr t := jbr_pos t
  have hjtau : 0 < jbr tau := jbr_pos tau
  have hmono : jbr tau ^ P.a ≤ jbr t ^ P.a :=
    Real.rpow_le_rpow hjtau.le (jbr_le_jbr_of_le h0 (by linarith)) P.ha_lo.le
  have hinv : jbr t ^ (-P.a) ≤ jbr tau ^ (-P.a) := by
    have hq : (0 : ℝ) < jbr t ^ P.a := Real.rpow_pos_of_pos hjt _
    have hp : (0 : ℝ) < jbr tau ^ P.a := Real.rpow_pos_of_pos hjtau _
    rw [Real.rpow_neg hjt.le, Real.rpow_neg hjtau.le, inv_le_inv₀ hq hp]
    exact hmono
  exact mul_le_mul_of_nonneg_left hinv (remC2_pos P).le

/-! ## The Gevrey lattice tail after a shift -/

/-- The shifted Gevrey lattice tail is summable over the **nonzero** modes: composing the landed
`Echo.summable_exp_neg_latMag_rpow` with any injection of `SchurTest.Lat d` into `ℤ^d`. -/
theorem summable_exp_neg_latticeNorm_comp {beta s : ℝ} (hbeta : 0 < beta) (hs0 : 0 < s)
    (hs1 : s ≤ 1) {φ : SchurTest.Lat d → LatticeVec d} (hφ : Function.Injective φ) :
    Summable (fun n : SchurTest.Lat d => Real.exp (-beta * latticeNorm (φ n) ^ s)) :=
  (Echo.summable_exp_neg_latMag_rpow (d := d) hbeta hs0 hs1).comp_injective hφ

/-- **`lem:P12-lattice` after the reindexing.**  `∑_{n≠0} e^{−β|φ(n)|^s} ≤ S(β)` for any injection
`φ` of the nonzero modes into `ℤ^d` — the source's "reindexing `ℓ ↦ m = k−ℓ`, a bijection of
`ℤ^d`, and enlarging the index set", stated once and instantiated at `ℓ ↦ k−ℓ` (row) and at
`k ↦ k−ℓ` (column). -/
theorem tsum_exp_neg_latticeNorm_comp_le {beta s : ℝ} (hbeta : 0 < beta) (hs0 : 0 < s)
    (hs1 : s ≤ 1) {φ : SchurTest.Lat d → LatticeVec d} (hφ : Function.Injective φ) :
    (∑' n : SchurTest.Lat d, Real.exp (-beta * latticeNorm (φ n) ^ s))
      ≤ Echo.echoLatConstD (d := d) beta s := by
  have hf := summable_exp_neg_latticeNorm_comp hbeta hs0 hs1 hφ
  have hg : Summable (fun m : LatticeVec d => Real.exp (-beta * Echo.latMag m ^ s)) :=
    Echo.summable_exp_neg_latMag_rpow (d := d) hbeta hs0 hs1
  simp only [Echo.echoLatConstD]
  exact Summable.tsum_le_tsum_of_inj φ hφ (fun c _ => (Real.exp_pos _).le)
    (fun n => le_rfl) hf hg

/-- `ℓ ↦ k − ℓ` is injective on the nonzero modes (the row's reindexing). -/
theorem injective_sub_right (k : LatticeVec d) :
    Function.Injective (fun l : SchurTest.Lat d => k - l.val) := by
  intro a b h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply] at hi
  omega

/-- `k ↦ k − ℓ` is injective on the nonzero modes (the column's reindexing). -/
theorem injective_sub_left (l : LatticeVec d) :
    Function.Injective (fun k : SchurTest.Lat d => k.val - l) := by
  intro a b h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  simp only [Pi.sub_apply] at hi
  omega

end LandauDamping.Density
