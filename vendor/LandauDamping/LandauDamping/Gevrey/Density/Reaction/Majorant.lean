/-
# The pointwise majorant for `T_HL` — P12 items 19 and 20

Layer C of the reaction packet, the *kernel* half. `eq:P12-majorant` bounds `T_HL` by a `w`-integral
of two Schur operators applied to the same profile `ϱ`: the reaction kernel `Echo.SchC` at rescaled
Gevrey radius, and — carrying the `O(‖w‖)` half of `eq:P12-prefactor` — the **remainder kernel**
defined here.

`eq:P12-Rem`:

    Rem(t,τ,k,ℓ) = (⟨t⟩^b/⟨τ⟩^b)·(1/|ℓ|)·e^{−cλ(τ)⟨M'⟩^s}·e^{−θ(λ(τ)−λ(t))⟨K⟩^s}   (0 ≤ τ ≤ t),

and `0` otherwise, with `⟨M'⟩ = ⟨k−ℓ, kt−ℓτ⟩` and `⟨K⟩ = ⟨k, kt⟩` of `eq:P12-KLM`.

It is `Echo.Sch`'s twin with the amplitude `|k·ℓ|/|ℓ|²·(t−τ)` replaced by `1/|ℓ|`, and — like
`Sch` — it is **independent of `w` and of `ε`**. That independence is what makes the `w`-integral of
`eq:P12-majorant` a scalar integral against two fixed operators rather than a family of them.

## The `0 ≤ τ` guard is built in

The guard is `0 ≤ τ ∧ τ ≤ t`, not the source's bare `τ ≤ t`. This is decision **D1-A** applied to
the remainder: `SchurTest.ColBound` quantifies over **all** real `τ`, and at `τ < 0` the causal
guard `τ ≤ t` is satisfied by every `t ≥ 0`, so a kernel truncated only causally has a genuinely
nonzero — and unbounded-in-`τ` — column mass. `Echo.SchC` repairs the reaction kernel the same way,
after the fact; here the guard is present from the definition, so no `SchC`-style wrapper layer is
needed and the column bound has a `τ < 0` branch by construction.

Every consumer (`SchurTest.rowSum`, `colSum`, `TKbarE`) integrates `τ` over `Set.Ici 0`, so the
extra guard changes nothing on the support and costs nothing.

## Item 20 — `lem:P12-majorant`

The headline of the packet's Layer C. `eq:P12-majorant` is proved here as a short assembly over
`Reaction/MajorantSteps.lean`, which carries the source's Steps 1–5; what is left in this file is

* `varrhoT`, the zero extension of `def:P12-profiles`'s `ϱ` to the Schur carrier `SchurTest.X d`;
* `reactionKer_eq`, the **Step 7 identification** of `Density.reactionKer` as
  `Sch^{θ₀}_{c_*} + ‖w‖·Rem` on `0 ≤ τ ≤ t` — which is where `lem:P12-rescale` is spent
  (`lam_scaleRadius` turns the rescaled decay rate `c_*/θ₀` back into `c_*` and the rescaled gain
  into `θ₀Δ`), so that the first kernel is *literally* P06's, not merely comparable to it;
* `THL_majorant_le` itself.

Steps 1–5 and the `dτ dw` interchange are `Reaction/MajorantSteps.lean`; Step 6 and the collected
factor `Density.reactionKer` it acts on are `Reaction/MajorantSummand.lean`.

The two-kernel shape is forced by `eq:P12-prefactor`: the amplitude splits as
`amp·(t−τ) + ‖w‖/|ℓ|`, the first summand is P06's and the second is `RemK`'s, and `‖w‖` is the only
`w`-dependence that survives Step 5. That affineness in `‖w‖` is what makes the `dτ dw` interchange
elementary (`lintegral_wsep_comm`) and is `rem:P12-majorant-structure`(a).
-/
import Mathlib
import LandauDamping.Echo.Rescale
import LandauDamping.Echo.SchurAssembly
import LandauDamping.Gevrey.Density.Reaction.MajorantSummand
import LandauDamping.Gevrey.Density.Reaction.Transfer
import LandauDamping.Volterra.Resolvent.Functional

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 19 — the remainder kernel -/

/-- **`eq:P12-Rem`, the remainder kernel.** In the `SchurTest` kernel shape
`ℝ → ℝ → Lat d → Lat d → ℝ`,

`Rem(t,τ,k,ℓ) = (⟨t⟩^b/⟨τ⟩^b)·|ℓ|⁻¹·e^{−cλ(τ)⟨k−ℓ, kt−ℓτ⟩^s}·e^{−θ(λ(τ)−λ(t))⟨k, kt⟩^s}`

on `0 ≤ τ ≤ t`, and `0` elsewhere.

The Gevrey exponent `s`, the decay rate `c` and the gain coefficient `θ` are explicit parameters
rather than `LDParameters` fields, exactly as in `Echo.Sch`: `eq:P12-majorant` instantiates them at
`(P.s, cstar P.s, thetazero P.s)`, and stating the kernel generically is what lets the row and
column bounds be proved once.

The `0 ≤ τ` half of the guard is **not** in the source's display; see the module header (decision
D1-A). The `τ ≤ t` half is `rem:P12-causal`. -/
noncomputable def RemK (P : LDParameters d) (s c theta : ℝ) :
    ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
  fun t tau k l =>
    if 0 ≤ tau ∧ tau ≤ t then
      (jbr t ^ P.b / jbr tau ^ P.b)
        * (latticeNorm l.val)⁻¹
        * Real.exp (-(c * lam P tau)
            * mixedBracket (k.val - l.val) (Echo.modeVel t k - Echo.modeVel tau l) ^ s)
        * Real.exp (-(theta * (lam P tau - lam P t))
            * mixedBracket k.val (Echo.modeVel t k) ^ s)
    else 0

/-- Nonnegativity (`hSch0` shape): on the support every factor is nonnegative — the time-weight
ratio, the inverse lattice norm, and the two exponentials — and the kernel is `0` off it. -/
theorem RemK_nonneg (P : LDParameters d) (s c theta : ℝ) (t tau : ℝ) (k l : SchurTest.Lat d) :
    0 ≤ RemK P s c theta t tau k l := by
  unfold RemK
  split_ifs with h
  · refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
    · exact div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos tau).le _)
    · exact inv_nonneg.mpr (latticeNorm_nonneg _)
    · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  · exact le_refl 0

/-- Joint measurability in the exact `SchurTest.lintegral_TKbarE_sq_le` `hK` shape.

`Echo.measurable_Sch`'s proof shape verbatim — continuous body on `ℝ × ℝ` at fixed modes,
`Measurable.ite` on the guard, `measurable_from_prod_countable_left` to peel the countable
`Lat d × Lat d` factor — with the guard set now the *intersection* of the causal half-space with
`{0 ≤ τ}`, as in `Echo.measurable_SchC`. -/
theorem measurable_RemK (P : LDParameters d) (s c theta : ℝ) :
    Measurable (fun p : SchurTest.X d × SchurTest.X d =>
      RemK P s c theta p.1.1 p.2.1 p.1.2 p.2.2) := by
  have inner : ∀ (k l : SchurTest.Lat d),
      Measurable (fun w : ℝ × ℝ => RemK P s c theta w.1 w.2 k l) := by
    intro k l
    have hjr : Continuous (fun w : ℝ × ℝ => jbr w.1 ^ P.b / jbr w.2 ^ P.b) := by
      refine Continuous.div
        ((Echo.continuous_jbr.comp continuous_fst).rpow_const (fun w => Or.inl (jbr_pos _).ne'))
        ((Echo.continuous_jbr.comp continuous_snd).rpow_const (fun w => Or.inl (jbr_pos _).ne'))
        (fun w => (Real.rpow_pos_of_pos (jbr_pos _) _).ne')
    have hvel1 : Continuous (fun w : ℝ × ℝ =>
        (Echo.modeVel w.1 k - Echo.modeVel w.2 l : EuclideanSpace ℝ (Fin d))) :=
      (Echo.continuous_modeVel k).comp continuous_fst |>.sub
        ((Echo.continuous_modeVel l).comp continuous_snd)
    have hvel2 : Continuous (fun w : ℝ × ℝ =>
        (Echo.modeVel w.1 k : EuclideanSpace ℝ (Fin d))) :=
      (Echo.continuous_modeVel k).comp continuous_fst
    have hmb1 : Continuous (fun w : ℝ × ℝ =>
        mixedBracket (k.val - l.val) (Echo.modeVel w.1 k - Echo.modeVel w.2 l) ^ s) :=
      ((Echo.continuous_mixedBracket_snd (k.val - l.val)).comp hvel1).rpow_const
        (fun w => Or.inl (mixedBracket_pos _ _).ne')
    have hmb2 : Continuous (fun w : ℝ × ℝ =>
        mixedBracket k.val (Echo.modeVel w.1 k) ^ s) :=
      ((Echo.continuous_mixedBracket_snd k.val).comp hvel2).rpow_const
        (fun w => Or.inl (mixedBracket_pos _ _).ne')
    have hexp1 : Continuous (fun w : ℝ × ℝ =>
        Real.exp (-(c * lam P w.2)
          * mixedBracket (k.val - l.val) (Echo.modeVel w.1 k - Echo.modeVel w.2 l) ^ s)) :=
      (((continuous_const.mul ((continuous_lam P).comp continuous_snd)).neg).mul hmb1).rexp
    have hexp2 : Continuous (fun w : ℝ × ℝ =>
        Real.exp (-(theta * (lam P w.2 - lam P w.1))
          * mixedBracket k.val (Echo.modeVel w.1 k) ^ s)) :=
      (((continuous_const.mul (((continuous_lam P).comp continuous_snd).sub
        ((continuous_lam P).comp continuous_fst))).neg).mul hmb2).rexp
    have hE : Continuous (fun w : ℝ × ℝ =>
        (jbr w.1 ^ P.b / jbr w.2 ^ P.b) * (latticeNorm l.val)⁻¹
          * Real.exp (-(c * lam P w.2)
              * mixedBracket (k.val - l.val) (Echo.modeVel w.1 k - Echo.modeVel w.2 l) ^ s)
          * Real.exp (-(theta * (lam P w.2 - lam P w.1))
              * mixedBracket k.val (Echo.modeVel w.1 k) ^ s)) :=
      ((hjr.mul continuous_const).mul hexp1).mul hexp2
    have hset : MeasurableSet {w : ℝ × ℝ | 0 ≤ w.2 ∧ w.2 ≤ w.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    simp only [RemK]
    exact Measurable.ite hset hE.measurable measurable_const
  have g_meas : Measurable (fun r : (ℝ × ℝ) × SchurTest.Lat d × SchurTest.Lat d =>
      RemK P s c theta r.1.1 r.1.2 r.2.1 r.2.2) := by
    apply measurable_from_prod_countable_left
    intro kl
    exact inner kl.1 kl.2
  have e_meas : Measurable (fun p : SchurTest.X d × SchurTest.X d =>
      (((p.1.1, p.2.1), (p.1.2, p.2.2)) : (ℝ × ℝ) × SchurTest.Lat d × SchurTest.Lat d)) := by
    fun_prop
  exact g_meas.comp e_meas

/-! ## Item 20 — the profile on the Schur carrier -/

/-- **The zero extension of `def:P12-profiles`'s `ϱ`.** `eq:P12-majorant`'s right-hand side applies
the two Schur operators to `ϱ` as a density on `SchurTest.X d = ℝ × kstar`, while `def:P12-profiles`
defines `ϱ(τ,ℓ)` for a time in the source's window `(0,T]`. This is the extension by `0`:

`ϱ_T(τ,ℓ) = 1_{(0,T]}(τ)·ϱ(τ,ℓ)`.

Extending by zero rather than restricting the measure is what lets `SchurTest.TKbarE`'s `Set.Ici 0`
integral be used verbatim — risk R10's `[0,∞)`-versus-`(0,∞)` seam, handled here by the density
rather than by the domain, exactly as `Volterra.Resolvent.wAbsTrunc` handles it for P10. -/
noncomputable def varrhoT (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (T : ℝ) :
    SchurTest.X d → ℝ≥0∞ :=
  fun p => Set.indicator (Set.Ioc (0 : ℝ) T) (fun tau => varrho P rho tau p.2.1) p.1

/-- On the source's window the extension is the profile itself. -/
theorem varrhoT_apply_of_mem (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) {T tau : ℝ}
    (htau : tau ∈ Set.Ioc (0 : ℝ) T) (l : SchurTest.Lat d) :
    varrhoT P rho T (tau, l) = varrho P rho tau l.1 :=
  Set.indicator_of_mem htau _

/-- Measurability of a single mode fiber of `ϱ_T` in the time variable.

`ϱ(τ,ℓ) = ofReal (⟨τ⟩^b·𝒜(τ;ℓ,ℓτ)·‖ρ̂(τ,ℓ)‖)` is `ENNReal.ofReal` of P10's landed weighted modulus
`Volterra.Resolvent.wAbs`, whose measurability is `measurable_wAbs` (the weight is continuous), and
the window is a measurable set. `hrho` is P11's landed hypothesis, in its narrowest form: measurable
in `τ` at each fixed mode, never jointly. -/
theorem measurable_varrhoT_fiber (P : LDParameters d) {rho : ℝ → LatticeVec d → ℂ} {T : ℝ}
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) (l : SchurTest.Lat d) :
    Measurable fun tau : ℝ => varrhoT P rho T (tau, l) := by
  have h : Measurable fun tau : ℝ => varrho P rho tau l.1 :=
    ENNReal.measurable_ofReal.comp (Volterra.Resolvent.measurable_wAbs P (hrho l.1))
  exact h.indicator measurableSet_Ioc

/-! ## Item 20, Step 7 — the kernel identification -/


/-- **Step 7 of `lem:P12-majorant` — the identification of the collected factor.** For `0 ≤ τ ≤ t`,

`reactionKer = Sch^{θ₀}_{c_*}(t,τ,k,ℓ) + ‖w‖·Rem(t,τ,k,ℓ)`,

where the first summand is the **landed P06 kernel** `Echo.SchC` run at the rescaled parameter
bundle `P^{θ₀}` of `lem:P12-rescale`(i) and decay rate `c_*/θ₀`.

This is `rem:P12-majorant-structure`(c): the reaction kernel is *literally* P06's, not merely
comparable to it. The mechanism is `lam_scaleRadius` (`λ^{θ₀} = θ₀λ`), which converts

* the rescaled decay `−(c_*/θ₀)·λ^{θ₀}(τ)` into `−c_*λ(τ)`, and
* the rescaled gain `λ^{θ₀}(t) − λ^{θ₀}(τ)` into `−θ₀Δ(t,τ)`,

while `b`, `s`, `σ` and `a` are untouched by the rescaling (`scaleRadius_b`, `scaleRadius_s`, …), so
the time weight and both brackets are unchanged. `θ₀ > 0` is what makes the first conversion
legal. -/
theorem reactionKer_eq (P : LDParameters d) {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t)
    (k l : SchurTest.Lat d) (w : EuclideanSpace ℝ (Fin d)) :
    reactionKer P t tau k.1 l.1 w
      = Echo.SchC (P.scaleRadius (thetazero_pos P.s) (thetazero_le_one (s_pos P).le))
            P.s (cstar P.s / thetazero P.s) t tau k l
        + ‖w‖ * RemK P P.s (cstar P.s) (thetazero P.s) t tau k l := by
  have hth0 : (0 : ℝ) < thetazero P.s := thetazero_pos P.s
  rw [Echo.SchC_eq_of_nonneg _ _ _ _ h0, Echo.Sch, if_pos hle, RemK,
    if_pos (⟨h0, hle⟩ : 0 ≤ tau ∧ tau ≤ t), reactionKer, amp_val_eq]
  simp only [scaleRadius_b, lam_scaleRadius, Echo.modeVel]
  rw [show -(cstar P.s / thetazero P.s * (thetazero P.s * lam P tau))
      = -(cstar P.s * lam P tau) by field_simp,
    show thetazero P.s * lam P t - thetazero P.s * lam P tau
      = -(thetazero P.s * (lam P tau - lam P t)) by ring]
  ring



/-! ## Item 20 — `lem:P12-majorant` -/

set_option linter.unusedVariables false in
/-- **`lem:P12-majorant` (`eq:P12-majorant`, `eq:P12-C1`) — P12 item 20.**

For `t ∈ (0,T]` and `k ≠ 0`, in `[0,∞]`,

`⟨t⟩^b𝒜(t;k,kt)·|T_HL(t,k)| ≤ C₁·Φ_∞·∫ Θ_ε(w)e^{μ_*⟨w⟩^s}⟨w⟩^σ
    [ (Sch^{θ₀}_{c_*} + ‖w‖·Rem)(t,·,k,·) applied to ϱ ] dw`,

with `C₁ = 2^{σ/2}(3/2)^σC_W'` written out (`eq:P12-C1`), `μ_* = (1+c_*+θ₀)λ̄` (`eq:P12-thz`), and
the bracket read as the sum of the two `SchurTest.TKbarE` majorant operators at the density `ϱ_T`.

**What this buys** (`rem:P12-majorant-structure`). (a) Both kernels are independent of `w` *and* of
`ε`: every `w`-dependence sits in the scalar prefactor `Θ_ε(w)e^{μ_*⟨w⟩^s}⟨w⟩^σ` and in the single
factor `‖w‖` multiplying `Rem`, which is what makes the `w`-integral factor out in P12 item 26.
(b) The distribution factor has left through the single scalar `Φ_∞`, so what remains is a scalar
kernel acting on `ϱ` alone. (c) The first kernel is *literally* P06's `Echo.SchC` at the rescaled
radius of `lem:P12-rescale`, by `reactionKer_eq`.

**Proof, the source's seven steps.** Step 1 `enorm_THL_le`; Steps 2–5 `majorant_core`; Step 6
`Density.prefactor_le`; Steps 3+6 are packaged per `ℓ` by `enorm_summand_HL_le`; the `ℓ`-sum
reassembles by `ENNReal.tsum_mul_left`/`ENNReal.tsum_add`; the substitution `ξ = kt − w` is
`Density.lintegral_sub_left_comp` (a translation-and-reflection of Lebesgue measure, unit Jacobian);
the `dτ dw` interchange is `lintegral_wsep_comm`; and the `τ`-window `(0,t]` is enlarged to
`SchurTest.TKbarE`'s `[0,∞)` at the end, which is legitimate because `ϱ_T` vanishes off `(0,T]` and
both kernels vanish off `0 ≤ τ ≤ t` (risk R10's endpoint seam).

**Hypotheses.** `hW` is correction C6 (`|Ŵ(ℓ)| ≤ C_W'|ℓ|^{-2}`), `hr` is the genericity of the outer
regularizer (correction C2), and `hrho` is the one measurability the interchange needs — in `τ`
alone, at each fixed mode. `hd`, `hq`, `hathr`, `heps1` and P11's regularity bundle
`hvel/hreg/hL2/hfin/hbddE` are the standing hypotheses of `ass:P12-standing`; they are carried for
uniformity with P12 items 26–27, which consume this theorem together with `Phiinfty_le_Ener` and the
two Schur operator bounds, and are inert in this proof (`linter.unusedVariables` is switched off for
this declaration alone, as for `Density.THL`). -/
theorem THL_majorant_le (P : LDParameters d) (hd : 0 < d) (hq : d < 2 * Nat.floor P.m)
    (hathr : P.a < (3 * P.s - 1) / 2) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {C_W' : ℝ} (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (A : ℝ → (Fin d → ℕ) → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l ^ 2 * ‖W l‖ ≤ C_W')
    (hr : ∀ (k' : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)), ‖r k' xi‖ ≤ 1) {T : ℝ}
    (hvel : ∀ tau ∈ Set.Icc (0 : ℝ) T, FieldTrace.IsVelocityMomentFamily (A tau))
    (hreg : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k' : LatticeVec d,
      FieldTrace.S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k'
            (FieldTrace.xToEuclidean ζ) : ℝ) : ℂ)
          * A tau 0 k' (FieldTrace.xToEuclidean ζ)))
    (hL2 : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k' : LatticeVec d),
      ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m), Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k' ξ * ‖A tau α k' ξ‖) ^ 2))
    (hfin : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (FieldTrace.mixedCoeffUncurry (A tau α)) ≠ ⊤)
    (hbddE : BddAbove ((fun t' => ∑ α ∈ MultiIndex.multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t' (FieldTrace.mixedCoeffUncurry (A t' α))) '' Set.Icc 0 T))
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) {k : LatticeVec d} (hk : k ≠ 0) :
    ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
        * ‖THL P eps W rho (fun tau => A tau 0) r t k‖ₑ
      ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W')
          * Phiinfty P A T
          * ∫⁻ w : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (FieldTrace.thetaepsHeat eps w
                  * Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0 * jbr w ^ P.s)
                  * jbr w ^ P.sigma)
                * (SchurTest.TKbarE (Echo.SchC (P.scaleRadius (thetazero_pos P.s)
                        (thetazero_le_one (s_pos P).le)) P.s (cstar P.s / thetazero P.s))
                      (varrhoT P rho T) (t, ⟨k, hk⟩)
                    + ENNReal.ofReal ‖w‖
                        * SchurTest.TKbarE (RemK P P.s (cstar P.s) (thetazero P.s))
                            (varrhoT P rho T) (t, ⟨k, hk⟩)) := by
  classical
  obtain ⟨ht0, htT⟩ := ht
  set c : ℝ≥0∞ := ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k) with hc
  have hcne : c ≠ ⊤ := by rw [hc]; exact ENNReal.ofReal_ne_top
  set kk : SchurTest.Lat d := ⟨k, hk⟩ with hkk
  set KS : ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
    Echo.SchC (P.scaleRadius (thetazero_pos P.s) (thetazero_le_one (s_pos P).le))
      P.s (cstar P.s / thetazero P.s) with hKS
  set KR : ℝ → ℝ → SchurTest.Lat d → SchurTest.Lat d → ℝ :=
    RemK P P.s (cstar P.s) (thetazero P.s) with hKR
  set G : SchurTest.X d → ℝ≥0∞ := varrhoT P rho T with hG
  set C1 : ℝ≥0∞ := ENNReal.ofReal (2 ^ (P.sigma / 2) * (3 / 2 : ℝ) ^ P.sigma * C_W') with hC1
  set Wb : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (FieldTrace.thetaepsHeat eps w
      * Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0 * jbr w ^ P.s)
      * jbr w ^ P.sigma) with hWb
  set Sf : ℝ → ℝ≥0∞ := fun tau =>
    ∑' l : SchurTest.Lat d, SchurTest.kernelE KS t tau kk l * G (tau, l) with hSf
  set Rf : ℝ → ℝ≥0∞ := fun tau =>
    ∑' l : SchurTest.Lat d, SchurTest.kernelE KR t tau kk l * G (tau, l) with hRf
  -- measurability, all in `τ` alone
  have hGmeas : ∀ l : SchurTest.Lat d, Measurable fun tau : ℝ => G (tau, l) := fun l => by
    rw [hG]; exact measurable_varrhoT_fiber P hrho l
  have hKSmeas : ∀ l : SchurTest.Lat d,
      Measurable fun tau : ℝ => SchurTest.kernelE KS t tau kk l * G (tau, l) := by
    intro l
    refine Measurable.mul (ENNReal.measurable_ofReal.comp ?_) (hGmeas l)
    rw [hKS]
    exact (Echo.measurable_SchC _ _ _).comp
      (by fun_prop :
        Measurable fun tau : ℝ => (((t, kk), (tau, l)) : SchurTest.X d × SchurTest.X d))
  have hKRmeas : ∀ l : SchurTest.Lat d,
      Measurable fun tau : ℝ => SchurTest.kernelE KR t tau kk l * G (tau, l) := by
    intro l
    refine Measurable.mul (ENNReal.measurable_ofReal.comp ?_) (hGmeas l)
    rw [hKR]
    exact (measurable_RemK _ _ _ _).comp
      (by fun_prop :
        Measurable fun tau : ℝ => (((t, kk), (tau, l)) : SchurTest.X d × SchurTest.X d))
  have hSfmeas : Measurable Sf := by
    rw [hSf]; exact Measurable.tsum hKSmeas
  have hRfmeas : Measurable Rf := by
    rw [hRf]; exact Measurable.tsum hKRmeas
  have hWbmeas : Measurable Wb := by rw [hWb]; exact measurable_wblockHL P eps
  -- the `τ`-window is enlarged to `SchurTest.TKbarE`'s half-line (risk R10's endpoint seam)
  have hTKS : (∫⁻ tau in Set.Ioc (0 : ℝ) t, Sf tau) ≤ SchurTest.TKbarE KS G (t, kk) := by
    rw [SchurTest.TKbarE, ← lintegral_tsum fun l => (hKSmeas l).aemeasurable]
    exact lintegral_mono_set fun x hx => Set.mem_Ici.mpr hx.1.le
  have hTKR : (∫⁻ tau in Set.Ioc (0 : ℝ) t, Rf tau) ≤ SchurTest.TKbarE KR G (t, kk) := by
    rw [SchurTest.TKbarE, ← lintegral_tsum fun l => (hKRmeas l).aemeasurable]
    exact lintegral_mono_set fun x hx => Set.mem_Ici.mpr hx.1.le
  -- the pointwise bound on the `(τ,ξ)`-integrand, after the `ℓ`-sum is reassembled
  have hpt : ∀ tau : ℝ, tau ∈ Set.Ioc (0 : ℝ) t → ∀ xi : EuclideanSpace ℝ (Fin d),
      c * (ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * A tau 0 (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ)
        ≤ C1 * Phiinfty P A T * Wb (t • latticeToEuclidean k - xi)
            * (Sf tau + ENNReal.ofReal ‖t • latticeToEuclidean k - xi‖ * Rf tau) := by
    intro tau htau xi
    have h0 : (0 : ℝ) ≤ tau := htau.1.le
    have hle : tau ≤ t := htau.2
    have htauT : tau ∈ Set.Ioc (0 : ℝ) T := ⟨htau.1, htau.2.trans htT⟩
    have htauI : tau ∈ Set.Icc (0 : ℝ) T := ⟨h0, htau.2.trans htT⟩
    have hEw0 : (0 : ℝ) ≤ Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
        * jbr (t • latticeToEuclidean k - xi) ^ P.s)
        * jbr (t • latticeToEuclidean k - xi) ^ P.sigma :=
      mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (jbr_pos (t • latticeToEuclidean k - xi)).le _)
    have hWbval : Wb (t • latticeToEuclidean k - xi)
        = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
          * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma) := by
      simp only [hWb]
      rw [← ENNReal.ofReal_mul (FieldTrace.thetaepsHeat_nonneg heps0 _)]
      congr 1
      ring
    -- move `c` onto each summand, bound it, then reassemble the two kernels
    have hstep : ∀ l : {l : LatticeVec d // l ≠ 0},
        c * ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
              * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                  (fieldSymbol W (rho tau) l.1)
              * ((FieldTrace.sepsSymbol eps (k - l.1)
                  (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
              * A tau 0 (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
          ≤ C1 * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma) * Phiinfty P A T
            * (SchurTest.kernelE KS t tau kk l * G (tau, l)
                + ENNReal.ofReal ‖t • latticeToEuclidean k - xi‖
                    * (SchurTest.kernelE KR t tau kk l * G (tau, l))) := by
      intro l
      have hbase := enorm_summand_HL_le P W rho hW (fun tau' => A tau' 0) eps h0 hle k l xi
      refine le_trans hbase ?_
      -- `Φ^♯ ≤ Φ_∞`, then Step 7's identification of the collected factor
      have hPhi := Phisharp_le_Phiinfty P A htauI (k - l.1)
      have hker := reactionKer_eq P h0 hle kk l (t • latticeToEuclidean k - xi)
      have hKS0 : (0 : ℝ) ≤ KS t tau kk l := by
        rw [hKS]; exact Echo.SchC_nonneg _ _ _ _ _ _ _
      have hKR0 : (0 : ℝ) ≤ KR t tau kk l := by
        rw [hKR]; exact RemK_nonneg _ _ _ _ _ _ _ _
      have hGval : G (tau, l) = varrho P rho tau l.1 := by
        rw [hG]; exact varrhoT_apply_of_mem P rho htauT l
      have hsplit : ENNReal.ofReal (reactionKer P t tau k l.1
            (t • latticeToEuclidean k - xi))
          = SchurTest.kernelE KS t tau kk l
            + ENNReal.ofReal ‖t • latticeToEuclidean k - xi‖ * SchurTest.kernelE KR t tau kk l := by
        rw [show reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi)
            = KS t tau kk l + ‖t • latticeToEuclidean k - xi‖ * KR t tau kk l from hker,
          ENNReal.ofReal_add hKS0 (mul_nonneg (norm_nonneg _) hKR0),
          ENNReal.ofReal_mul (norm_nonneg _)]
        rfl
      calc C1
              * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                  * jbr (t • latticeToEuclidean k - xi) ^ P.s)
                * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
              * ENNReal.ofReal (reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi))
              * (varrho P rho tau l.1 * Phisharp P (fun t' => A t' 0) tau (k - l.1))
          ≤ C1
              * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                  * jbr (t • latticeToEuclidean k - xi) ^ P.s)
                * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
              * ENNReal.ofReal (reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi))
              * (varrho P rho tau l.1 * Phiinfty P A T) := by gcongr
        _ = C1
              * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                  * jbr (t • latticeToEuclidean k - xi) ^ P.s)
                * jbr (t • latticeToEuclidean k - xi) ^ P.sigma) * Phiinfty P A T
              * (ENNReal.ofReal (reactionKer P t tau k l.1 (t • latticeToEuclidean k - xi))
                  * varrho P rho tau l.1) := by ring
        _ = _ := by rw [hsplit, ← hGval]; ring
    calc c * (ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * A tau 0 (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ)
        = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                c * ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * A tau 0 (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ := by
          rw [ENNReal.tsum_mul_left]; ring
      _ ≤ ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : SchurTest.Lat d,
                (C1 * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                      * jbr (t • latticeToEuclidean k - xi) ^ P.s)
                    * jbr (t • latticeToEuclidean k - xi) ^ P.sigma) * Phiinfty P A T
                  * (SchurTest.kernelE KS t tau kk l * G (tau, l)
                      + ENNReal.ofReal ‖t • latticeToEuclidean k - xi‖
                          * (SchurTest.kernelE KR t tau kk l * G (tau, l)))) :=
          mul_le_mul_right (ENNReal.tsum_le_tsum hstep) _
      _ = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * (C1 * ENNReal.ofReal (Real.exp ((1 + cstar P.s + thetazero P.s) * lam P 0
                    * jbr (t • latticeToEuclidean k - xi) ^ P.s)
                  * jbr (t • latticeToEuclidean k - xi) ^ P.sigma) * Phiinfty P A T
                * (Sf tau + ENNReal.ofReal ‖t • latticeToEuclidean k - xi‖ * Rf tau)) := by
          simp only [hSf, hRf]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ = _ := by rw [hWbval]; ring
  -- assemble
  have hPhiw : Measurable fun w : EuclideanSpace ℝ (Fin d) => C1 * Phiinfty P A T * Wb w :=
    measurable_const.mul hWbmeas
  calc c * ‖THL P eps W rho (fun tau => A tau 0) r t k‖ₑ
      ≤ c * ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * A tau 0 (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ :=
        mul_le_mul_right (enorm_THL_le P heps0 W rho (fun tau => A tau 0) r hr t k) _
    _ = ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          c * (ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * A tau 0 (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ) := by
        rw [← lintegral_const_mul' _ _ hcne]
        exact lintegral_congr fun tau => (lintegral_const_mul' _ _ hcne).symm
    _ ≤ ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          (C1 * Phiinfty P A T * Wb (t • latticeToEuclidean k - xi))
            * (Sf tau + ENNReal.ofReal ‖t • latticeToEuclidean k - xi‖ * Rf tau) := by
        refine setLIntegral_mono' measurableSet_Ioc fun tau htau => ?_
        exact lintegral_mono fun xi => hpt tau htau xi
    _ = ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ w : EuclideanSpace ℝ (Fin d),
          (C1 * Phiinfty P A T * Wb w) * (Sf tau + ENNReal.ofReal ‖w‖ * Rf tau) := by
        refine lintegral_congr fun tau => ?_
        exact lintegral_sub_left_comp (t • latticeToEuclidean k)
          (hPhiw.mul (measurable_const.add
            ((ENNReal.measurable_ofReal.comp measurable_norm).mul measurable_const)))
    _ = ∫⁻ w : EuclideanSpace ℝ (Fin d), (C1 * Phiinfty P A T * Wb w)
          * ((∫⁻ tau in Set.Ioc (0 : ℝ) t, Sf tau)
              + ENNReal.ofReal ‖w‖ * ∫⁻ tau in Set.Ioc (0 : ℝ) t, Rf tau) :=
        lintegral_wsep_comm t _ hPhiw Sf Rf hSfmeas hRfmeas
    _ ≤ ∫⁻ w : EuclideanSpace ℝ (Fin d), (C1 * Phiinfty P A T * Wb w)
          * (SchurTest.TKbarE KS G (t, kk)
              + ENNReal.ofReal ‖w‖ * SchurTest.TKbarE KR G (t, kk)) := by
        refine lintegral_mono fun w => ?_
        gcongr
    _ = ∫⁻ w : EuclideanSpace ℝ (Fin d), (C1 * Phiinfty P A T)
          * (Wb w * (SchurTest.TKbarE KS G (t, kk)
              + ENNReal.ofReal ‖w‖ * SchurTest.TKbarE KR G (t, kk))) :=
        lintegral_congr fun w => by ring
    _ = C1 * Phiinfty P A T * ∫⁻ w : EuclideanSpace ℝ (Fin d), Wb w
          * (SchurTest.TKbarE KS G (t, kk)
              + ENNReal.ofReal ‖w‖ * SchurTest.TKbarE KR G (t, kk)) :=
        lintegral_const_mul _ (hWbmeas.mul (measurable_const.add
          ((ENNReal.measurable_ofReal.comp measurable_norm).mul measurable_const)))

end LandauDamping.Density
