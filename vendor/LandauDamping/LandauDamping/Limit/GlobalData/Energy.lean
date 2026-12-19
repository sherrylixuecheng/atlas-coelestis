-- ⚠ **Import order is load-bearing**; see `Limit/GlobalData/EnergyDeriv.lean`'s header comment and
-- register entry `HYG-P22-import-order-continuousSMul`. `EnergyDeriv` is listed first because its
-- own first import is `LandauDamping.Limit.CauchyRepair.Energy`, which is what keeps
-- `HasDerivAt (f : ℝ → ℂ)` elaborating in the presence of
-- `AnalysisBase.FunctionSpaces.GevreyGaussianScalar`.
import LandauDamping.Limit.GlobalData.EnergyDeriv
import LandauDamping.Limit.GlobalData.Integrability
import LandauDamping.Limit.Existence.Duhamel
import LandauDamping.Gevrey.EnergyBootstrap.Multiplier

/-!
# P22 Layer D item D4 — `(E)`, the integrated energy inequality, at a constructed solution

`eq:P09-E` is `GlobalData09`'s field `energy`:

    𝖰(t) + 2∫₀ᵗ(−λ̇)𝖣  ≤  𝖰(0) + 2∫₀ᵗ G ,

and `MATH-P22-energy-inequality` prices it as the endgame's largest single item. This module proves
it at a `Limit.RegProfileSolution`, in two steps: the **energy identity**
(`Limit.enerSqFun_hasDerivAt_of_solution`), which differentiates `𝖰` under `∑_α∑'_k∫dη` at the
moving Gevrey radius, and the **integration** (`Limit.energy_inequality_of_solution`), which is the
landed `EnergyBootstrap.integrated_of_differential` on `[0,t]`.

## The identity, and where the dissipation comes from

`Limit.weightedCoeffSq_toReal_hasDerivAt_of_gevBound` (`Limit/GlobalData/EnergyDeriv.lean`) gives,
per multi-index and at Sobolev order `r`,

    d/ds 𝓜_{Ψ_{r,λ(s),s}}(a_α(s))
      = 2λ̇(s)·𝓜_{Ψ_{r+P.s/2,λ(s),s}}(a_α(s)) + 2·Re⟪Ψ_{r}a_α, Ψ_{r}∂_s a_α⟫ .

At `r = P.sigma + 1` the first summand's order is `P.sigma + 1 + P.s/2`, which **is**
`LandauDamping.dissD`'s order `P.sigma + P.s/2 + 1` — the same real number, and the identification
is a one-line `ring` rather than a convention. Summing over `|α| ≤ ⌊m⌋` turns the first summand into
`2λ̇(t)·𝖣(t)` and the second into `2·Re Σ_α⟪𝖡v^αf, 𝖡∂_t v^αf⟫`, which by
`Limit.RegProfileSolution.heqn` is the pairing against `Limit.regProfileRhs`.

## What the forcing slot is, and why it is a binder

`GlobalData09.G` is a **field** of that structure, not a pinned expression: the same `G` has to
serve `energy` and `forcingPre`, and `Limit.forcingPre_of_solution` (P21 Bβ9) proves the latter at
`G := Limit.forcingG P W b Bg A`. So the honest shape for `energy` is at an **abstract** `G` with
the one-line hypothesis

    hG : ∀ τ ≥ 0,  Re Σ_α ⟪𝖡v^αf(τ), 𝖡 R_ε[f⁰](τ, a(τ))_α⟫  ≤  G τ ,

which is exactly what the differential inequality needs and nothing more. At
`G := Limit.forcingG …` this is `−(Λ(τ) + 𝒩(τ)) ≤ |Λ(τ)| + |𝒩(τ)|`, the source's own step (iv).

⚠ **This is a real departure from the blueprint's printed route and it is disclosed here rather
than absorbed.** The blueprint's step (iii) proposed to *discharge* `hG` at `forcingG` by applying
`Limit.re_inner_symbolB_shear_eq_re_inner_comm` (P21 Bβ5) per multi-index. **Bβ5 does not apply at
`α ≠ 0`.** Its left-hand slot is `⟪𝖡g, 𝖡·shearDot t E (𝒟ₜg)⟫` — the *plain* shear of a single field
— whereas `eq:reg-profile`'s quadratic term at the `α`-th moment is
`Limit.regQuadMoment ε W t a α`, i.e.
`sepsMoment ε (fun β => shearDot t 𝓕_ε[a₀] (dtMoment t (sepsMoment ε a) β)) α`,
a Leibniz sum over `γ ≤ α` of *lower* moments carrying `Nonlinear.sepsDerivSymbol` factors. The two
coincide only at `α = 0` (`Limit.regQuadMoment_zero`), and reconciling them at `α ≠ 0` is precisely
the source's velocity-moment expansion `lem:P08-vSeps-norm` together with its `S_ε`-mismatch terms
`𝒮^{out}_α`, `𝒮^{in}_α` — which `Limit/Forcing/Assembly.lean`'s own `eq:P08-main` row records as
having **no counterpart on this carrier**. Register entry `MATH-P22-moment-cancellation` states the
gap and what would close it. Nothing here is weakened to hide it: `hG` is a named slot, its
consumers see it, and at `α`-range `{0}` (or at any solution whose field coefficient vanishes) it is
discharged outright.

## The two integrability slots

`hintD` and `hintG` are `GlobalData09.intD` and `GlobalData09.intG`, both delivered by item D3
(`Limit.integrable_of_solution_scalars`). `hintPair` is the third one the FTC needs and D3 does not
carry: the pairing `Re Σ_α⟪𝖡v^αf, 𝖡R_ε⟫` must be integrable on the window for
`intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` to represent `𝖰(t) − 𝖰(0)` as an
integral at all. It is of exactly the character of `GlobalData09`'s own six clauses and is taken as
a slot for the same reason item D3 took `hGmeas` (`DEC-P22-forcingG-time-measurability`): the
time-measurability of a `tsum` of Bochner integrals is not available at an arbitrary solution.

## Interval and regime

`Set.Ici (0 : ℝ)` for the conclusion; the identity is proved at every `t > 0`, where a two-sided
window `(t − min t 1, t + min t 1)` sits inside `(0, t+1)` and `RegProfileSolution.heqn` — which is
asserted only for `0 ≤ t` — is available on all of it. `t = 0` is reached by continuity, through
`EnergyBootstrap.integrated_of_differential`'s `ContinuousOn` slot, which item D3's
`Limit.continuousOn_enerSqFun_of_solution` supplies. The truncated multi-index range
`MultiIndex.multiIndexLeDeg d ⌊P.m⌋` is `RegProfileSolution.heqn`'s own (`GATE P20-B` branch (B-γ)).
Every `d`, every `ε`, every `W`.

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `ass:P09-E` / `eq:P09-E` (`:391–408`),
with `Λ` and `𝒩` as at `eq:P09-pairings`.

## Main declarations

* `enerSqFun_hasDerivAt_of_solution` — the energy identity `eq:P09-identity` at the solution.
* `energy_inequality_of_solution` — item D4, i.e. `GlobalData09.energy`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The energy identity -/

/-- **P22 item D4, step 1 — `eq:P09-identity` at a `Limit.RegProfileSolution`:**

    d/dt 𝖰(t) = 2λ̇(t)·𝖣(t) + 2·Re Σ_{|α| ≤ ⌊m⌋} ⟪𝖡v^αf(t), 𝖡 R_ε[f⁰](t, a(t))_α⟫ ,

at every `t > 0`.

`EnergyBootstrap.enerSqFun` is the finite sum over the truncated range of
`𝓜_{Ψ_{σ+1,λ(t),s}}(a_α(t))` (its `gevreyNormB` summands are `Real.sqrt`s of exactly that, and
`(√x)² = x` on the nonnegative `toReal`), so this is
`Limit.weightedCoeffSq_toReal_hasDerivAt_of_gevBound` at `r := P.sigma + 1`, summed with
`HasDerivAt.sum`. **The dissipation order is checked, not assumed**: the engine's first summand sits
at `r + P.s/2 = P.sigma + 1 + P.s/2`, and `LandauDamping.dissD` is at `P.sigma + P.s/2 + 1`; the two
are the same real number (`ring`), which is what makes `(E)`'s left-hand side the source's.

## The window, and why `t > 0`

`RegProfileSolution.heqn` is asserted only on `Set.Ici 0`, while Mathlib's dominated
differentiation needs the pointwise derivative on a **two-sided** neighbourhood. The window
`Set.Ioo (t − min t 1) (t + min t 1)` is contained in `Set.Ioo 0 (t + 1)` for every `t > 0`, so both
the equation and `hgev`'s window-uniform envelopes are available on all of it. The base point
`t = 0` is not covered and does not need to be: the integrated form reaches it by continuity.

## `hgev`

The **window-uniform** shape of Layers C and D (`DEC-P22-layerA-gevrey-constant-graded`): one
radius and one constant per compact forward window, bound outside the time quantifier, because
Layer A's Gevrey constant is `tau`-graded and no `tau`-uniform one is attainable. Here it carries a
**second conjunct**, the same envelope for the vector field `Limit.regProfileRhs`; that is what the
engine's majorant spends on the `Re(conj(a)·∂_t a)` factor, and
`Limit.gevBound_regProfileRhs` (`Limit/Existence/Gevrey/Terms.lean`) proves it from the solution's
*polynomial* envelope, so no Gevrey fixed point is introduced.

Interval and regime: every `t > 0`; every `d`, every `ε`, every `W`; the truncated range
`MultiIndex.multiIndexLeDeg d ⌊P.m⌋`.

Faithfulness: weaker: the source differentiates `𝖰` in one line; the Lean statement carries
`hgev`'s window-uniform Gevrey envelopes on the solution and on the vector field, which are what
make the interchange of `∂_t` with `∑_α∑'_k∫dη` legitimate on this carrier. -/
theorem enerSqFun_hasDerivAt_of_solution (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)
          ∧ GevBound lam' P.s G (regProfileRhs ε W S.f0 t (S.a t) α))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)))
      (2 * deriv (lam P) t * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
        + 2 * (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t α))
              (gevreyMul P t (P.sigma + 1) (regProfileRhs ε W S.f0 t (S.a t) α))).re) t := by
  classical
  obtain ⟨lam', G, hlam', hGb⟩ := hgev (t + 1)
  set rad : ℝ := min t 1 with hraddef
  have hrad : 0 < rad := lt_min ht one_pos
  have hradt : rad ≤ t := min_le_left _ _
  have hrad1 : rad ≤ 1 := min_le_right _ _
  have hwin : ∀ s ∈ Set.Ioo (t - rad) (t + rad), s ∈ Set.Icc (0 : ℝ) (t + 1) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hwin0 : ∀ s ∈ Set.Ioo (t - rad) (t + rad), (0 : ℝ) ≤ s := fun s hs => (hwin s hs).1
  have hlamle : ∀ s ∈ Set.Ioo (t - rad) (t + rad), lam P s ≤ lam P 0 :=
    fun s hs => lam_le_lam_zero P (hwin0 s hs)
  have hord : P.sigma + 1 + P.s / 2 = P.sigma + P.s / 2 + 1 := by ring
  -- the per-multi-index derivative
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P s) P.s)
          (mixedCoeffUncurry (S.a s α))).toReal)
        (2 * deriv (lam P) t
            * (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                (mixedCoeffUncurry (S.a t α))).toReal
          + 2 * (coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t α))
              (gevreyMul P t (P.sigma + 1) (regProfileRhs ε W S.f0 t (S.a t) α))).re) t := by
    intro α hα
    have hd : ∀ s ∈ Set.Ioo (t - rad) (t + rad), ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun σ => S.a σ α k η) (regProfileRhs ε W S.f0 s (S.a s) α k η) s := by
      intro s hs k η
      simpa only [regProfileRhs_apply] using S.heqn s (hwin0 s hs) α hα k η
    have hmain := weightedCoeffSq_toReal_hasDerivAt_of_gevBound P (P.sigma + 1)
      (h := fun s => S.a s α) (Fs := fun s => regProfileRhs ε W S.f0 s (S.a s) α)
      (mu := lam P 0) (lam' := lam') (G := G) hrad hlam' hlamle
      (fun s => S.hmeas s α)
      (fun s hs => (hGb s (hwin s hs) α hα).1) (fun s hs => (hGb s (hwin s hs) α hα).2) hd
    rwa [hord] at hmain
  -- sum over the truncated range
  have hsum := HasDerivAt.sum (u := multiIndexLeDeg d (Nat.floor P.m)) hterm
  -- the two shapes of `𝖰`
  have hrw : EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α))
      = fun s : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P s) P.s)
            (mixedCoeffUncurry (S.a s α))).toReal := by
    funext s
    rw [EnergyBootstrap.enerSqFun]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [gevreyNormB_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  -- the derivative value, reassembled
  have hval : (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        (2 * deriv (lam P) t
            * (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                (mixedCoeffUncurry (S.a t α))).toReal
          + 2 * (coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t α))
              (gevreyMul P t (P.sigma + 1) (regProfileRhs ε W S.f0 t (S.a t) α))).re))
      = 2 * deriv (lam P) t * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
        + 2 * (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            coeffPairing (gevreyMul P t (P.sigma + 1) (S.a t α))
              (gevreyMul P t (P.sigma + 1) (regProfileRhs ε W S.f0 t (S.a t) α))).re := by
    have hD : dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
        = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
              (mixedCoeffUncurry (S.a t α))).toReal := rfl
    rw [Finset.sum_add_distrib, hD, Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
  rw [hrw]
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Finset.sum_apply]

/-! ## Nonvacuity of the forcing slot -/

/-- **The forcing slot `hG` of item D4 is satisfiable, at `G = 0`.** Whenever `eq:reg-profile`'s
vector field vanishes at a time — which it does at the zero-mode witness
`Limit.regProfileSolution_of_zeroMode`, where `Limit.bareFieldCoeff_zero` and the equilibrium's
spatial homogeneity kill both `Limit.regBg` and `Limit.regQuadMoment` — the whole forcing pairing is
`0`, so `hG` holds with `G := 0` and item D4 is not a statement about an empty hypothesis set.

`Limit.coeffPairing` is `∑'_k ∫ conj(·)·(·)` and every integrand carries the vanishing second slot,
so no summability or integrability is needed.

Regime: every `d`, every `ε`, every `W`, every real `τ`. Faithfulness: exact (helper). -/
theorem re_pairing_regProfileRhs_eq_zero (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W) (τ : ℝ)
    (hz : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      regProfileRhs ε W S.f0 τ (S.a τ) α = fun _ _ => (0 : ℂ)) :
    (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P τ (P.sigma + 1) (S.a τ α))
          (gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α))).re = 0 := by
  have hterm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P τ (P.sigma + 1) (S.a τ α))
        (gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α)) = 0 := by
    intro α hα
    have hw : gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α)
        = fun _ _ => (0 : ℂ) := by
      funext k η
      rw [gevreyMul, weightMulCoeff_apply, hz α hα, mul_zero]
    rw [hw, coeffPairing_apply]
    simp
  rw [Finset.sum_congr rfl hterm]
  simp

/-! ## Item D4 — the integrated inequality -/

/-- **P22 item D4 — `(E)`, `eq:P09-E`, at a constructed `Limit.RegProfileSolution`:**

    𝖰(t) + 2∫₍₀,t₎(−λ̇)𝖣  ≤  𝖰(0) + 2∫₍₀,t₎ G ,   for every t ≥ 0 .

This is `LandauDamping.GlobalData09`'s field `energy`, character for character, at the pinned
`fcoeff := fun τ α => mixedCoeffUncurry (S.a τ α)` and at that structure's **own binder** `G`.

Route: `Limit.enerSqFun_hasDerivAt_of_solution` on `(0,t)`, then the landed
`EnergyBootstrap.integrated_of_differential`, whose differential inequality slot is discharged by
`hG` — the two dissipation terms `2λ̇𝖣` and `2(−λ̇)𝖣` cancelling exactly, which is the whole reason
the dissipation appears on the *left* of `(E)`.

## The four hypotheses about the solution, and what each is

* `hgev` — the window-uniform Gevrey envelope of Layers C/D, with the vector field's envelope as a
  second conjunct (`DEC-P22-layerA-gevrey-constant-graded`; the second conjunct is
  `Limit.gevBound_regProfileRhs`, derived from the solution's polynomial envelope).
* `hG` — **the forcing slot.** `Re Σ_α⟪𝖡v^αf, 𝖡R_ε⟫ ≤ G` on the forward half-line. At
  `G := Limit.forcingG P W b Bg S.a` this is the source's step (iv), `−(Λ+𝒩) ≤ |Λ|+|𝒩|`, **provided
  the pairing against `Limit.regQuadMoment` is recognized as `𝒩`** — which `lem:P08-drift`(ii) does
  at `α = 0` and which is open at `α ≠ 0` on this carrier (`MATH-P22-moment-cancellation`; see the
  module docstring, where the exact obstruction is spelled out). Keeping it a slot is what makes the
  gap visible instead of absorbed.
* `hintD`, `hintG` — `GlobalData09.intD` and `intG`, both proved by item D3
  (`Limit.integrable_of_solution_scalars`).
* `hintPair` — integrability of the pairing on each window. The FTC represents `𝖰(t) − 𝖰(0)` as
  `∫₀ᵗ 𝖰'`, and `𝖰'` is `2λ̇𝖣 + 2·(the pairing)`; without this the representation does not exist.
  Item D3 does not carry it, for the same reason it took `hGmeas` as a slot
  (`DEC-P22-forcingG-time-measurability`).

Interval and regime: `Set.Ici (0 : ℝ)`, the truncated range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`;
every `d`, every `ε`, every `W`. Nonvacuous: at the zero-mode solution of
`Limit.regProfileSolution_of_zeroMode` every hypothesis holds (`Limit.regBg`/`regQuadMoment` vanish,
so the pairing is `0` and `hG` holds at `G = 0`) and both sides are the constant `𝖰(0)`.

Faithfulness: weaker: the inequality is the source's own `eq:P09-E` (also an inequality), at the
source's own quantities `𝖰`, `𝖣` and `−λ̇`, and with `G` the structure's binder; what is added
relative to the source are `hgev`'s two window-uniform Gevrey envelopes — the licence for
interchanging `∂_t` with `∑_α∑'_k∫dη`, which the source performs without comment — together with
the integrability of the forcing pairing (`hintPair`), which the source's `ass:P09-M` also
hypothesizes for its own four integrands. -/
theorem energy_inequality_of_solution (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)
          ∧ GevBound lam' P.s G (regProfileRhs ε W S.f0 t (S.a t) α))
    (G : ℝ → ℝ)
    (hG : ∀ τ ∈ Set.Ici (0 : ℝ),
      (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          coeffPairing (gevreyMul P τ (P.sigma + 1) (S.a τ α))
            (gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α))).re ≤ G τ)
    (hintD : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ => (-deriv (lam P) τ)
        * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ) (Set.Ioc 0 T) volume)
    (hintPair : ∀ T : ℝ, 0 ≤ T →
      IntegrableOn (fun τ => (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          coeffPairing (gevreyMul P τ (P.sigma + 1) (S.a τ α))
            (gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α))).re)
        (Set.Ioc 0 T) volume)
    (hintG : ∀ T : ℝ, 0 ≤ T → IntegrableOn G (Set.Ioc 0 T) volume) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
          + 2 * (∫ τ in Set.Ioc 0 t, (-deriv (lam P) τ)
              * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ)
        ≤ EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) 0
          + 2 * ∫ τ in Set.Ioc 0 t, G τ := by
  classical
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := ht
  set fc : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ :=
    fun τ α => mixedCoeffUncurry (S.a τ α) with hfcdef
  set pair : ℝ → ℝ := fun τ => (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P τ (P.sigma + 1) (S.a τ α))
        (gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α))).re with hpairdef
  set Dw : ℝ → ℝ := fun τ => (-deriv (lam P) τ) * dissD P fc τ with hDwdef
  -- `hgev`'s first conjunct is what item D3's continuity statement consumes
  have hgev1 : ∀ T : ℝ, ∃ lam' G' : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G' (S.a t α) := by
    intro T
    obtain ⟨lam', G', hlam', hb⟩ := hgev T
    exact ⟨lam', G', hlam', fun s hs α hα => (hb s hs α hα).1⟩
  have hcont : ContinuousOn (EnergyBootstrap.enerSqFun P fc) (Set.Icc 0 t) :=
    (continuousOn_enerSqFun_of_solution P S hgev1).mono Set.Icc_subset_Ici_self
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      HasDerivWithinAt (EnergyBootstrap.enerSqFun P fc)
        (2 * deriv (lam P) x * dissD P fc x + 2 * pair x) (Set.Ioi x) x := by
    intro x hx
    exact (enerSqFun_hasDerivAt_of_solution P S hgev hx.1).hasDerivWithinAt
  have hQ' : IntegrableOn (fun x => 2 * deriv (lam P) x * dissD P fc x + 2 * pair x)
      (Set.Ioc 0 t) volume := by
    have h1 : IntegrableOn (fun x => (-2 : ℝ) * Dw x) (Set.Ioc 0 t) volume :=
      (hintD t ht0).const_mul (-2)
    have h2 : IntegrableOn (fun x => (2 : ℝ) * pair x) (Set.Ioc 0 t) volume :=
      (hintPair t ht0).const_mul 2
    refine (h1.add h2).congr_fun (fun x _ => ?_) measurableSet_Ioc
    simp only [Pi.add_apply, hDwdef]
    ring
  have hDnn : ∀ τ : ℝ, 0 ≤ Dw τ := by
    intro τ
    exact mul_nonneg (neg_nonneg.mpr (deriv_lam_nonpos' P τ)) (dissD_nonneg P fc τ)
  have hineq : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      (2 * deriv (lam P) x * dissD P fc x + 2 * pair x) + 2 * Dw x ≤ 2 * G x := by
    intro x hx
    have hgx : pair x ≤ G x := hG x (le_of_lt hx.1)
    rw [hDwdef]
    dsimp only
    nlinarith [hgx]
  have hmain := EnergyBootstrap.integrated_of_differential (T := t) ht0 hcont hderiv hQ'
    (hintD t ht0) (hintG t ht0) hDnn hineq
  exact hmain t ⟨ht0, le_rfl⟩

end

end Limit

end LandauDamping
