import LandauDamping.Limit.Forcing.Pairing
import LandauDamping.Limit.Smoothing.Term
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import LandauDamping.Gevrey.Dissipation
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.MixedHomogeneity

/-!
# P22 moment-cancellation Layer A — `lem:P08-vSeps-norm` at the Gevrey weight

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §3, items A1–A9. **Not** the P22
`GlobalData` packet, whose "Layer A" is `Limit/GlobalData/Solution.lean`.)

`lem:P08-vSeps-norm` prices the outer smoothing of a velocity moment,

    ‖M B (v^α S_ε f)‖ ≤ Γ_m · Σ_{|β| ≤ ⌊m⌋₊} ‖M B (v^β f)‖ ,

for a multiplier `M` with nonnegative symbol. `Limit/Smoothing/Term.lean` proved the same
combinatorics against the *unweighted* Sobolev norm `sobolevNormQ`; this module runs it against the
**Gevrey-weighted** carrier `gevreyMul P t r`, which is the carrier `EnergyBootstrap.enerFun`,
`EnergyBootstrap.enerSqFun` and `LandauDamping.dissD` are built on, and which is therefore the one
`eq:P08-main` needs at the true nonlinearity.

## The chain, in order

1. `ennMixedL2_const_mul`, `ennMixedL2_gevreyMul_mul_le` — two atoms of the `ℓ²_kL²_η` norm in
   `[0,∞]`: a finite constant factors out, and a bounded outer multiplier costs its bound. Neither
   mentions Landau damping (register entry `PROM-P22-mixedL2-atoms`). The third atom the chain
   needs, the `Finset` triangle inequality, is **already landed** as
   `Limit.ennMixedL2_finsetSum_le` (`Limit/CauchyRepair/VectorProduct.lean`) and is quoted, not
   restated.
2. `ennMixedL2_gevreyMul_sepsMomentTerm_le` — one summand of the moment Leibniz expansion, priced
   at `C(α,γ)·Σ^{(|γ|)}` and **`ε`-free**, off
   `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`. This is
   `Limit.sobolevNormQ_sepsMomentTerm_le`'s `hdom` block at the Gevrey weight.
3. `ennMixedL2_gevreyMul_sepsMoment_le` — the sum, with the `Γ_m` collapse and the `γ ↦ α − γ`
   re-indexing of `Finset.Iic α`. This is `lem:P08-vSeps-norm` in `[0,∞]`.
4. `ennMixedL2_gevreyMul_ne_top`, `toReal_ennMixedL2_gevreyMul`,
   `weightedCoeffSq_gevreyMul_sepsMoment_ne_top` — the descent to `ℝ`, which is where the
   finiteness of the data family is spent.
5. `sqrt_weightedCoeffSq_sepsMoment_le` and its two named instances `gevreyNormB_sepsMoment_le`
   (`M = 1`, order `σ+1`) and `dissNormB_sepsMoment_le` (`M = ⟨∇⟩^{s/2}`, order `σ + s/2 + 1`).
6. `enerSqFun_sepsMoment_le`, `dissD_sepsMoment_le` — the two quadratic functionals, at
   `N_m²Γ_m²`. The second `N_m` on each is `𝖤(t)² ≤ N_m·𝖰(t)`, i.e.
   `sq_sum_le_card_mul_sum_sq` on `multiIndexLeDeg d ⌊m⌋₊`, whose cardinality **is**
   `Nonlinear.Nm d ⌊m⌋₊`.

## Interval and regime

Every `d`, every `ε > 0`, every real base time `t`, and — for items 1–5 — every real Sobolev order
`r`. The multi-index is confined to `multiIndexLeDeg d ⌊P.m⌋₊` exactly where the `Γ_m` collapse
needs `|α| ≤ ⌊m⌋₊`; nothing here restricts `P` further. The estimates are `ε`-free: `0 < ε` is
spent only inside the landed symbol bound, never in a constant.

The `ℝ`-valued items (5, 6) additionally require the *data* family to have finite weighted square
at the order in question. That is not an extra hypothesis in disguise: it is the finiteness
`gevreyNormB` needs in order to be a norm rather than an `ENNReal.toReal` junk value, and every
consumer of `EnergyBootstrap.enerFun` carries it already.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `lem:P08-vSeps-norm`
(`eq:P08-vSeps-norm`) and the `𝖣₁` half `eq:P08-D1`; Step 5 of `thm:P08-main`'s proof for the two
quadratic functionals. Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §3, items
A1–A9.

## Disclosed deviations from the blueprint

* **Item A2 is not restated.** The blueprint asks for a `Finset` triangle inequality for
  `ennMixedL2`; `Limit.ennMixedL2_finsetSum_le` already exists in
  `Limit/CauchyRepair/VectorProduct.lean`, in the `ℝ≥0∞`-family form with `AEMeasurable`
  hypotheses, and is in this module's import cone. It is used as-is; the `‖·‖ₑ` shape the blueprint
  wrote it in is reached by one `enorm_sum_le` inside item A4. `PROM-P22-mixedL2-atoms` therefore
  covers `ennMixedL2_const_mul` and `ennMixedL2_gevreyMul_mul_le` only.
* Two auxiliaries the blueprint's item list does not name are stated: `ennMixedL2_const_mul`
  (homogeneity of `ennMixedL2` under a finite constant — the blueprint lists it as a dependency of
  A1, but only `ennL2_const_mul` and `ennFiberL2_const_mul` exist in `AnalysisBase`) and
  `toReal_ennMixedL2_gevreyMul` (the `[0,∞] → ℝ` descent used by A6 and A7 alike).
* A6 and A7 are both instances of one general-order workhorse
  `sqrt_weightedCoeffSq_sepsMoment_le`, rather than two copies of one script.
* `Limit.aestronglyMeasurable_gevreyMul` and `Limit.aemeasurable_enorm_gevreyMul` were **moved**
  from `Limit/Forcing/Assembly.lean` to `Limit/Forcing/Pairing.lean` (names and statements
  unchanged) so that this module can consume them without importing the P21 assembly.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item A1 (and its missing dependency) — the `ℓ²_kL²_η` norm under a bounded multiplier -/

/-- **Homogeneity of `ennMixedL2` under a finite constant.** `AnalysisBase` has
`CylinderFourier.ennL2_const_mul` and `CylinderFourier.ennFiberL2_const_mul`, but not the mixed
form; a genuinely constant multiplier needs no measurability side condition, because
`MeasureTheory.lintegral_const_mul'` has none.

Carries no Landau-damping content — promotion candidate, register entry
`PROM-P22-mixedL2-atoms`. -/
theorem ennMixedL2_const_mul {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (F : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ennMixedL2 (fun k η => r * F k η) = r * ennMixedL2 F := by
  exact CylinderFourier.ennMixedL2_const_mul_of_ne_top hr F

/-- **A bounded outer multiplier costs exactly its bound**, on the Gevrey-weighted carrier and in
`[0,∞]`:

    ‖W_r·(μ·c)‖_{ℓ²_kL²_η} ≤ K·‖W_r·c‖_{ℓ²_kL²_η}   whenever  ‖μ(k,η)‖ ≤ K .

The `[0,∞]` analogue of `Limit.sobolevNormQ_symbol_mul_le` at a Gevrey weight and order gain `0`.
Total: no measurability, and both sides may be `⊤`.

Regime: every `P`, `t`, real order `r`, and every `K ≥ 0` (the sign hypothesis is carried to match
the blueprint's signature; `hμ` already forces it whenever `d > 0`).

Faithfulness: exact (helper). Promotion candidate, register entry `PROM-P22-mixedL2-atoms`. -/
theorem ennMixedL2_gevreyMul_mul_le (P : LDParameters d) (t r K : ℝ) (_hK : 0 ≤ K)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (hμ : ∀ k η, ‖μ k η‖ ≤ K)
    (c : MixedCoeffField d d) :
    ennMixedL2 (fun k η => ‖gevreyMul P t r (fun k' η' => μ k' η' * c k' η') k η‖ₑ)
      ≤ ENNReal.ofReal K * ennMixedL2 (fun k η => ‖gevreyMul P t r c k η‖ₑ) := by
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t r (fun k' η' => μ k' η' * c k' η') k η‖ₑ
        ≤ ENNReal.ofReal K * ‖gevreyMul P t r c k η‖ₑ := by
    intro k η
    have hμe : ‖μ k η‖ₑ ≤ ENNReal.ofReal K := by
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hμ k η)
    calc ‖gevreyMul P t r (fun k' η' => μ k' η' * c k' η') k η‖ₑ
        = ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s k η) * (‖μ k η‖ₑ * ‖c k η‖ₑ) := by
          rw [enorm_gevreyMul, enorm_mul]
      _ ≤ ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s k η)
            * (ENNReal.ofReal K * ‖c k η‖ₑ) := by
          gcongr
      _ = ENNReal.ofReal K
            * (ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s k η) * ‖c k η‖ₑ) := by ring
      _ = ENNReal.ofReal K * ‖gevreyMul P t r c k η‖ₑ := by rw [enorm_gevreyMul]
  calc ennMixedL2 (fun k η => ‖gevreyMul P t r (fun k' η' => μ k' η' * c k' η') k η‖ₑ)
      ≤ ennMixedL2 (fun k η => ENNReal.ofReal K * ‖gevreyMul P t r c k η‖ₑ) :=
        ennMixedL2_mono hpt
    _ = ENNReal.ofReal K * ennMixedL2 (fun k η => ‖gevreyMul P t r c k η‖ₑ) :=
        ennMixedL2_const_mul ENNReal.ofReal_ne_top _

/-! ## Item A3 — one summand of the moment Leibniz expansion -/

/-- **The multiplier price of one summand, at the Gevrey weight.**

    ‖W_r·C(α,γ)(−i)^{|γ|}(∂_η^γσ_ε)c‖_{ℓ²_kL²_η}
      ≤ C(α,γ)·Σ^{(|γ|)}·‖W_r·c‖_{ℓ²_kL²_η} .

`Limit.sobolevNormQ_sepsMomentTerm_le` transported from `sobolevNormQ` to the Gevrey-weighted
`ℓ²_kL²_η` norm in `[0,∞]`: the same `hdom` block, now consumed by
`ennMixedL2_gevreyMul_mul_le` instead of by `Limit.sobolevNormQ_symbol_mul_le`.

**The constant is `ε`-free** — `Σ^{(|γ|)} = GaussianSymbol.SigmaConst d |γ|` takes no `ε`
argument, and `0 < ε` is spent only inside the landed symbol bound.

Regime: every `ε > 0`, every real order `r`, every `(α, γ)`, every `d`, every `t`.

Faithfulness: exact — this is `eq:P08-sigma-deriv` consumed at the Gevrey weight. -/
theorem ennMixedL2_gevreyMul_sepsMomentTerm_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (t r : ℝ) (α γ : Fin d → ℕ) (c : MixedCoeffField d d) :
    ennMixedL2 (fun k η => ‖gevreyMul P t r (sepsMomentTerm ε α γ c) k η‖ₑ)
      ≤ ENNReal.ofReal (((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, γ j))
          * ennMixedL2 (fun k η => ‖gevreyMul P t r c k η‖ₑ) := by
  have hK : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
      * GaussianSymbol.SigmaConst d (∑ j, γ j) :=
    mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)‖
        ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, γ j) := by
    intro k η
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      Nonlinear.sepsDerivSymbol_apply]
    exact mul_le_mul_of_nonneg_left
      (GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one γ hε k η)
      (Nat.cast_nonneg _)
  have hterm : sepsMomentTerm ε α γ c
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          (((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
            * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)) * c k η := rfl
  rw [hterm]
  exact ennMixedL2_gevreyMul_mul_le P t r _ hK
    (fun k η => ((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
      * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)) hdom c

/-! ## Item A4 — `lem:P08-vSeps-norm` in `[0,∞]` -/

/-- **`eq:P08-vSeps-norm` on the Gevrey-weighted coefficient carrier, in `[0,∞]`:**

    ‖W_r·(v^α S_ε b)‖_{ℓ²_kL²_η} ≤ Γ_m · Σ_{|β| ≤ ⌊m⌋₊} ‖W_r·b_β‖_{ℓ²_kL²_η} .

Four steps: `Limit.sepsMoment_eq_finsetSum_term` (`rfl`) turns the moment into its `Finset.Iic α`
expansion; `Limit.ennMixedL2_finsetSum_le` is the triangle inequality over it;
`ennMixedL2_gevreyMul_sepsMomentTerm_le` prices each summand at `C(α,γ)Σ^{(|γ|)}`, which
`Limit.multiChoose_mul_SigmaConst_le_GammaConst` collapses to `Γ_m`; and the data index is
re-indexed `γ ↦ α − γ`.

⚠ **The re-indexing is the one place truncated `ℕ` subtraction can bite.** On `Finset.Iic α` the
map `γ ↦ α − γ` is an involution — `Nat.sub_sub_self` needs `γ j ≤ α j`, which is exactly
membership — so the source's *"each `γ − β` occurs once"* is a `Finset.sum_nbij'` with the map as
its own inverse, and `Finset.Iic α ⊆ multiIndexLeDeg d ⌊m⌋₊` because `|β| ≤ |α| ≤ ⌊m⌋₊`.

Regime: every `ε > 0`, every real order `r`, every `t`, every `α` with `|α| ≤ ⌊P.m⌋₊`.

Faithfulness: exact. -/
theorem ennMixedL2_gevreyMul_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (t r : ℝ) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k η => ‖gevreyMul P t r (sepsMoment ε b α) k η‖ₑ)
      ≤ ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
          * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
              ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) := by
  classical
  have hg : ∀ (w : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      gevreyMul P t r w k η
        = ((sobolevGevreyWeight r (lam P t) P.s k η : ℝ) : ℂ) * w k η := fun _ _ _ => rfl
  have hmeas : ∀ γ : Fin d → ℕ, ∀ k : LatticeVec d,
      AEStronglyMeasurable (gevreyMul P t r (sepsMomentTerm ε α γ (b (α - γ))) k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun γ k =>
    aestronglyMeasurable_gevreyMul P t r _ k
      (aestronglyMeasurable_sepsMomentTerm_fibre ε α γ (b (α - γ)) k (hb (α - γ) k))
  have hsum : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      gevreyMul P t r (sepsMoment ε b α) k η
        = ∑ γ ∈ Finset.Iic α, gevreyMul P t r (sepsMomentTerm ε α γ (b (α - γ))) k η := by
    intro k η
    simp only [hg]
    rw [sepsMoment_eq_finsetSum_term, Finset.mul_sum]
  have hsubset : Finset.Iic α ⊆ multiIndexLeDeg d (Nat.floor P.m) := by
    intro β hβ
    rw [Finset.mem_Iic] at hβ
    exact mem_multiIndexLeDeg.mpr
      (le_trans (Finset.sum_le_sum fun j _ => hβ j) (mem_multiIndexLeDeg.mp hα))
  have hreindex : ∑ γ ∈ Finset.Iic α,
        ennMixedL2 (fun k η => ‖gevreyMul P t r (b (α - γ)) k η‖ₑ)
      = ∑ β ∈ Finset.Iic α, ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) := by
    refine Finset.sum_nbij' (fun γ => α - γ) (fun β => α - β) ?_ ?_ ?_ ?_ ?_
    · intro γ _
      rw [Finset.mem_Iic]
      intro j
      exact Nat.sub_le _ _
    · intro β _
      rw [Finset.mem_Iic]
      intro j
      exact Nat.sub_le _ _
    · intro γ hγ
      rw [Finset.mem_Iic] at hγ
      funext j
      exact Nat.sub_sub_self (hγ j)
    · intro β hβ
      rw [Finset.mem_Iic] at hβ
      funext j
      exact Nat.sub_sub_self (hβ j)
    · intro γ _
      rfl
  calc ennMixedL2 (fun k η => ‖gevreyMul P t r (sepsMoment ε b α) k η‖ₑ)
      = ennMixedL2 (fun k η =>
          ‖∑ γ ∈ Finset.Iic α, gevreyMul P t r (sepsMomentTerm ε α γ (b (α - γ))) k η‖ₑ) := by
        refine congrArg ennMixedL2 ?_
        funext k η
        rw [hsum]
    _ ≤ ennMixedL2 (fun k η =>
          ∑ γ ∈ Finset.Iic α, ‖gevreyMul P t r (sepsMomentTerm ε α γ (b (α - γ))) k η‖ₑ) :=
        ennMixedL2_mono fun k η => enorm_sum_le _ _
    _ ≤ ∑ γ ∈ Finset.Iic α,
          ennMixedL2 (fun k η => ‖gevreyMul P t r (sepsMomentTerm ε α γ (b (α - γ))) k η‖ₑ) :=
        ennMixedL2_finsetSum_le _ _ fun γ _ k => (hmeas γ k).enorm
    _ ≤ ∑ γ ∈ Finset.Iic α, ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
          * ennMixedL2 (fun k η => ‖gevreyMul P t r (b (α - γ)) k η‖ₑ) := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        refine le_trans (ennMixedL2_gevreyMul_sepsMomentTerm_le P hε t r α γ (b (α - γ))) ?_
        gcongr
        exact multiChoose_mul_SigmaConst_le_GammaConst (mem_multiIndexLeDeg.mp hα) hγ
    _ = ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
          * ∑ γ ∈ Finset.Iic α,
              ennMixedL2 (fun k η => ‖gevreyMul P t r (b (α - γ)) k η‖ₑ) := by
        rw [Finset.mul_sum]
    _ = ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
          * ∑ β ∈ Finset.Iic α,
              ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) := by
        rw [hreindex]
    _ ≤ ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
          * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
              ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) := by
        -- `gcongr` reduces to `Finset.Iic α ⊆ multiIndexLeDeg d ⌊P.m⌋₊` and closes it with
        -- `hsubset` from the context.
        gcongr

/-! ## The descent to `ℝ` -/

/-- The weighted mixed norm is finite whenever the weighted square is: one direction of
`Limit.ennMixedL2_gevreyMul_sq`, used to move a `≠ ⊤` hypothesis across the bridge. -/
theorem ennMixedL2_gevreyMul_ne_top (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry w) ≠ ⊤) :
    ennMixedL2 (fun k η => ‖gevreyMul P t r w k η‖ₑ) ≠ ⊤ := by
  intro h
  apply hfin
  rw [← ennMixedL2_gevreyMul_sq, h]
  simp

/-- **The `[0,∞] → ℝ` descent of the weighted mixed norm.** `‖W_r w‖_{ℓ²_kL²_η}` is
`√((weightedCoeffSq …).toReal)` — i.e. `gevreyNormB` at `r = σ + 1`, and `𝖣₁`'s summand-root at
`r = σ + s/2 + 1`.

Unconditional: at an infinite weighted square both sides are `0`, because `ENNReal.toReal ⊤ = 0`
and `Real.sqrt 0 = 0`. -/
theorem toReal_ennMixedL2_gevreyMul (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d) :
    (ennMixedL2 (fun k η => ‖gevreyMul P t r w k η‖ₑ)).toReal
      = Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s)
            (mixedCoeffUncurry w)).toReal := by
  have hsq : (ennMixedL2 (fun k η => ‖gevreyMul P t r w k η‖ₑ)).toReal ^ 2
      = (weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry w)).toReal := by
    rw [← ennMixedL2_gevreyMul_sq]
    exact (ENNReal.toReal_pow _ 2).symm
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

/-! ## Item A5 — finiteness of the smoothed moment -/

/-- **The velocity moment of `S_ε b` has finite weighted square** whenever every member of the data
family does. `ennMixedL2_gevreyMul_sepsMoment_le` bounds it by a real constant times a *finite* sum
of finite terms, and `Limit.ennMixedL2_gevreyMul_sq` squares the bound back.

This is what makes items A6–A9 statements about norms rather than about `ENNReal.toReal` junk
values.

Regime: every `ε > 0`, every real order `r`, every `t`, every `α` with `|α| ≤ ⌊P.m⌋₊`.

Faithfulness: exact (helper). -/
theorem weightedCoeffSq_gevreyMul_sepsMoment_ne_top (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (t r : ℝ) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry (b β)) ≠ ⊤) :
    weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s)
        (mixedCoeffUncurry (sepsMoment ε b α)) ≠ ⊤ := by
  have hne : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) ≠ ⊤ :=
    fun β hβ => ennMixedL2_gevreyMul_ne_top P t r (b β) (hfin β hβ)
  have hRHS : ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
      * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
          ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.mpr fun β hβ => (hne β hβ).lt_top).ne
  have hbound := ennMixedL2_gevreyMul_sepsMoment_le P hε t r hα b hb
  have hL : ennMixedL2 (fun k η => ‖gevreyMul P t r (sepsMoment ε b α) k η‖ₑ) ≠ ⊤ := by
    intro h
    rw [h] at hbound
    exact hRHS (top_le_iff.mp hbound)
  rw [← ennMixedL2_gevreyMul_sq]
  exact ENNReal.pow_ne_top hL

/-! ## Items A6 and A7 — `lem:P08-vSeps-norm` in `ℝ`, at both multipliers -/

/-- **`eq:P08-vSeps-norm` in `ℝ`, at an arbitrary Sobolev order.** The workhorse behind
`gevreyNormB_sepsMoment_le` (`M = 1`) and `dissNormB_sepsMoment_le` (`M = ⟨∇⟩^{s/2}`): the source's
`M` ranges over multipliers with nonnegative symbol, and this is that family parameterized by the
order `r` of the Gevrey–Sobolev weight rather than by `M` itself.

`ennMixedL2_gevreyMul_sepsMoment_le` under `ENNReal.toReal_mono`, with finiteness of the right-hand
side supplied by `hfin` and the identification of each `toReal` supplied by
`toReal_ennMixedL2_gevreyMul`.

Regime: every `ε > 0`, every real order `r`, every `t`, every `α` with `|α| ≤ ⌊P.m⌋₊`.

Faithfulness: exact. -/
theorem sqrt_weightedCoeffSq_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (t r : ℝ) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry (b β)) ≠ ⊤) :
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s)
        (mixedCoeffUncurry (sepsMoment ε b α))).toReal
      ≤ Nonlinear.GammaConst d (Nat.floor P.m)
          * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
              Real.sqrt (weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s)
                (mixedCoeffUncurry (b β))).toReal := by
  have hne : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) ≠ ⊤ :=
    fun β hβ => ennMixedL2_gevreyMul_ne_top P t r (b β) (hfin β hβ)
  have hRHS : ENNReal.ofReal (Nonlinear.GammaConst d (Nat.floor P.m))
      * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
          ennMixedL2 (fun k η => ‖gevreyMul P t r (b β) k η‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.mpr fun β hβ => (hne β hβ).lt_top).ne
  have htoReal := ENNReal.toReal_mono hRHS (ennMixedL2_gevreyMul_sepsMoment_le P hε t r hα b hb)
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le,
    ENNReal.toReal_sum hne] at htoReal
  simpa only [toReal_ennMixedL2_gevreyMul] using htoReal

/-- **`eq:P08-vSeps-norm` at `M = 1`** — the energy carrier:

    ‖𝖡 (v^α S_ε b)‖ ≤ Γ_m · 𝖤(t) ,   𝖤(t) = Σ_{|β| ≤ ⌊m⌋₊} ‖𝖡 b_β‖ .

`sqrt_weightedCoeffSq_sepsMoment_le` at `r = P.sigma + 1`, where the left-hand side is
`gevreyNormB` and the right-hand sum is `EnergyBootstrap.enerFun`, both definitionally.

Regime: every `ε > 0`, every `t`, every `α` with `|α| ≤ ⌊P.m⌋₊`.

Faithfulness: exact — `lem:P08-vSeps-norm` at the source's `M = 1`. -/
theorem gevreyNormB_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b β)) ≠ ⊤) :
    gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε b α))
      ≤ Nonlinear.GammaConst d (Nat.floor P.m)
          * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (b β)) t := by
  have hener : EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (b β)) t
      = ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
          Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry (b β))).toReal := rfl
  rw [gevreyNormB_def, hener]
  exact sqrt_weightedCoeffSq_sepsMoment_le P hε t (P.sigma + 1) hα b hb hfin

/-- **`eq:P08-D1` — `eq:P08-vSeps-norm` at `M = ⟨∇⟩^{s/2}`**, the dissipation carrier:

    ‖⟨∇⟩^{s/2}𝖡 (v^α S_ε b)‖ ≤ Γ_m · Σ_{|β| ≤ ⌊m⌋₊} ‖⟨∇⟩^{s/2}𝖡 b_β‖ .

`sqrt_weightedCoeffSq_sepsMoment_le` at `r = P.sigma + P.s / 2 + 1`, which is
`LandauDamping.dissD`'s own Sobolev order in `dissD`'s own associativity — the `σ + 1 + s/2` versus
`σ + s/2 + 1` trap that `Limit.enerSqFun_hasDerivAt_of_solution` names is avoided by quoting
`dissD`, not by re-associating.

Regime: every `ε > 0`, every `t`, every `α` with `|α| ≤ ⌊P.m⌋₊`.

Faithfulness: exact — the source's `M` ranges over multipliers with nonnegative symbol and
`M = ⟨∇⟩^{s/2}` is one of the two it uses. -/
theorem dissNormB_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b β)) ≠ ⊤) :
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (sepsMoment ε b α))).toReal
      ≤ Nonlinear.GammaConst d (Nat.floor P.m)
          * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
              Real.sqrt (weightedCoeffSq
                (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                (mixedCoeffUncurry (b β))).toReal :=
  sqrt_weightedCoeffSq_sepsMoment_le P hε t (P.sigma + P.s / 2 + 1) hα b hb hfin

/-! ## Items A8 and A9 — the two quadratic functionals -/

/-- **Step 5 of `thm:P08-main` at the energy functional:**

    𝖰(v^• S_ε b)(t) ≤ N_m²·Γ_m²·𝖰(b)(t) .

Two `N_m`'s and where each comes from: squaring `gevreyNormB_sepsMoment_le` gives `Γ_m²𝖤(b)(t)²`
per multi-index and there are `N_m = (multiIndexLeDeg d ⌊m⌋₊).card` of them; and
`𝖤(t)² ≤ N_m·𝖰(t)` is `EnergyBootstrap.sq_sum_gevreyNormB_le`, i.e. `sq_sum_le_card_mul_sum_sq` on
the same `Finset`. `MATH-P08-Nmchoose` stays avoided: `N_m` enters as a cardinality and nothing
more.

Regime: every `ε > 0`, every `t`. Faithfulness: exact. -/
theorem enerSqFun_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b β)) ≠ ⊤) :
    EnergyBootstrap.enerSqFun P (fun _ α => mixedCoeffUncurry (sepsMoment ε b α)) t
      ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ) ^ 2
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * EnergyBootstrap.enerSqFun P (fun _ β => mixedCoeffUncurry (b β)) t := by
  have hE : EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (b β)) t ^ 2
      ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
        * EnergyBootstrap.enerSqFun P (fun _ β => mixedCoeffUncurry (b β)) t :=
    EnergyBootstrap.sq_sum_gevreyNormB_le P t fun β => mixedCoeffUncurry (b β)
  have hpos : (0 : ℝ) ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
      * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2 := by positivity
  calc EnergyBootstrap.enerSqFun P (fun _ α => mixedCoeffUncurry (sepsMoment ε b α)) t
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε b α)) ^ 2 := rfl
    _ ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (Nonlinear.GammaConst d (Nat.floor P.m)
            * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (b β)) t) ^ 2 := by
        refine Finset.sum_le_sum fun α hα => ?_
        have h0 : 0 ≤ gevreyNormB P t (mixedCoeffUncurry (sepsMoment ε b α)) :=
          gevreyNormB_nonneg P t _
        have h1 := gevreyNormB_sepsMoment_le P hε t hα b hb hfin
        nlinarith [h0, h1]
    _ = (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
          * (Nonlinear.GammaConst d (Nat.floor P.m)
            * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (b β)) t) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nonlinear.Nm]
    _ = (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * EnergyBootstrap.enerFun P (fun _ β => mixedCoeffUncurry (b β)) t ^ 2 := by ring
    _ ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * ((Nonlinear.Nm d (Nat.floor P.m) : ℝ)
            * EnergyBootstrap.enerSqFun P (fun _ β => mixedCoeffUncurry (b β)) t) :=
        mul_le_mul_of_nonneg_left hE hpos
    _ = (Nonlinear.Nm d (Nat.floor P.m) : ℝ) ^ 2
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * EnergyBootstrap.enerSqFun P (fun _ β => mixedCoeffUncurry (b β)) t := by ring

/-- **`eq:P08-D1` at the dissipation functional:**

    𝖣(v^• S_ε b)(t) ≤ N_m²·Γ_m²·𝖣(b)(t) .

`enerSqFun_sepsMoment_le`'s script through `dissNormB_sepsMoment_le`, with one difference that is
not cosmetic: `LandauDamping.dissD` is a sum of `ENNReal.toReal`s, **not** of squares of
`Real.sqrt`s, so the `(√x)² = x` step runs in the *other* direction —
`Real.sq_sqrt ENNReal.toReal_nonneg` re-creates the square rather than cancelling one.

Regime: every `ε > 0`, every `t`. Faithfulness: exact. -/
theorem dissD_sepsMoment_le (P : LDParameters d) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ β k, AEStronglyMeasurable (b β k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (b β)) ≠ ⊤) :
    dissD P (fun _ α => mixedCoeffUncurry (sepsMoment ε b α)) t
      ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ) ^ 2
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * dissD P (fun _ β => mixedCoeffUncurry (b β)) t := by
  have hD : ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
        Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
          (mixedCoeffUncurry (b β))).toReal ^ 2
      = dissD P (fun _ β => mixedCoeffUncurry (b β)) t :=
    Finset.sum_congr rfl fun β _ => Real.sq_sqrt ENNReal.toReal_nonneg
  have hsq : (∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
        Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
          (mixedCoeffUncurry (b β))).toReal) ^ 2
      ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
        * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
            Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
              (mixedCoeffUncurry (b β))).toReal ^ 2 := by
    rw [Nonlinear.Nm]
    exact sq_sum_le_card_mul_sum_sq
  have hstep : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
          (mixedCoeffUncurry (sepsMoment ε b α))).toReal
        ≤ Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * ((Nonlinear.Nm d (Nat.floor P.m) : ℝ)
            * dissD P (fun _ β => mixedCoeffUncurry (b β)) t) := by
    intro α hα
    have h1 := dissNormB_sepsMoment_le P hε t hα b hb hfin
    have h0 : 0 ≤ Real.sqrt (weightedCoeffSq
        (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
        (mixedCoeffUncurry (sepsMoment ε b α))).toReal := Real.sqrt_nonneg _
    have hΓsq : (0 : ℝ) ≤ Nonlinear.GammaConst d (Nat.floor P.m) ^ 2 := by positivity
    calc (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
            (mixedCoeffUncurry (sepsMoment ε b α))).toReal
        = Real.sqrt (weightedCoeffSq
              (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
              (mixedCoeffUncurry (sepsMoment ε b α))).toReal ^ 2 :=
          (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      _ ≤ (Nonlinear.GammaConst d (Nat.floor P.m)
            * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
                Real.sqrt (weightedCoeffSq
                  (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                  (mixedCoeffUncurry (b β))).toReal) ^ 2 := by
          nlinarith [h0, h1]
      _ = Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
            * (∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
                Real.sqrt (weightedCoeffSq
                  (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                  (mixedCoeffUncurry (b β))).toReal) ^ 2 := by ring
      _ ≤ Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
            * ((Nonlinear.Nm d (Nat.floor P.m) : ℝ)
              * ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
                  Real.sqrt (weightedCoeffSq
                    (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
                    (mixedCoeffUncurry (b β))).toReal ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hΓsq
      _ = Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
            * ((Nonlinear.Nm d (Nat.floor P.m) : ℝ)
              * dissD P (fun _ β => mixedCoeffUncurry (b β)) t) := by rw [hD]
  calc dissD P (fun _ α => mixedCoeffUncurry (sepsMoment ε b α)) t
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
            (mixedCoeffUncurry (sepsMoment ε b α))).toReal := rfl
    _ ≤ ∑ _α ∈ multiIndexLeDeg d (Nat.floor P.m),
          Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
            * ((Nonlinear.Nm d (Nat.floor P.m) : ℝ)
              * dissD P (fun _ β => mixedCoeffUncurry (b β)) t) := Finset.sum_le_sum hstep
    _ = (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
          * (Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
            * ((Nonlinear.Nm d (Nat.floor P.m) : ℝ)
              * dissD P (fun _ β => mixedCoeffUncurry (b β)) t)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nonlinear.Nm]
    _ = (Nonlinear.Nm d (Nat.floor P.m) : ℝ) ^ 2
          * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
          * dissD P (fun _ β => mixedCoeffUncurry (b β)) t := by ring

end

end Limit

end LandauDamping
