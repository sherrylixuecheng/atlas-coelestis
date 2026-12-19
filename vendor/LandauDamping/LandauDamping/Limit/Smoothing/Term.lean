import LandauDamping.Limit.Smoothing.GaussianGain
import LandauDamping.Gevrey.Nonlinear.VelocityNorm
import LandauDamping.Gevrey.Nonlinear.Main.Data

/-!
# P18 Layer B, part 1 — one summand of the moment Leibniz expansion

`Limit.sepsMoment` is the landed velocity-moment family of `S_ε b_0`,

    sepsMoment ε b α = Σ_{γ ≤ α} C(α,γ)·(−i)^{|γ|}·(∂_η^γ σ_ε)·b_{α−γ} ,

and every estimate of this packet is a `Finset.Iic` triangle inequality over its summands. This
module names one summand and prices it; `Limit/Smoothing/MomentSum.lean` does the sum.

## Three prices, and why all three are needed

* `sobolevNormQ_sepsMomentTerm_le` — the **multiplier** price, `Σ^{(|γ|)}` with no order change,
  off `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one`. `ε`-free.
* `sobolevNormQ_sepsMomentTerm_le_gain` — the **bracket-gain** price, `Σ^{(|γ|)}` while *gaining*
  `|γ|` orders, off `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le`. Also `ε`-free, and
  it gains nothing at `γ = 0`.
* `Limit.sobolevNormQ_Seps_le_gain` (Layer A) — the **Gaussian** price at `γ = 0`, which gains `N`
  orders at cost `O(ε^{-N})`.

`γ = 0` is the summand for which no derivative has been taken, hence the one with no bracket to
spend; `sepsMomentTerm_zero` identifies it as `S_ε c` and is where Layer A gets used. That is the
whole reason the `𝒟ₜ S_ε` half of `A3` is not `ε`-free on this carrier while the `S_ε` half is.

The mathematics is `lem:P08-vSeps-norm` (`Gevrey/Nonlinear/VelocityNorm.lean`, the *same* estimate
on the `ℓ²_kL²_η` carrier at the Gevrey weight, with the same `Γ_m` collapse). It is **not**
reusable verbatim — different carrier, `mixedL2` versus `sobolevNormQ` — but these scripts are read
off it rather than invented, and it should be cited, not re-derived.

## Interval and regime

Every `d`, every real order `q`, every `ε > 0`, every pair of multi-indices `(α, γ)`. No `t`, no
field, no profile, and no constraint relating `γ` to `α` (that enters only where a `Γ_{⌊m⌋}`
collapse is performed).

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-Smap` (tex :225), `S_ε` half,
transported to the coefficient carrier. See `Limit/Smoothing/GaussianGain.lean`'s provenance note
on the nonexistent label `eq:P00-Seps-bd`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The `γ`-th summand, named -/

/-- **The `γ`-th summand of the moment Leibniz expansion**, as a coefficient field:

    sepsMomentTerm ε α γ c = C(α,γ)·(−i)^{|γ|}·(∂_η^γ σ_ε)·c .

Named so that the prices below and the `Finset.Iic` triangle inequality talk about one object
rather than about an inline expression repeated six times. The multi-index `α` enters only through
the binomial coefficient. -/
def sepsMomentTerm (ε : ℝ) (α γ : Fin d → ℕ) (c : MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k η => ((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
    * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * c k η

/-- `Limit.sepsMoment` **is** the `Finset.Iic` sum of its named summands — definitional, so this is
the bridge every statement downstream crosses exactly once. -/
theorem sepsMoment_eq_finsetSum_term (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    (α : Fin d → ℕ) :
    sepsMoment ε b α
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k η := rfl

/-- **At `γ = 0` the summand is `S_ε c` itself.** `C(α,0) = 1`, `(−i)^0 = 1` and
`∂_η^0 σ_ε = σ_ε` (`Nonlinear.sepsDerivSymbol_zero`, whose index `fun _ => 0` is `(0 : Fin d → ℕ)`
up to unfolding `Pi.instZero` — the same defeq step `Limit.sepsMoment_zero` takes).

This is the summand with no bracket to spend, so it is the one Layer A must pay for. -/
theorem sepsMomentTerm_zero (ε : ℝ) (α : Fin d → ℕ) (c : MixedCoeffField d d) :
    sepsMomentTerm ε α 0 c = Seps ε c := by
  funext k η
  have hz : Nonlinear.sepsDerivSymbol ε (0 : Fin d → ℕ) k η = sepsSymbol ε k η :=
    Nonlinear.sepsDerivSymbol_zero ε k η
  have hmc : Nonlinear.multiChoose α (0 : Fin d → ℕ) = 1 := by
    simp [Nonlinear.multiChoose]
  have hsum : (∑ j, (0 : Fin d → ℕ) j) = 0 := by simp
  rw [sepsMomentTerm, hz, hmc, hsum, Seps_apply]
  norm_num

/-! ## Measurability -/

/-- The uncurried multiplier `C(α,γ)(−i)^{|γ|}∂_η^γσ_ε` is measurable on `coeffMeasure d d`: the
lattice factor is countable and discrete, and at a frozen `k` the fibre is `C^∞` in `η`
(`CoordSobolev.contDiff_euclidCoordDerivFamily` off `Nonlinear.contDiff_sepsSymbol`), hence
continuous. -/
theorem measurable_sepsMomentTerm_symbol (ε : ℝ) (α γ : Fin d → ℕ) :
    Measurable fun p : CoeffIndex d d =>
      ((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
        * ((Nonlinear.sepsDerivSymbol ε γ p.1 p.2 : ℝ) : ℂ) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hc : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      Nonlinear.sepsDerivSymbol ε γ k η :=
    (CoordSobolev.contDiff_euclidCoordDerivFamily γ
      (Nonlinear.contDiff_sepsSymbol (n := d) ε k)).continuous
  exact (continuous_const.mul (Complex.continuous_ofReal.comp hc)).measurable

/-- The summand is a.e.-strongly measurable whenever its data factor is. -/
theorem aestronglyMeasurable_sepsMomentTerm (ε : ℝ) (α γ : Fin d → ℕ)
    (c : MixedCoeffField d d)
    (hc : AEStronglyMeasurable (mixedCoeffUncurry c) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffUncurry (sepsMomentTerm ε α γ c)) (coeffMeasure d d) :=
  aestronglyMeasurable_symbol_mul (measurable_sepsMomentTerm_symbol ε α γ) c hc

/-- The **velocity fibre** of the summand is a.e.-strongly measurable whenever the data fibre is:
the symbol fibre is `C^∞` in `η`, hence continuous.

Both forms are kept. The `coeffMeasure`-level statement above *does* now give this, through
`Limit.aestronglyMeasurable_fibre_of_coeffMeasure` (P22 Layer E,
`Limit/GlobalData/QuadPairing.lean`) — but that bridge lives far downstream of this file, so the
direct fibrewise proof stays here and is what `Limit.dtMoment`'s and `Limit.shearDot`'s
measurability lemmas consume. -/
theorem aestronglyMeasurable_sepsMomentTerm_fibre (ε : ℝ) (α γ : Fin d → ℕ)
    (c : MixedCoeffField d d) (k : LatticeVec d)
    (hc : AEStronglyMeasurable (c k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (sepsMomentTerm ε α γ c k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      ((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
        * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (CoordSobolev.contDiff_euclidCoordDerivFamily γ
        (Nonlinear.contDiff_sepsSymbol (n := d) ε k)).continuous)
  exact hcont.aestronglyMeasurable.mul hc

/-- The **velocity fibre** of `sepsMoment` is a.e.-strongly measurable: a finite sum of
summand fibres. -/
theorem aestronglyMeasurable_sepsMoment_fibre (ε : ℝ)
    (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (k : LatticeVec d)
    (hb : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (b α' k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (sepsMoment ε b α k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hfun : sepsMoment ε b α k
      = ∑ γ ∈ Finset.Iic α, sepsMomentTerm ε α γ (b (α - γ)) k := by
    funext η
    rw [Finset.sum_apply]
    rfl
  rw [hfun]
  exact Finset.aestronglyMeasurable_sum _ fun γ _ =>
    aestronglyMeasurable_sepsMomentTerm_fibre ε α γ (b (α - γ)) k (hb (α - γ))

/-- **`sepsMoment` is a.e.-strongly measurable** whenever every member of its data family is: the
`Finset.Iic` sum of measurable summands, through
`Limit.aestronglyMeasurable_coeffFinsetSum`. Needed by every consumer of
`Limit.sobolevNormQ_dtMoment_le` at `c := sepsMoment ε b`. -/
theorem aestronglyMeasurable_sepsMoment (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d)
    (α : Fin d → ℕ)
    (hmeas : ∀ α' : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α')) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffUncurry (sepsMoment ε b α)) (coeffMeasure d d) := by
  rw [sepsMoment_eq_finsetSum_term]
  exact aestronglyMeasurable_coeffFinsetSum (Finset.Iic α)
    (fun γ => sepsMomentTerm ε α γ (b (α - γ)))
    (fun γ _ => aestronglyMeasurable_sepsMomentTerm ε α γ (b (α - γ)) (hmeas (α - γ)))

/-! ## The two `ε`-free prices of one summand -/

/-- **The multiplier price of one summand**, with no order change:

    ‖C(α,γ)(−i)^{|γ|}(∂_η^γσ_ε)·c‖_{H^{q}} ≤ C(α,γ)·Σ^{(|γ|)}·‖c‖_{H^{q}} ,

with finiteness of the left-hand side. `Limit.sobolevNormQ_symbol_mul_le` at `n = 0`, its
domination slot discharged by `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` and
`‖(−i)^{|γ|}‖ = 1`.

**The constant is `ε`-free** — `Σ^{(|γ|)} = GaussianSymbol.SigmaConst d |γ|` takes no `ε`
argument, and `0 < ε` is spent only inside the landed symbol bound.

Regime: every `ε > 0`, every real `q`, every `(α, γ)`, every `d`.

Faithfulness: exact (helper; no source label). -/
theorem sobolevNormQ_sepsMomentTerm_le {ε : ℝ} (hε : 0 < ε) (q : ℝ) (α γ : Fin d → ℕ)
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMomentTerm ε α γ c)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMomentTerm ε α γ c))
          ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * sobolevNormQ q (mixedCoeffUncurry c) := by
  have hC0 : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
      * GaussianSymbol.SigmaConst d (∑ j, γ j) :=
    mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)‖
        ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * mixedBracket k η ^ (0 : ℝ) := by
    intro k η
    rw [Real.rpow_zero, mul_one, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I,
      one_pow, mul_one, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      Nonlinear.sepsDerivSymbol_apply]
    exact mul_le_mul_of_nonneg_left
      (GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one γ hε k η)
      (Nat.cast_nonneg _)
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := 0) hC0
    (fun k η => ((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
      * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ))
    hdom c (by rwa [add_zero])
  rwa [add_zero] at h

/-- **The bracket-gain price of one summand**: it *gains* `|γ|` Sobolev orders,

    ‖C(α,γ)(−i)^{|γ|}(∂_η^γσ_ε)·c‖_{H^{q}} ≤ C(α,γ)·Σ^{(|γ|)}·‖c‖_{H^{q−|γ|}} ,

with finiteness of the left-hand side. `Limit.sobolevNormQ_symbol_mul_le` at `n = −|γ|`, off
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le`.

**Also `ε`-free**, and this is the mechanism that makes every `γ ≠ 0` summand of the order-gain
form free: `|γ| ≥ 1` there, so one order comes back at no cost in `ε`. At `γ = 0` it degenerates to
the multiplier price and gains nothing, which is exactly why Layer A is needed.

Regime: every `ε > 0`, every real `q`, every `(α, γ)`, every `d`.

Faithfulness: exact (helper; no source label). -/
theorem sobolevNormQ_sepsMomentTerm_le_gain {ε : ℝ} (hε : 0 < ε) (q : ℝ) (α γ : Fin d → ℕ)
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight (q - ((∑ j, γ j : ℕ) : ℝ)))
      (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (sepsMomentTerm ε α γ c)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry (sepsMomentTerm ε α γ c))
          ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * sobolevNormQ (q - ((∑ j, γ j : ℕ) : ℝ)) (mixedCoeffUncurry c) := by
  have hshift : q + -((∑ j, γ j : ℕ) : ℝ) = q - ((∑ j, γ j : ℕ) : ℝ) := by ring
  have hC0 : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ)
      * GaussianSymbol.SigmaConst d (∑ j, γ j) :=
    mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
          * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)‖
        ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * mixedBracket k η ^ (-((∑ j, γ j : ℕ) : ℝ)) := by
    intro k η
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      Nonlinear.sepsDerivSymbol_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le γ hε k η)
      (Nat.cast_nonneg _)
  have hfin' : weightedCoeffSq (sobolevWeight (q + -((∑ j, γ j : ℕ) : ℝ)))
      (mixedCoeffUncurry c) ≠ ⊤ := by rw [hshift]; exact hfin
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := -((∑ j, γ j : ℕ) : ℝ)) hC0
    (fun k η => ((Nonlinear.multiChoose α γ : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
      * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ))
    hdom c hfin'
  rwa [hshift] at h

/-! ## The constant collapse, at one summand -/

/-- **`Γ_m` dominates a single summand's constant.** `Nonlinear.GammaConst` is the maximum over
`|α| ≤ m` of `Σ_{γ ≤ α} C(α,γ)Σ^{(|γ|)}`, and every term of that sum is nonnegative, so each
individual `C(α,γ)Σ^{(|γ|)}` with `γ ≤ α` is below it. The termwise form is what a case split on
`γ = 0` needs; `Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst` is the sum form. -/
theorem multiChoose_mul_SigmaConst_le_GammaConst {m : ℕ} {α γ : Fin d → ℕ}
    (hα : (∑ j, α j) ≤ m) (hγ : γ ∈ Finset.Iic α) :
    ((Nonlinear.multiChoose α γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
      ≤ Nonlinear.GammaConst d m := by
  refine le_trans ?_ (Nonlinear.sum_multiChoose_mul_SigmaConst_le_GammaConst α hα)
  exact Finset.single_le_sum
    (f := fun β => ((Nonlinear.multiChoose α β : ℕ) : ℝ)
      * GaussianSymbol.SigmaConst d (∑ j, β j))
    (fun β _ => mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)) hγ

end

end Limit

end LandauDamping
