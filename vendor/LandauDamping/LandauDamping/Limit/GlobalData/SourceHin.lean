import LandauDamping.Limit.GlobalData.TimeReg
import LandauDamping.Limit.Admissible

/-!
# P23 Layer I item I3 — `GlobalData13.hHinmeas`, the initial-data source term

Blueprint item I3 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea: in

    H^{in}(t,k) = ∫ Θ_ε(tk − ξ)·Π_ε(k)·f̂^{in}_k(ξ) dξ

**only the heat kernel moves with `t`**, so the map is continuous in time by dominated convergence
against a `t`-independent majorant, and the majorant is the initial class's own weighted sup bound.

## Where the majorant comes from

`Limit.InitialClass.hbddin` (P13 H31) bounds the fibre *against the weight*
`sobolevGevreyWeight (σ+b+5) λ₁ s k ξ`, and that weight is `⟨k,ξ⟩^{σ+b+5}·exp(λ₁⟨k,ξ⟩^{s}) ≥
⟨k,ξ⟩^{σ+b+5}` at `λ₁ ≥ 0`. So the class already carries a **per-mode envelope**

    ⟨k,ξ⟩^{σ+b+5}·‖f̂^{in}_k(ξ)‖ ≤ S_k ,

and `σ + b + 5 > d` because `σ > b + d + 10` and `b > 6`. That is exactly the decay
`Limit.integrable_mixedBracket_rpow_neg_order` needs, so `Θ_ε^max·S_k·⟨k,·⟩^{-(σ+b+5)}` dominates
the integrand **uniformly in `t`** — no time window and no local budget enter, unlike the solution
side (P23 item H2), where the field itself moves.

⚠ The envelope is *per mode*: `hbddin`'s bound depends on `k`, so this is **not** a
`Limit.EnvBound` and `Limit.continuous_integral_thetaepsHeat_mul_of_envBound` does not apply. The
single-mode engine `Limit.continuous_integral_thetaepsHeat_mul_of_fibreBound` below is that theorem
with the time-dependence of the field removed and the envelope read at one mode.

## Measurability of the fibre itself

`Limit.InitialClass.aestronglyMeasurable_norm_fibre` measures the *modulus*, which is what P13 H30
needed; the integrand here is the fibre itself, so this module extracts continuity of
`ξ ↦ f̂^{in}_k(ξ)` from `hregin`'s `S3RegX` — smooth weighted fibre in the `X d` chart, divided by
the continuous nowhere-vanishing weight (`CylinderFourier.continuous_sobolevGevreyWeight_inv`), and
transported off the chart by `Limit.continuous_of_continuous_chart`.

## Interval and regime

Every real `t` and every mode `k`, at every `ε > 0`; no positivity of `t` and no time window is
used. The order is the initial class's own weight order `P.sigma + P.b + 5`.

## Source

`IntakeTex/P11_density_source_easy_terms_pedantic.tex`, `eq:P11-Hin-flat` — the flat initial-data
source term of `prop:P11-volterra-flat`. The statement here is its time regularity, i.e. P13 H17
(`GlobalData13.hHinmeas`) at the `GlobalData13.hHinf` pinning.

## Main theorems

* `InitialClassAt.continuous_fibre`, `InitialClassAt.exists_fibreBound` — the initial fibre is
  continuous, and carries a per-mode polynomial envelope of order `P.sigma + P.b + 5`.
* `lt_weight_order` — `d < σ + b + 5`, the integrability threshold.
* `continuous_integral_thetaepsHeat_mul_of_fibreBound` — the single-mode dominated-convergence
  engine at a *static* fibre.
* `continuous_Hin_of_initialClass`, `measurable_Hin_of_initialClass` — **I3**, `eq:P11-Hin-flat`'s
  time regularity, i.e. `GlobalData13.hHinmeas`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The initial fibre: continuity and a per-mode envelope -/

/-- **`d < σ + b + 5`.** The initial class's weight order clears the integrability threshold of
`Limit.integrable_mixedBracket_rpow_neg_order`, from `σ > b + d + 10` and `b > 6`. -/
theorem lt_weight_order (P : LDParameters d) : (d : ℝ) < P.sigma + P.b + 5 := by
  have hb := P.hb
  have hs := P.hsigma
  linarith

namespace InitialClassAt

variable {P : LDParameters d} {f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- **The initial fibre is continuous**, at every mode.

`hregin`'s `S3RegX` gives `C^∞` of the *weighted* fibre in the `X d` chart; the weight is
continuous and nowhere zero (`CylinderFourier.continuous_sobolevGevreyWeight_inv`), so dividing it
out leaves a continuous fibre, and `Limit.continuous_of_continuous_chart` transports the statement
off the chart.

Faithfulness: exact — no hypothesis beyond the class. -/
theorem continuous_fibre {lam' : ℝ} (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin d) => f_in 0 k ξ := by
  have hchart : Continuous fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * f_in 0 k (xToEuclidean ζ) := (IC.hregin k).1.continuous
  have hwf : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ : ℝ) : ℂ) * f_in 0 k ξ :=
    continuous_of_continuous_chart hchart
  have hne : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ : ℝ) : ℂ) ≠ 0 := by
    intro ξ
    exact_mod_cast (sobolevGevreyWeight_pos (P.sigma + P.b + 5) lam' P.s k ξ).ne'
  have hinv : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      (((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ : ℝ) : ℂ))⁻¹ :=
    (Complex.continuous_ofReal.comp
      (continuous_sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k)).inv₀ hne
  refine (hinv.mul hwf).congr fun ξ => ?_
  exact inv_mul_cancel_left₀ (hne ξ) (f_in 0 k ξ)

/-- **The initial fibre carries a per-mode envelope of order `σ + b + 5`.**

`hbddin` bounds the weighted fibre, and `sobolevGevreyWeight r λ₁ s k ξ = ⟨k,ξ⟩^r·exp(λ₁⟨k,ξ⟩^{s})
≥ ⟨k,ξ⟩^r` because `λ₁ ≥ 0`. This is `Limit.EnvBound (P.sigma + P.b + 5) S (f_in 0)` **at one
mode**; the class supplies no mode-uniform constant, which is exactly `Limit.GevData`'s recorded
mode-uniform/mode-by-mode gap.

Faithfulness: exact. -/
theorem exists_fibreBound {lam' : ℝ} (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      mixedBracket k ξ ^ (P.sigma + P.b + 5) * ‖f_in 0 k ξ‖ ≤ S := by
  obtain ⟨S, hS⟩ := IC.hbddin k
  refine ⟨S, ?_, fun ξ => ?_⟩
  · refine le_trans ?_ (hS (Set.mem_range_self 0))
    exact mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  · refine le_trans ?_ (hS (Set.mem_range_self ξ))
    have hexp : (1 : ℝ) ≤ Real.exp (lam' * mixedBracket k ξ ^ P.s) := by
      refine Real.one_le_exp ?_
      exact mul_nonneg IC.radius_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k ξ) _)
    have hbr : (0 : ℝ) ≤ mixedBracket k ξ ^ (P.sigma + P.b + 5) :=
      Real.rpow_nonneg (mixedBracket_nonneg k ξ) _
    have hn : (0 : ℝ) ≤ ‖f_in 0 k ξ‖ := norm_nonneg _
    rw [sobolevGevreyWeight]
    have h1 : mixedBracket k ξ ^ (P.sigma + P.b + 5) * 1
        ≤ mixedBracket k ξ ^ (P.sigma + P.b + 5)
            * Real.exp (lam' * mixedBracket k ξ ^ P.s) :=
      mul_le_mul_of_nonneg_left hexp hbr
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 hn

end InitialClassAt

/-! ## The single-mode dominated-convergence engine -/

/-- **A `Θ_ε`-convolution against a *static* fibre with polynomial decay is continuous in the
centre.**

The majorant `Θ_ε^max·S·⟨k,·⟩^{-q₀}` does not move with the parameter, so no local window is
needed. This is `Limit.continuous_integral_thetaepsHeat_mul_of_envBound` with the field's time
dependence removed and its mode-uniform `Limit.EnvBound` replaced by a bound at the single mode
`k` — the form `Limit.InitialClassAt.exists_fibreBound` produces.

Interval and regime: every real parameter, `q₀ > d`, `0 < ε`.

Faithfulness: exact (an engine; no source label). -/
theorem continuous_integral_thetaepsHeat_mul_of_fibreBound {ε q0 S : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Continuous g)
    {k : LatticeVec d}
    (hgb : ∀ ξ : EuclideanSpace ℝ (Fin d), mixedBracket k ξ ^ q0 * ‖g ξ‖ ≤ S)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw : Continuous w) :
    Continuous fun t : ℝ =>
      ∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (w t - ξ) : ℂ) * g ξ := by
  -- the decayed form of the fibre bound
  have hdecay : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖g ξ‖ ≤ S * mixedBracket k ξ ^ (-q0) := by
    intro ξ
    have hpos : (0 : ℝ) < mixedBracket k ξ ^ q0 := mixedBracket_rpow_pos q0 k ξ
    rw [Real.rpow_neg (mixedBracket_nonneg k ξ), ← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith [hgb ξ]
  have hfib : ∀ t : ℝ, Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (w t - ξ) : ℂ) * g ξ := by
    intro t
    exact (Complex.continuous_ofReal.comp
      (continuous_thetaepsHeat_comp ε (continuous_const.sub continuous_id))).mul hg
  have htime : ∀ ξ : EuclideanSpace ℝ (Fin d), Continuous fun t : ℝ =>
      (thetaepsHeat ε (w t - ξ) : ℂ) * g ξ := by
    intro ξ
    exact (Complex.continuous_ofReal.comp
      (continuous_thetaepsHeat_comp ε (hw.sub continuous_const))).mul continuous_const
  rw [continuous_iff_continuousAt]
  intro t₀
  refine continuousAt_of_dominated
    (bound := fun ξ : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeatMax d ε * (S * mixedBracket k ξ ^ (-q0)))
    (Filter.Eventually.of_forall fun t => (hfib t).aestronglyMeasurable) ?_ ?_
    (Filter.Eventually.of_forall fun ξ => (htime ξ).continuousAt)
  · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun ξ => ?_
    have hth : ‖((thetaepsHeat ε (w t - ξ) : ℝ) : ℂ)‖ ≤ thetaepsHeatMax d ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaepsHeat_nonneg hε _)]
      exact thetaepsHeat_le_max hε _
    rw [norm_mul]
    exact mul_le_mul hth (hdecay ξ) (norm_nonneg _) (thetaepsHeatMax_pos (d := d) hε).le
  · exact ((integrable_mixedBracket_rpow_neg_order hd k).const_mul S).const_mul
      (thetaepsHeatMax d ε)

/-! ## I3 -/

/-- **P23 item I3 — `eq:P11-Hin-flat` is continuous in time**, at every mode, at every admissible
initial datum.

    t ↦ ∫ Θ_ε(tk − ξ)·Π_ε(k)·f̂^{in}_k(ξ) dξ .

The integrand's only `t`-dependence is the heat kernel's centre, so the majorant of
`Limit.continuous_integral_thetaepsHeat_mul_of_fibreBound` is uniform in `t` and the statement
costs one dominated-convergence step.

Interval and regime: every real `t`, every mode, every `0 < ε`.

Faithfulness: exact — the right-hand side is `GlobalData13.hHinf`'s, character for character. -/
theorem continuous_Hin_of_initialClass (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' : ℝ}
    (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    Continuous fun t : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * (Pieps ε k : ℂ) * f_in 0 k ξ := by
  obtain ⟨S, _hS0, hS⟩ := IC.exists_fibreBound k
  set g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => (Pieps ε k : ℂ) * f_in 0 k ξ with hgdef
  have hgcont : Continuous g := continuous_const.mul (IC.continuous_fibre k)
  have hgb : ∀ ξ : EuclideanSpace ℝ (Fin d),
      mixedBracket k ξ ^ (P.sigma + P.b + 5) * ‖g ξ‖ ≤ S := by
    intro ξ
    have hpi : ‖((Pieps ε k : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pieps_nonneg ε k)]
      exact Pieps_le_one ε k
    have hbr : (0 : ℝ) ≤ mixedBracket k ξ ^ (P.sigma + P.b + 5) :=
      Real.rpow_nonneg (mixedBracket_nonneg k ξ) _
    have hnn : (0 : ℝ) ≤ ‖f_in 0 k ξ‖ := norm_nonneg _
    have hgn : ‖g ξ‖ ≤ ‖f_in 0 k ξ‖ := by
      rw [hgdef, norm_mul]
      nlinarith
    nlinarith [hS ξ]
  have hmain := continuous_integral_thetaepsHeat_mul_of_fibreBound (S := S) hε
    (lt_weight_order P) hgcont hgb (w := fun t : ℝ => t • latticeToEuclidean (d := d) k)
    (continuous_id.smul continuous_const)
  refine hmain.congr fun t => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  rw [hgdef]
  ring

/-- **P23 item I3 in the shape `GlobalData13.hHinmeas` (P13 H17) asks for.** -/
theorem measurable_Hin_of_initialClass (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' : ℝ}
    (IC : InitialClassAt P lam' f_in) :
    ∀ k : LatticeVec d, Measurable fun t : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * (Pieps ε k : ℂ) * f_in 0 k ξ :=
  fun k => (continuous_Hin_of_initialClass P hε IC k).measurable

end

end Limit

end LandauDamping
