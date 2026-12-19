import LandauDamping.Limit.WeightedScattering.Interp

/-!
# R6 Stage 5 — spending the radius gap against `⟨t⟩^s`

`WeightedScattering/Interp.lean` leaves the split parameter `R` free. This module chooses it, and
records the two consequences that choice has.

## The two results, and how they differ

**Unconditional (`xscatGevNorm_tendsto_zero`).** Taking `R` large *first* and then `t` large is a
genuine three-epsilon argument, and it needs nothing but the landed unweighted convergence: the
tail term `e^{-(λ_∞-λ₂)R}·M` is made small by `R` alone, and then, at that fixed `R`, the factor
`e^{λ₂R}` is a constant multiplying something that already tends to `0`. So

    ‖f(t) − f_∞‖_{X_scat,λ₂} → 0

**holds with no new analytic input at all.** This is already a strict upgrade of
`Limit.scattering`'s conclusion — the topology is the Gevrey-weighted one of `cleanLD.tex`, not
the unweighted `X_scat` — and it is the honest answer to "does the profile scatter in the
*printed* norm".

**Conditional (`xscatGevNorm_le_rate_of_decay`).** The printed *rate*
`e^{-(λ₁-λ₂)⟨t⟩^s/10}` is a strictly stronger claim, and the radius gap alone cannot produce it:
`⟨t⟩` does not occur in the mixed bracket `⟨k,η⟩` at all, so no choice of `R` manufactures time
decay from a split. The `⟨t⟩^s` must already be present in the *unweighted* difference. This
module therefore takes that decay as an explicit hypothesis `hdecay` and shows that the radius
budget converts it into exactly the source's display, with the divisor `10` and no loss.

## The radius budget, in closed form

Write `ρ := (λ₁−λ₂)/10` for the printed rate and split at `R = θ⟨t⟩^s`. The two terms want

* `(λ_∞−λ₂)·θ ≥ ρ`  (tail term), and
* `g − λ₂·θ ≥ ρ`     (coarse term, `g` the decay rate of the unweighted difference).

Taking `θ := scatSplitFrac P = (λ₁−λ₂)/(10(λ_∞−λ₂))` makes the first an **equality**, and the
second then forces exactly

    g = scatDecayRate P = (λ₁−λ₂)·λ_∞ / (10(λ_∞−λ₂)) ,

which is the hypothesis `hdecay` is stated at. Both identities are proved below
(`lamInf_gap_mul_scatSplitFrac`, `scatDecayRate_sub_lam2_mul_scatSplitFrac`); nothing is
approximated, so the constant in the conclusion is `C_d + #{|α|≤N_scat}·4K_E` exactly.

## What is *not* closed here — and where it now is

`hdecay` is not discharged **in this module**. It is the statement that the unweighted scattering
difference already decays like `e^{-g⟨t⟩^s}`, which the landed `Limit.scattering` does not give:
that theorem's rate is `C·√(scatTail t)`, and `ScatteringData.rhoTail` bounds `scatTail`
*uniformly* without any decay, so the landed chain yields only the polynomial decay of
`scatWeightTail`.

**Discharged 2026-09-05**, in `WeightedScattering/PuncturedField.lean` and
`WeightedScattering/Decay.lean`: the zero mode is deleted from the density before the field mode
sum — which the field never sees, since `Ê = -ikŴρ̂` carries the factor `k` — and on the punctured
lattice `⟨k,kτ⟩ ≥ ⟨τ⟩`, so dropping the Gevrey radius from `λ(τ)` to `λ(τ) - g` buys `e^{-g⟨τ⟩^s}`
outright for every `g ≤ λ_∞`. `Limit.xscatNorm_le_decay` is `hdecay` at any such `g`, and
`WeightedScattering/Close.lean` feeds it in: `Limit.weighted_scattering_rate` is this module's
conclusion with `hdecay` removed, under the radius-budget inequality `λ₁ + 9λ₂ ≤ 10λ_∞`, and
`Limit.weighted_scattering_stretched` is unconditional at the exponent `λ_∞ - λ₂`. Register entry
`_formalization/deferrals.yaml#MATH-R6-unweighted-decay` is narrowed to that inequality.

## Interval and regime

Every `t ≥ 0`. The radius hierarchy used is `0 < λ₂ < λ_∞ < λ₁` from `ass:P01-params`; **no
relation between `λ₁` and `λ_∞` beyond that** is imposed, and in particular the retired
`λ₁ > (3/2)λ₂` of the `Limit.damping_modewise` route does not appear.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause. Register entries
`_formalization/deferrals.yaml#MATH-MAIN-quantitative-endpoints`, `#MATH-R6-unweighted-decay`.

## Main definitions and theorems

* `Limit.scatRate` — the printed exponent `(λ₁−λ₂)/10`.
* `Limit.scatSplitFrac` — the split fraction `θ`.
* `Limit.scatDecayRate` — the decay rate the unweighted difference must have.
* `Limit.xscatGevNorm_tendsto_zero` — unconditional convergence in the printed norm.
* `Limit.xscatGevNorm_le_rate_of_decay` — the printed rate, given `hdecay`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox

open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The three exponents -/

/-- **The printed decay exponent** of `cleanLD.tex`'s scattering display: `(λ₁ − λ₂)/10`. -/
noncomputable def scatRate (P : LDParameters d) : ℝ := (P.lam1 - P.lam2) / 10

/-- **The split fraction** `θ`: the radius split is taken at `R = θ⟨t⟩^s`. Chosen so that the
high-frequency tail term lands exactly on `scatRate`. -/
noncomputable def scatSplitFrac (P : LDParameters d) : ℝ :=
  (P.lam1 - P.lam2) / (10 * (P.lamInf - P.lam2))

/-- **The decay rate the unweighted difference must have** for the split to produce the printed
rate: `(λ₁ − λ₂)λ_∞ / (10(λ_∞ − λ₂))`. Strictly larger than `scatRate`, by the factor
`λ_∞/(λ_∞ − λ₂) > 1` — that factor is precisely the price of the radius gap. -/
noncomputable def scatDecayRate (P : LDParameters d) : ℝ :=
  (P.lam1 - P.lam2) * P.lamInf / (10 * (P.lamInf - P.lam2))

theorem lam1_sub_lam2_pos (P : LDParameters d) : 0 < P.lam1 - P.lam2 := by
  have h1 := P.hlam2inf
  have h2 := P.hlaminf1
  linarith

theorem lamInf_sub_lam2_pos (P : LDParameters d) : 0 < P.lamInf - P.lam2 := by
  have := P.hlam2inf
  linarith

theorem scatRate_pos (P : LDParameters d) : 0 < scatRate P := by
  rw [scatRate]
  have := lam1_sub_lam2_pos P
  linarith

theorem scatSplitFrac_pos (P : LDParameters d) : 0 < scatSplitFrac P := by
  rw [scatSplitFrac]
  have h1 := lam1_sub_lam2_pos P
  have h2 := lamInf_sub_lam2_pos P
  positivity

theorem scatSplitFrac_nonneg (P : LDParameters d) : 0 ≤ scatSplitFrac P :=
  (scatSplitFrac_pos P).le

/-- **The tail identity**: `(λ_∞ − λ₂)·θ = (λ₁ − λ₂)/10`. This is what makes the high-frequency
term land exactly on the printed exponent, with no slack. -/
theorem lamInf_gap_mul_scatSplitFrac (P : LDParameters d) :
    (P.lamInf - P.lam2) * scatSplitFrac P = scatRate P := by
  have h : P.lamInf - P.lam2 ≠ 0 := ne_of_gt (lamInf_sub_lam2_pos P)
  rw [scatSplitFrac, scatRate]
  field_simp

/-- **The coarse identity**: `g − λ₂·θ = (λ₁ − λ₂)/10` at `g = scatDecayRate P`. This is what
fixes the decay rate the unweighted difference has to have. -/
theorem scatDecayRate_sub_lam2_mul_scatSplitFrac (P : LDParameters d) :
    scatDecayRate P - P.lam2 * scatSplitFrac P = scatRate P := by
  have h : P.lamInf - P.lam2 ≠ 0 := ne_of_gt (lamInf_sub_lam2_pos P)
  rw [scatSplitFrac, scatRate, scatDecayRate]
  field_simp

/-! ## The unconditional upgrade: convergence in the printed norm -/

/-- **The profile scatters in `cleanLD.tex`'s Gevrey-weighted norm**, with no new analytic input.

Three epsilons: the radius-gap tail `e^{−(λ_∞−λ₂)R}·M` is made small by `R` alone, and then the
coarse term `e^{λ₂R}·‖f(t) − f_∞‖_{X_scat}` is a *fixed* constant times something the landed
`Limit.scattering` already sends to `0`.

This is strictly stronger than `Limit.scattering`'s conclusion: same limit, finer topology. It is
**not** the source's full statement, which also asserts the rate — see
`xscatGevNorm_le_rate_of_decay`. -/
theorem xscatGevNorm_tendsto_zero
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤)
    (hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
    (hconv : Filter.Tendsto
      (fun t => xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun t => xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α))
      Filter.atTop (nhds 0) := by
  classical
  set M : ℝ := (multiIndexLeDeg d Nscat).card * (4 * KEner * eps0) with hMdef
  have hM0 : 0 ≤ M := by
    have h1 : (0 : ℝ) ≤ KEner := SD.hKEner
    have h2 : (0 : ℝ) ≤ eps0 := SD.heps0
    rw [hMdef]
    positivity
  have hgap : 0 < P.lamInf - P.lam2 := lamInf_sub_lam2_pos P
  -- the tail term vanishes as the split radius grows
  have htail : Filter.Tendsto
      (fun R : ℝ => Real.exp (-((P.lamInf - P.lam2) * R)) * M) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun R : ℝ => -((P.lamInf - P.lam2) * R))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hgap Filter.tendsto_id)
    have hexp : Filter.Tendsto (fun R : ℝ => Real.exp (-((P.lamInf - P.lam2) * R)))
        Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
    simpa using hexp.mul_const M
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  -- pick the split radius first
  have hhalf : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨R, hR⟩ := (htail.eventually (gt_mem_nhds hhalf)).exists
  -- then push `t` out, with `R` frozen
  have hcst : (0 : ℝ) < Real.exp (P.lam2 * R) := Real.exp_pos _
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hconv (ε / (2 * Real.exp (P.lam2 * R)))
    (by positivity)
  refine ⟨max T 0, fun t htge => ?_⟩
  have ht0 : (0 : ℝ) ≤ t := le_trans (le_max_right T 0) htge
  have htT : T ≤ t := le_trans (le_max_left T 0) htge
  have hsplit := xscatGevNorm_le_interp SD R hmemInf hgevInfFin hgevInf ht0
  have hD := hT t htT
  rw [Real.dist_eq, sub_zero] at hD ⊢
  have hDnn : 0 ≤ xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α) :=
    xscatNorm_nonneg _ _
  have hDlt : xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
      < ε / (2 * Real.exp (P.lam2 * R)) := by
    rw [abs_of_nonneg hDnn] at hD
    exact hD
  have hXnn : 0 ≤ xscatGevNorm P.lam2 P.s Nscat
      (fun α => mixedCoeffUncurry (SD.f t α) - finf α) := xscatGevNorm_nonneg _ _ _ _
  rw [abs_of_nonneg hXnn]
  have hterm1 : Real.exp (P.lam2 * R)
      * xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α) < ε / 2 := by
    have := mul_lt_mul_of_pos_left hDlt hcst
    calc Real.exp (P.lam2 * R)
          * xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        < Real.exp (P.lam2 * R) * (ε / (2 * Real.exp (P.lam2 * R))) := this
      _ = ε / 2 := by field_simp
  have hterm2 : Real.exp (-((P.lamInf - P.lam2) * R)) * M < ε / 2 := hR
  linarith

/-! ## The conditional rate: `cleanLD.tex`'s printed display -/

/-- **R6's target display, given the decay of the unweighted difference.**

    ∑_{|α| ≤ N_scat} ‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α(f(t) − f_∞))‖_{L²} ≤ C·ε₀·e^{−(λ₁−λ₂)⟨t⟩^s/10}

with `C = C_d + #{|α| ≤ N_scat}·4K_E`, bound before `t`, and with the exponent **exactly** the
source's: `scatRate P = (λ₁−λ₂)/10`, no slack in either term.

`hdecay` — the same statement in the *unweighted* `X_scat`, at the strictly larger rate
`scatDecayRate P` — is the one input this module does not prove; see the module docstring's
warning block and register entry `MATH-R6-unweighted-decay`. -/
theorem xscatGevNorm_le_rate_of_decay
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ} {Cd : ℝ}
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤)
    (hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        ≤ Cd * eps0 * Real.exp (-(scatDecayRate P * jbr t ^ P.s))) :
    ∀ t : ℝ, 0 ≤ t →
      xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        ≤ (Cd + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
            * Real.exp (-(scatRate P * jbr t ^ P.s)) := by
  classical
  intro t ht
  set J : ℝ := jbr t ^ P.s with hJdef
  have hsplit := xscatGevNorm_le_interp SD (scatSplitFrac P * J) hmemInf hgevInfFin hgevInf ht
  -- the tail term: the exponent is exactly the printed one
  have hexp2 : -((P.lamInf - P.lam2) * (scatSplitFrac P * J)) = -(scatRate P * J) := by
    rw [← lamInf_gap_mul_scatSplitFrac P]
    ring
  -- the coarse term: `e^{λ₂θ⟨t⟩^s}·e^{−g⟨t⟩^s} = e^{−ρ⟨t⟩^s}`
  have hexp1 : P.lam2 * (scatSplitFrac P * J) + -(scatDecayRate P * J)
      = -(scatRate P * J) := by
    rw [← scatDecayRate_sub_lam2_mul_scatSplitFrac P]
    ring
  have hc0 : (0 : ℝ) < Real.exp (P.lam2 * (scatSplitFrac P * J)) := Real.exp_pos _
  have hcoarse : Real.exp (P.lam2 * (scatSplitFrac P * J))
        * xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
      ≤ Cd * eps0 * Real.exp (-(scatRate P * J)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (hdecay t ht) hc0.le) (le_of_eq ?_)
    rw [← hJdef]
    calc Real.exp (P.lam2 * (scatSplitFrac P * J))
          * (Cd * eps0 * Real.exp (-(scatDecayRate P * J)))
        = Cd * eps0 * (Real.exp (P.lam2 * (scatSplitFrac P * J))
            * Real.exp (-(scatDecayRate P * J))) := by ring
      _ = Cd * eps0 * Real.exp (P.lam2 * (scatSplitFrac P * J) + -(scatDecayRate P * J)) := by
            rw [Real.exp_add]
      _ = Cd * eps0 * Real.exp (-(scatRate P * J)) := by rw [hexp1]
  have htail : Real.exp (-((P.lamInf - P.lam2) * (scatSplitFrac P * J)))
        * ((multiIndexLeDeg d Nscat).card * (4 * KEner * eps0))
      = (multiIndexLeDeg d Nscat).card * (4 * KEner) * eps0
          * Real.exp (-(scatRate P * J)) := by
    rw [hexp2]; ring
  refine le_trans hsplit ?_
  rw [htail]
  have : Cd * eps0 * Real.exp (-(scatRate P * J))
      + (multiIndexLeDeg d Nscat).card * (4 * KEner) * eps0 * Real.exp (-(scatRate P * J))
      = (Cd + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
          * Real.exp (-(scatRate P * J)) := by ring
  linarith [hcoarse]

end Limit

end LandauDamping
