import LandauDamping.Limit.WeightedScattering.Assembly
import LandauDamping.Limit.WeightedScattering.Decay

/-!
# R6 Stage 8 — the printed scattering rate, discharged

`Assembly.lean`'s `Limit.weighted_scattering` left one input open: the hypothesis `hdecay`, that
the *unweighted* difference already decays like `e^{−g⟨t⟩^s}` at `g = scatDecayRate P`.
`Decay.lean` proves exactly that statement, for every `0 ≤ g ≤ λ_∞`. This module puts the two
together.

## What closes, and what is left

**Closed: the analysis.** The stretched-exponential decay of the unweighted scattering difference —
register entry `MATH-R6-unweighted-decay`'s whole content — is now proved, from the
`ScatteringData` bundle alone, with no new bundle field and with `Limit.scattering` untouched.

**Left: one inequality between the three radii.** `Decay.lean`'s rate is capped at `λ_∞`, because
`λ(τ) ↓ λ_∞` and the radius drop cannot exceed what the solution carries. The printed exponent
`ρ = (λ₁−λ₂)/10` costs `g = scatDecayRate P = ρ·λ_∞/(λ_∞−λ₂)` in the unweighted norm, so the
printed display is reached exactly when

    scatDecayRate P ≤ λ_∞   ⟺   λ₁ + 9λ₂ ≤ 10λ_∞   ⟺   λ₁ − λ_∞ ≤ 9(λ_∞ − λ₂) .

This is a **parameter inequality, not an estimate**: it says the outer radius gap `λ₁ − λ_∞` — the
one `ass:P01-params` already forces to be comparable to the small radius drop `δ`, through
`hdelta_top : (1+a)δ < λ₁ − λ_∞` — is not more than nine times the inner gap `λ_∞ − λ₂`. It is
satisfied throughout the source's own regime (`λ_∞` is `λ₁` minus a small drop, and `λ₂` is a fixed
radius strictly below it), but `LDParameters` records only the *lower* bound on `λ₁ − λ_∞`, so it
cannot be derived and is carried as the explicit hypothesis `hbudget`.

`weighted_scattering_stretched` is the same theorem with **no hypothesis at all**, at the best
exponent the radius budget allows unconditionally, `λ_∞ − λ₂`. The two agree exactly when
`hbudget` is an equality, and `scatRate P ≤ λ_∞ − λ₂` is `hbudget` restated
(`scatRate_le_lamInf_sub_lam2_iff`). So nothing is vacuous: stretched-exponential scattering in
`cleanLD.tex`'s Gevrey-weighted norm holds at every parameter set, and the *printed constant* holds
on the inequality above.

## The optimality of `scatDecayRate`

Given a uniform Gevrey bound at radius `λ_∞` and an unweighted decay rate `g`, the split
`R = θ⟨t⟩^s` produces the exponent `min((λ_∞−λ₂)θ, g − λ₂θ)`, maximized at `θ = g/λ_∞` with value
`g(λ_∞−λ₂)/λ_∞`. So the best weighted exponent obtainable from *any* `g ≤ λ_∞` is `λ_∞ − λ₂`, and
`scatDecayRate P` is not a lossy choice: it is the unique `g` for which the split lands on the
printed `ρ` with no slack in either term (`Rate.lean`'s two identities).

## Interval and regime

Every `t ≥ 0`, at any `ScatteringData` bundle. Radius hierarchy `0 < λ₂ < λ_∞ < λ₁` from
`ass:P01-params`, plus `hbudget` where stated.

## Source

`cleanLD.tex` `thm:MV` (`:142-153`), scattering clause. Register entries
`_formalization/deferrals.yaml#MATH-R6-unweighted-decay`, `#MATH-MAIN-quantitative-endpoints`.

## Main theorems

* `Limit.scatDecayRate_le_lamInf_iff` — the radius budget, in closed form.
* `Limit.xscatGevNorm_le_of_decay` — the radius-gap split at a free budget `(θ, ρ, g)`.
* `Limit.weighted_scattering_stretched` — **unconditional** stretched-exponential scattering at
  the exponent `λ_∞ − λ₂`.
* `Limit.weighted_scattering_rate` — `cleanLD.tex`'s printed display, at the exact exponent
  `(λ₁−λ₂)/10`, under `hbudget`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The radius budget -/

theorem scatDecayRate_pos (P : LDParameters d) : 0 < scatDecayRate P := by
  have h1 := lam1_sub_lam2_pos P
  have h2 := lamInf_sub_lam2_pos P
  have h3 := lamInf_pos P
  rw [scatDecayRate]
  positivity

theorem scatDecayRate_nonneg (P : LDParameters d) : 0 ≤ scatDecayRate P :=
  (scatDecayRate_pos P).le

/-- **The radius budget, in closed form.**

    scatDecayRate P ≤ λ_∞   ⟺   λ₁ + 9λ₂ ≤ 10λ_∞ ,

i.e. `λ₁ − λ_∞ ≤ 9(λ_∞ − λ₂)`: the outer radius gap is at most nine times the inner one. This is
the exact condition under which the unweighted decay `Decay.lean` proves — capped at `λ_∞` — is
fast enough to pay for `cleanLD.tex`'s printed exponent `(λ₁−λ₂)/10`. -/
theorem scatDecayRate_le_lamInf_iff (P : LDParameters d) :
    scatDecayRate P ≤ P.lamInf ↔ P.lam1 + 9 * P.lam2 ≤ 10 * P.lamInf := by
  have hgap : 0 < P.lamInf - P.lam2 := lamInf_sub_lam2_pos P
  have hinf : 0 < P.lamInf := lamInf_pos P
  rw [scatDecayRate, div_le_iff₀ (by linarith : (0 : ℝ) < 10 * (P.lamInf - P.lam2))]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The same budget read on the *printed* exponent: `(λ₁−λ₂)/10 ≤ λ_∞ − λ₂`. `λ_∞ − λ₂` is the
best weighted exponent the radius gap can produce at all (module docstring), so this says exactly
that the source's printed rate is inside that ceiling. -/
theorem scatRate_le_lamInf_sub_lam2_iff (P : LDParameters d) :
    scatRate P ≤ P.lamInf - P.lam2 ↔ P.lam1 + 9 * P.lam2 ≤ 10 * P.lamInf := by
  rw [scatRate]
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ## The radius-gap split at a free budget -/

/-- **The radius-gap split, with the budget left free.**

Given the unweighted decay at rate `g`, a split fraction `θ` and a target exponent `ρ`
satisfying the two budget inequalities

* `ρ ≤ (λ_∞ − λ₂)·θ`  (the high-frequency tail), and
* `ρ ≤ g − λ₂·θ`      (the coarse term),

the weighted difference obeys `≤ C·ε₀·e^{−ρ⟨t⟩^s}` with `C = C_d + #{|α|≤N_scat}·4K_E`.

`Limit.xscatGevNorm_le_rate_of_decay` is the special case where both inequalities are equalities,
at `θ = scatSplitFrac P`, `ρ = scatRate P`, `g = scatDecayRate P`. -/
theorem xscatGevNorm_le_of_decay
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ} {Cd theta rho g : ℝ}
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤)
    (hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
    (hCd : 0 ≤ Cd)
    (htailBudget : rho ≤ (P.lamInf - P.lam2) * theta)
    (hcoarseBudget : rho ≤ g - P.lam2 * theta)
    (hdecay : ∀ t : ℝ, 0 ≤ t →
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        ≤ Cd * eps0 * Real.exp (-(g * jbr t ^ P.s))) :
    ∀ t : ℝ, 0 ≤ t →
      xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        ≤ (Cd + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
            * Real.exp (-(rho * jbr t ^ P.s)) := by
  classical
  intro t ht
  have heps : (0 : ℝ) ≤ eps0 := SD.heps0
  have hKE : (0 : ℝ) ≤ KEner := SD.hKEner
  set J : ℝ := jbr t ^ P.s with hJdef
  have hJ0 : (0 : ℝ) ≤ J := Real.rpow_nonneg (jbr_pos t).le _
  have hsplit := xscatGevNorm_le_interp SD (theta * J) hmemInf hgevInfFin hgevInf ht
  have hM0 : (0 : ℝ) ≤ (multiIndexLeDeg d Nscat).card * (4 * KEner * eps0) := by positivity
  have hc0 : (0 : ℝ) < Real.exp (P.lam2 * (theta * J)) := Real.exp_pos _
  have hCe : (0 : ℝ) ≤ Cd * eps0 := mul_nonneg hCd heps
  -- the coarse term
  have hcoarse : Real.exp (P.lam2 * (theta * J))
        * xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
      ≤ Cd * eps0 * Real.exp (-(rho * J)) := by
    refine le_trans (mul_le_mul_of_nonneg_left (hdecay t ht) hc0.le) ?_
    have hkey : 0 ≤ J * (g - P.lam2 * theta - rho) := mul_nonneg hJ0 (by linarith)
    have hexp : P.lam2 * (theta * J) + -(g * J) ≤ -(rho * J) := by nlinarith
    calc Real.exp (P.lam2 * (theta * J)) * (Cd * eps0 * Real.exp (-(g * J)))
        = Cd * eps0 * Real.exp (P.lam2 * (theta * J) + -(g * J)) := by
          rw [Real.exp_add]; ring
      _ ≤ Cd * eps0 * Real.exp (-(rho * J)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCe
  -- the high-frequency tail term
  have htail : Real.exp (-((P.lamInf - P.lam2) * (theta * J)))
        * ((multiIndexLeDeg d Nscat).card * (4 * KEner * eps0))
      ≤ (multiIndexLeDeg d Nscat).card * (4 * KEner) * eps0 * Real.exp (-(rho * J)) := by
    have hkey : 0 ≤ J * ((P.lamInf - P.lam2) * theta - rho) := mul_nonneg hJ0 (by linarith)
    have hexp : -((P.lamInf - P.lam2) * (theta * J)) ≤ -(rho * J) := by nlinarith
    calc Real.exp (-((P.lamInf - P.lam2) * (theta * J)))
          * ((multiIndexLeDeg d Nscat).card * (4 * KEner * eps0))
        ≤ Real.exp (-(rho * J)) * ((multiIndexLeDeg d Nscat).card * (4 * KEner * eps0)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) hM0
      _ = (multiIndexLeDeg d Nscat).card * (4 * KEner) * eps0 * Real.exp (-(rho * J)) := by ring
  refine le_trans hsplit ?_
  have hfinal : Cd * eps0 * Real.exp (-(rho * J))
      + (multiIndexLeDeg d Nscat).card * (4 * KEner) * eps0 * Real.exp (-(rho * J))
      = (Cd + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
          * Real.exp (-(rho * J)) := by ring
  linarith [hcoarse, htail]

/-! ## From the internal radius `λ_∞` down to the source's `λ₂` -/

/-- **The Gevrey weight at the source's own `(0, λ₂, s)` is dominated by the internal
`(σ+1, λ_∞, s)`.**

Two monotonicities compose: `λ₂ ≤ λ_∞` (`lam2_le_lamInf`) and `0 ≤ σ+1` (`sigma_nonneg`). This is
the only comparison needed to read an internal Gevrey statement as a statement about
`gevL2Norm P.lam2 P.s`, the functional `cleanLD.tex`'s scattering display is written in. -/
theorem sobolevGevreyWeight_lam2_le_lamInf (P : LDParameters d) (k : Fin d → ℤ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (0 : ℝ) P.lam2 P.s k eta
      ≤ sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s k eta := by
  have hsig : (0 : ℝ) ≤ P.sigma + 1 := by linarith [sigma_nonneg P]
  calc sobolevGevreyWeight (0 : ℝ) P.lam2 P.s k eta
      ≤ sobolevGevreyWeight (0 : ℝ) P.lamInf P.s k eta :=
        sobolevGevreyWeight_mono_lam (lam2_le_lamInf P) 0 P.s k eta
    _ ≤ sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s k eta :=
        sobolevGevreyWeight_mono_sigma hsig P.lamInf P.s k eta

/-- **Finiteness at the internal radius descends to the source's radius.** -/
theorem weightedCoeffSq_lam2_ne_top_of_lamInf (P : LDParameters d) {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) a ≠ ⊤) :
    weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s) a ≠ ⊤ :=
  ne_top_of_le_ne_top hfin
    (weightedCoeffSq_mono_weight (fun k eta => sobolevGevreyWeight_lam2_le_lamInf P k eta) a)

/-- **A bound on the internal Gevrey norm is a bound on the source's.**

`hfin` is on the **dominating** side and is not optional: both functionals are
`Real.sqrt ∘ ENNReal.toReal`, so without it the right-hand side could read its junk value `0`. -/
theorem gevL2Norm_lam2_le_gevreyNormBAt_lamInf (P : LDParameters d) (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) a ≠ ⊤) :
    gevL2Norm P.lam2 P.s a ≤ gevreyNormBAt P P.lamInf a := by
  rw [gevL2Norm_def, gevreyNormBAt_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  exact weightedCoeffSq_mono_weight (fun k eta => sobolevGevreyWeight_lam2_le_lamInf P k eta) a

/-! ## The two headline forms -/

/-- **R6, unconditional: the profile scatters at a stretched-exponential rate.**

There is a scattering profile `f_∞` with

    ∑_{|α|≤N_scat} ‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α(f(t) − f_∞))‖_{L²} ≤ C·ε₀·e^{−(λ_∞−λ₂)⟨t⟩^s} ,

at every `t ≥ 0`, **from the `ScatteringData` bundle alone** — no hypothesis beyond
`ass:P01-params`. The exponent `λ_∞ − λ₂` is the best the radius gap can produce (module
docstring): the split is taken at `θ = 1` and the unweighted decay at the ceiling `g = λ_∞`.

Faithfulness: **weaker** — the source's printed exponent is `(λ₁−λ₂)/10`, which this clause
replaces by `λ_∞ − λ₂`; the two coincide when `λ₁ + 9λ₂ = 10λ_∞`, and
`weighted_scattering_rate` gives the source's own exponent whenever `λ₁ + 9λ₂ ≤ 10λ_∞`. -/
theorem weighted_scattering_stretched
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) :
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α, MemLp (finf α) 2 (coeffMeasure d d))
      ∧ (∀ α ∈ multiIndexLeDeg d Nscat,
          gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
      ∧ (∀ t : ℝ, 0 ≤ t →
          xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
            ≤ scatDecayConst P C_W KRho CDuh * eps0
                * Real.exp (-(P.lamInf * jbr t ^ P.s)))
      ∧ ∀ t : ℝ, 0 ≤ t →
          xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
            ≤ (scatDecayConst P C_W KRho CDuh
                + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
                * Real.exp (-((P.lamInf - P.lam2) * jbr t ^ P.s)) := by
  classical
  obtain ⟨Cscat, finf, hC0, hquant, htend, hmemInf, hconvE⟩ := scattering SD
  have hinherit := fun (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d Nscat) =>
    gevreyNormBAt_lamInf_le_of_scattering SD hmemInf hconvE hα
  have hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤ := by
    intro α hα
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hinherit α hα).1
  have hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0 :=
    fun α hα => (hinherit α hα).2
  have hCdec : (0 : ℝ) ≤ scatDecayConst P C_W KRho CDuh :=
    scatDecayConst_nonneg P SD.hCW SD.hKRho SD.hCDuh
  have hdecay := xscatNorm_le_decay SD hmemInf hconvE (lamInf_pos P).le (le_refl P.lamInf)
  refine ⟨finf, hmemInf, hgevInf, hdecay, ?_⟩
  refine xscatGevNorm_le_of_decay SD hmemInf hgevInfFin hgevInf hCdec (theta := 1) ?_ ?_ hdecay
  · rw [mul_one]
  · rw [mul_one]

/-- **R6: `cleanLD.tex`'s printed scattering display, at the exact printed exponent.**

    ∑_{|α|≤N_scat} ‖e^{λ₂⟨∇_{z,v}⟩^s}(v^α(f(t) − f_∞))‖_{L²} ≤ C·ε₀·e^{−(λ₁−λ₂)⟨t⟩^s/10}

for every `t ≥ 0`, with `C = scatDecayConst + #{|α| ≤ N_scat}·4K_E` and the exponent **exactly**
`scatRate P = (λ₁−λ₂)/10` — no slack in either term of the split.

The one hypothesis is the radius budget `hbudget : scatDecayRate P ≤ λ_∞`, equivalently
`λ₁ + 9λ₂ ≤ 10λ_∞` (`scatDecayRate_le_lamInf_iff`). It is a comparison of the three radii, not an
estimate; see the module docstring for why it cannot be derived from `ass:P01-params` as recorded
and why the source's own regime satisfies it. Without it, `weighted_scattering_stretched` gives the
same statement unconditionally at the exponent `λ_∞ − λ₂`.

## The `≠ ⊤` conjunct is what keeps the display from being vacuous

`gevL2Norm` and `gevreyNormBAt` are `Real.sqrt _ ∘ ENNReal.toReal`, so they read the **junk value
`0`** at a profile whose Gevrey functional is infinite. A consumer that learns only
`gevreyNormBAt P P.lamInf (finf α) ≤ 2·K_E·ε₀` therefore learns nothing: an arbitrary `L²` profile
with no Gevrey decay at all satisfies it. The second conjunct below — the `ℝ≥0∞` finiteness
already proved inside `gevreyNormBAt_lamInf_le_of_scattering` — is what pins `f_∞` into the Gevrey
space and makes the bound a bound. It is exported for exactly that reason.

Faithfulness: **weaker** — the source states the display with no radius-budget hypothesis; this
theorem adds `hbudget`. Everything else, including the exponent and the `ε₀`-linearity, is the
source's. -/
theorem weighted_scattering_rate
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    (hbudget : scatDecayRate P ≤ P.lamInf) :
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α, MemLp (finf α) 2 (coeffMeasure d d))
      ∧ (∀ α ∈ multiIndexLeDeg d Nscat,
          weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤)
      ∧ (∀ α ∈ multiIndexLeDeg d Nscat,
          gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0)
      ∧ (∀ t : ℝ, 0 ≤ t →
          xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
            ≤ scatDecayConst P C_W KRho CDuh * eps0
                * Real.exp (-(scatDecayRate P * jbr t ^ P.s)))
      ∧ ∀ t : ℝ, 0 ≤ t →
          xscatGevNorm P.lam2 P.s Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
            ≤ (scatDecayConst P C_W KRho CDuh
                + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
                * Real.exp (-(scatRate P * jbr t ^ P.s)) := by
  classical
  obtain ⟨Cscat, finf, hC0, hquant, htend, hmemInf, hconvE⟩ := scattering SD
  have hinherit := fun (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d Nscat) =>
    gevreyNormBAt_lamInf_le_of_scattering SD hmemInf hconvE hα
  have hgevInfFin : ∀ α ∈ multiIndexLeDeg d Nscat,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) P.lamInf P.s) (finf α) ≠ ⊤ := by
    intro α hα
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hinherit α hα).1
  have hgevInf : ∀ α ∈ multiIndexLeDeg d Nscat,
      gevreyNormBAt P P.lamInf (finf α) ≤ 2 * KEner * eps0 :=
    fun α hα => (hinherit α hα).2
  have hCdec : (0 : ℝ) ≤ scatDecayConst P C_W KRho CDuh :=
    scatDecayConst_nonneg P SD.hCW SD.hKRho SD.hCDuh
  have hdecay := xscatNorm_le_decay SD hmemInf hconvE (scatDecayRate_nonneg P) hbudget
  refine ⟨finf, hmemInf, hgevInfFin, hgevInf, hdecay, ?_⟩
  refine xscatGevNorm_le_of_decay SD hmemInf hgevInfFin hgevInf hCdec
    (theta := scatSplitFrac P) ?_ ?_ hdecay
  · exact le_of_eq (lamInf_gap_mul_scatSplitFrac P).symm
  · have h := scatDecayRate_sub_lam2_mul_scatSplitFrac P
    linarith

/-- **`weighted_scattering_rate` with the display's two non-vacuity pins, both at the source's own
radius `λ₂`.**

`xscatGevNorm λ₂ s` is a finite sum of `gevL2Norm λ₂ s`, and each of those is
`Real.sqrt ∘ ENNReal.toReal` of an `ℝ≥0∞`-valued functional: it reads the **junk value `0`** at a
field whose functional is `⊤`. So the display of `weighted_scattering_rate`, on its own, is
satisfied by an arbitrary `L²` profile with no Gevrey decay whatever, and asserts nothing about
`f_∞`. This theorem adds exactly what removes that reading, and nothing else is re-proved:

* the profile lies in `e^{λ₂⟨∇⟩^s}L²` with `gevL2Norm λ₂ s (f_∞ α) ≤ 2K_Eε₀` — the internal bound
  at `λ_∞ > λ₂` pushed down by `gevL2Norm_lam2_le_gevreyNormBAt_lamInf`; and
* the displayed **difference** has finite functional at every retained index and every `t ≥ 0` —
  `weightedCoeffSq_sub_ne_top` from the bundle's own `hfinB` and the profile's finiteness.

Interval and regime: every `t ≥ 0`, every `|α| ≤ N_scat`, under `weighted_scattering_rate`'s own
radius budget.

Faithfulness: exact relative to `weighted_scattering_rate` (a strengthening; the display is
unchanged). -/
theorem weighted_scattering_rate_pinned
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    (hbudget : scatDecayRate P ≤ P.lamInf) :
    ∃ finf : (Fin d → ℕ) → CoeffIndex d d → ℂ,
      (∀ α, MemLp (finf α) 2 (coeffMeasure d d))
      ∧ (∀ α ∈ multiIndexLeDeg d Nscat,
          weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s) (finf α) ≠ ⊤
            ∧ gevL2Norm P.lam2 P.s (finf α) ≤ 2 * KEner * eps0)
      ∧ (∀ t : ℝ, 0 ≤ t → ∀ α ∈ multiIndexLeDeg d Nscat,
          weightedCoeffSq (sobolevGevreyWeight (0 : ℝ) P.lam2 P.s)
            (mixedCoeffUncurry (SD.f t α) - finf α) ≠ ⊤)
      ∧ ∀ t : ℝ, 0 ≤ t →
          (∑ α ∈ multiIndexLeDeg d Nscat,
              gevL2Norm P.lam2 P.s (mixedCoeffUncurry (SD.f t α) - finf α))
            ≤ (scatDecayConst P C_W KRho CDuh
                + (multiIndexLeDeg d Nscat).card * (4 * KEner)) * eps0
                * Real.exp (-(scatRate P * jbr t ^ P.s)) := by
  obtain ⟨finf, hmemInf, hfinInf, hgevInf, -, hmain⟩ := weighted_scattering_rate SD hbudget
  refine ⟨finf, hmemInf, fun α hα => ⟨?_, ?_⟩, fun t ht α hα => ?_, fun t ht => ?_⟩
  · exact weightedCoeffSq_lam2_ne_top_of_lamInf P (hfinInf α hα)
  · exact le_trans (gevL2Norm_lam2_le_gevreyNormBAt_lamInf P (finf α) (hfinInf α hα))
      (hgevInf α hα)
  · exact weightedCoeffSq_sub_ne_top (measurable_sobolevGevreyWeight (0 : ℝ) P.lam2 P.s)
      (SD.hmeas t α) (hmemInf α).aestronglyMeasurable
      (weightedCoeffSq_lam2_ne_top_of_lamInf P (scatteringData_gev_lamInf_ne_top SD t α))
      (weightedCoeffSq_lam2_ne_top_of_lamInf P (hfinInf α hα))
  · have h := hmain t ht
    rwa [xscatGevNorm_def] at h

end Limit

end LandauDamping
