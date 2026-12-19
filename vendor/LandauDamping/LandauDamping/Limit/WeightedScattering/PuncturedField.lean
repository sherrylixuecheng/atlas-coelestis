import LandauDamping.Limit.Scattering

/-!
# R6 Stage 6 — the punctured-lattice field bound, and where the `⟨t⟩^s` comes from

`Limit.field_le_streamNorm` bounds `‖𝓕[f](τ)‖_{W^{1,∞}}` by `(1+τ)·C·‖Aρ̂(τ)‖_{ℓ²_k}` and stops
there. That bound carries **no time decay**, and `Rate.lean`'s warning block records the
consequence: the printed scattering rate `e^{−(λ₁−λ₂)⟨t⟩^s/10}` needs the *unweighted* difference
to decay stretched-exponentially, which the landed chain does not give.

This module supplies the missing decay, and the mechanism is the **zero mode**.

## The mechanism in one paragraph

`‖Aρ̂(τ)‖_{ℓ²_k}` is the density measured at the *full* Gevrey weight
`A(τ;k,kτ) = ⟨k,kτ⟩^σ e^{λ(τ)⟨k,kτ⟩^s}`, so it is merely bounded, not decaying. But for `k ≠ 0`
the free-transport bracket obeys `⟨k,kτ⟩ ≥ ⟨τ⟩` (the landed `lem:P08-Zlower`,
`CylinderFourier.jbr_le_mixedBracket_onLine`, whose whole content is `|k| ≥ 1`), so **dropping the radius from `λ(τ)` to `λ(τ) − g` on the punctured lattice buys the
factor `e^{−g⟨τ⟩^s}` outright**. At `k = 0` it buys nothing: `⟨0,0⟩ = 1`, and the zero mode carries
the total mass, a conserved quantity that no dispersive estimate ever sees.

The field does not care, because **the field has no zero mode**: `Ê(k) = −ikŴ(k)ρ̂(k)` carries the
factor `k`, so `fieldSymbol W ρ 0 = 0` identically (`norm_fieldSymbol` at `latticeNorm 0 = 0`).
Puncturing the density therefore changes the field mode sum not at all
(`fieldSymbol_punctureZeroMode`), and the whole gain `e^{−g⟨τ⟩^s}` is free.

This is exactly why `cleanLD.tex` states its density and field estimates on the punctured lattice
`k ≠ 0` — the exclusion is a statement about which quantity is dispersive, not a proof-technique
artifact. `Limit.bareDensityHNorm` and `Limit.bareFieldHNorm` already sum over `{k ≠ 0}` for the
same reason; `streamDensityNorm` is the one quantity in this chain that does not, and this module
is where that is repaired.

## What is *not* needed

**Mean-zero is not needed.** The intended route recorded in
`_formalization/deferrals.yaml#MATH-R6-unweighted-decay` proposed threading R5's total-mass-is-zero
result (`Limit/EpsilonLimit/MeanZero.lean`) into `ScatteringData` so that the `k = 0` term of
`streamDensityNorm` vanishes. That turns out to be unnecessary: the zero mode never enters the
*field*, and the field is the only thing the Duhamel increment integrates. Puncturing the density
before feeding it to `Nonlinear.field_l1_le_one_bracket` is enough, and it needs no new bundle
field. So the refinement lands with `ScatteringData` untouched.

## The ceiling on the rate

The gain is `e^{−g⟨τ⟩^s}` for any `0 ≤ g ≤ λ_∞`, and **`λ_∞` is a genuine ceiling**: the radius
`λ(τ)` decreases to `λ_∞` (`lamInf_lt_lam`, `tendsto_lam_atTop`), so no larger `g` keeps
`λ(τ) − g ≥ 0` uniformly in `τ`. That ceiling is what `Close.lean`'s radius-budget hypothesis
prices.

## Interval and regime

Every `τ ≥ 0`, at any `ScatteringData` bundle; `0 ≤ g ≤ λ_∞`. The radius hierarchy used is
`0 < λ₂ < λ_∞ < λ₁` from `ass:P01-params`, through `lamInf_lt_lam` only.

## Source

`cleanLD.tex` `lem:P15-field` (the estimate being refined) and `thm:MV` (`:142-153`), scattering
clause. Register entry `_formalization/deferrals.yaml#MATH-R6-unweighted-decay`.

## Main definitions and theorems

* `Limit.punctureZeroMode` — a coefficient sequence with its `k = 0` entry deleted.
* `Limit.streamNormA_punctured_radius_drop_le` — the radius drop, paid in `e^{−g⟨τ⟩^s}`.
* `Limit.field_le_streamNorm_decay` — `lem:P15-field` with the stretched-exponential factor.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## Deleting the zero mode -/

/-- **The punctured coefficient sequence**: `ρ` with its `k = 0` entry set to `0`.

The zero mode of the density is the total mass — conserved, and invisible to every dispersive
estimate. The field never sees it (`fieldSymbol_punctureZeroMode`), so deleting it is free. -/
noncomputable def punctureZeroMode (ρ : LatticeVec d → ℂ) : LatticeVec d → ℂ :=
  fun k => if k = 0 then 0 else ρ k

@[simp] theorem punctureZeroMode_zero (ρ : LatticeVec d → ℂ) :
    punctureZeroMode ρ (0 : LatticeVec d) = 0 := by
  simp [punctureZeroMode]

theorem punctureZeroMode_of_ne {ρ : LatticeVec d → ℂ} {k : LatticeVec d} (hk : k ≠ 0) :
    punctureZeroMode ρ k = ρ k := by
  simp [punctureZeroMode, hk]

theorem norm_punctureZeroMode_le (ρ : LatticeVec d → ℂ) (k : LatticeVec d) :
    ‖punctureZeroMode ρ k‖ ≤ ‖ρ k‖ := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [punctureZeroMode_of_ne hk]

/-- **The field does not see the zero mode.** `Ê(k) = −i k Ŵ(k) ρ̂(k)` carries the factor `k`, so
the `k = 0` coefficient vanishes whatever `ρ̂(0)` is; away from the origin the two densities agree
by construction. -/
theorem fieldSymbol_punctureZeroMode (W ρ : LatticeVec d → ℂ) :
    fieldSymbol W (punctureZeroMode ρ) = fieldSymbol W ρ := by
  funext k
  simp only [fieldSymbol]
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [punctureZeroMode_of_ne hk]

/-! ## `⟨τ⟩ ≤ ⟨k, kτ⟩` off the zero mode

The bracket comparison itself is **not new**: it is `lem:P08-Zlower`, landed as
`CylinderFourier.jbr_le_mixedBracket_onLine` in `Gevrey/Nonlinear/Regions.lean`, whose docstring
already records that it is false at `ℓ = 0` (`rem:P08-ellnonzero`) and that the whole `⟨t⟩`-decay
of `thm:P08-main` rests on the exclusion. What is new here is spending it on the *Gevrey radius*
rather than on a `⟨t⟩`-power. -/

/-- **The radius drop, pointwise.** For `k ≠ 0`,

    W_{σ,λ−g,s}(k,kτ) ≤ e^{−g⟨τ⟩^s} · W_{σ,λ,s}(k,kτ) ,

because the exponent loses `g⟨k,kτ⟩^s ≥ g⟨τ⟩^s`. Regime: `0 ≤ s`, `0 ≤ g`, `k ≠ 0`; every real
`σ`, `λ`, `τ`. -/
theorem sobolevGevreyWeight_radius_drop_le {σ s lamr g τ : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g)
    {k : LatticeVec d} (hk : k ≠ 0) :
    sobolevGevreyWeight σ (lamr - g) s k (τ • latticeToEuclidean k)
      ≤ Real.exp (-(g * jbr τ ^ s))
        * sobolevGevreyWeight σ lamr s k (τ • latticeToEuclidean k) := by
  simp only [sobolevGevreyWeight]
  set B : ℝ := mixedBracket k (τ • latticeToEuclidean k) with hBdef
  have hB0 : (0 : ℝ) < B := mixedBracket_pos _ _
  have hle : jbr τ ^ s ≤ B ^ s :=
    Real.rpow_le_rpow (jbr_pos τ).le (jbr_le_mixedBracket_onLine τ hk) hs
  have hgap : 0 ≤ g * (B ^ s - jbr τ ^ s) := mul_nonneg hg (by linarith)
  have hexp : Real.exp ((lamr - g) * B ^ s)
      ≤ Real.exp (-(g * jbr τ ^ s)) * Real.exp (lamr * B ^ s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc B ^ σ * Real.exp ((lamr - g) * B ^ s)
      ≤ B ^ σ * (Real.exp (-(g * jbr τ ^ s)) * Real.exp (lamr * B ^ s)) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hB0.le σ)
    _ = Real.exp (-(g * jbr τ ^ s)) * (B ^ σ * Real.exp (lamr * B ^ s)) := by ring

/-! ## The radius drop on the punctured `ℓ²_k` norm -/

/-- **`‖Aρ̂‖` at the dropped radius, on the punctured lattice, decays.**

    ‖A_{λ−g}(τ)·(ρ̂ minus its zero mode)‖_{ℓ²_k} ≤ e^{−g⟨τ⟩^s}·‖A_λ(τ)ρ̂(τ)‖_{ℓ²_k} .

Termwise: the `k = 0` summand on the left is `0`, and every `k ≠ 0` summand loses the factor
`e^{−g⟨k,kτ⟩^s} ≤ e^{−g⟨τ⟩^s}` (`sobolevGevreyWeight_radius_drop_le`). Regime: `0 ≤ s`, `0 ≤ g`;
every real `σ`, `λ`, `τ`. -/
theorem streamNormA_punctured_radius_drop_le {σ s lamr g τ : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g)
    (ρ : LatticeVec d → ℂ)
    (hρ : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight σ lamr s k (τ • latticeToEuclidean k) * ‖ρ k‖) ^ 2) :
    Background.streamNormA σ (lamr - g) s τ (punctureZeroMode ρ)
      ≤ Real.exp (-(g * jbr τ ^ s)) * Background.streamNormA σ lamr s τ ρ := by
  classical
  set E : ℝ := Real.exp (-(g * jbr τ ^ s)) with hEdef
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  set x : LatticeVec d → ℝ := fun k =>
    sobolevGevreyWeight σ lamr s k (τ • latticeToEuclidean k) * ‖ρ k‖ with hxdef
  set y : LatticeVec d → ℝ := fun k =>
    sobolevGevreyWeight σ (lamr - g) s k (τ • latticeToEuclidean k)
      * ‖punctureZeroMode ρ k‖ with hydef
  have hx0 : ∀ k, 0 ≤ x k := fun k =>
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  have hy0 : ∀ k, 0 ≤ y k := fun k =>
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  -- the termwise comparison
  have hterm : ∀ k : LatticeVec d, y k ^ 2 ≤ (E * x k) ^ 2 := by
    intro k
    have hle : y k ≤ E * x k := by
      by_cases hk : k = 0
      · subst hk
        have : y (0 : LatticeVec d) = 0 := by
          simp only [hydef, punctureZeroMode_zero, norm_zero, mul_zero]
        rw [this]
        exact mul_nonneg hE0.le (hx0 0)
      · have h1 : y k
            = sobolevGevreyWeight σ (lamr - g) s k (τ • latticeToEuclidean k) * ‖ρ k‖ := by
          simp only [hydef, punctureZeroMode_of_ne hk]
        rw [h1]
        simp only [hxdef]
        have h2 := sobolevGevreyWeight_radius_drop_le (σ := σ) (lamr := lamr) (τ := τ) hs hg hk
        calc sobolevGevreyWeight σ (lamr - g) s k (τ • latticeToEuclidean k) * ‖ρ k‖
            ≤ (E * sobolevGevreyWeight σ lamr s k (τ • latticeToEuclidean k)) * ‖ρ k‖ :=
              mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = E * (sobolevGevreyWeight σ lamr s k (τ • latticeToEuclidean k) * ‖ρ k‖) := by ring
    exact pow_le_pow_left₀ (hy0 k) hle 2
  -- summability of the dominating family
  have hsummR : Summable fun k : LatticeVec d => (E * x k) ^ 2 := by
    have hmul := hρ.mul_left (E ^ 2)
    refine hmul.congr fun k => ?_
    simp only [hxdef]
    ring
  have hsummL : Summable fun k : LatticeVec d => y k ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hterm hsummR
  have hsum : ∑' k : LatticeVec d, y k ^ 2 ≤ ∑' k : LatticeVec d, (E * x k) ^ 2 :=
    Summable.tsum_le_tsum hterm hsummL hsummR
  -- unwind the two square roots
  have hRHS : E * Background.streamNormA σ lamr s τ ρ
      = Real.sqrt (∑' k : LatticeVec d, (E * x k) ^ 2) := by
    have hsplit : (∑' k : LatticeVec d, (E * x k) ^ 2)
        = E ^ 2 * ∑' k : LatticeVec d, x k ^ 2 := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k => by ring
    rw [hsplit, Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE0.le]
    rfl
  rw [hRHS]
  exact Real.sqrt_le_sqrt hsum

/-! ## `lem:P15-field`, with the stretched-exponential factor -/

/-- **`prop:P15-scattering`'s field bound, with time decay.**

    ‖𝓕[f](τ)‖_{W^{1,∞}_{z,v}} ≤ (1+τ)·C(d,σ,C_W)·e^{−g⟨τ⟩^s}·‖A(τ)ρ̂(τ)‖_{ℓ²_k}

for every `0 ≤ g ≤ λ_∞`. Identical to `Limit.field_le_streamNorm` except that the density is
punctured at `k = 0` and read at the dropped radius `λ(τ) − g` before
`Nonlinear.field_l1_le_one_bracket` is applied — which changes the field mode sum not at all
(`fieldSymbol_punctureZeroMode`) and buys the factor `e^{−g⟨τ⟩^s}`
(`streamNormA_punctured_radius_drop_le`).

The constant is **exactly** `field_le_streamNorm`'s, `scatFieldConst d P C_W`; nothing is spent.

Regime: `τ ≥ 0`, `0 ≤ g ≤ λ_∞`. The upper limit on `g` is where `λ(τ) ↓ λ_∞` enters
(`lamInf_lt_lam`); it is the ceiling on every rate this chain can produce. -/
theorem field_le_streamNorm_decay
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {τ g : ℝ} (hτ : 0 ≤ τ) (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf) :
    phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ)
      ≤ ENNReal.ofReal ((1 + τ) * (scatFieldConst d P C_W
          * (Real.exp (-(g * jbr τ ^ P.s)) * streamDensityNorm P (SD.f τ 0) τ))) := by
  classical
  have hσd : (d : ℝ) / 2 < P.sigma - 1 := half_dim_lt_sigma_sub_one P
  have hlamt : P.lamInf < lam P τ := lamInf_lt_lam P τ
  have hlam : (0 : ℝ) ≤ lam P τ - g := by linarith
  set ρ : LatticeVec d → ℂ := bareTrace (SD.f τ 0) τ with hρdef
  set ρ' : LatticeVec d → ℂ := punctureZeroMode ρ with hρ'def
  -- the punctured density is summable at the dropped radius
  have hsummρ' : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P τ - g) P.s k (τ • latticeToEuclidean k)
        * ‖ρ' k‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) (SD.hstream τ)
    have h1 : sobolevGevreyWeight P.sigma (lam P τ - g) P.s k (τ • latticeToEuclidean k)
        ≤ sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • latticeToEuclidean k) :=
      sobolevGevreyWeight_mono_lam (by linarith) _ _ _ _
    have h2 : ‖ρ' k‖ ≤ ‖ρ k‖ := norm_punctureZeroMode_le ρ k
    have h3 : sobolevGevreyWeight P.sigma (lam P τ - g) P.s k (τ • latticeToEuclidean k)
          * ‖ρ' k‖
        ≤ sobolevGevreyWeight P.sigma (lam P τ) P.s k (τ • latticeToEuclidean k) * ‖ρ k‖ := by
      refine mul_le_mul h1 h2 (norm_nonneg _) (sobolevGevreyWeight_nonneg _ _ _ _ _)
    exact pow_le_pow_left₀
      (mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)) h3 2
  obtain ⟨hsummE, hboundE⟩ :=
    Nonlinear.field_l1_le_one_bracket hσd hlam SD.hCW SD.hgamma τ W ρ' SD.hW hsummρ'
  set K : ℝ := C_W * latticeBracketConst d (P.sigma - 1)
      * Background.streamNormA P.sigma (lam P τ - g) P.s τ ρ' with hKdef
  have hK0 : 0 ≤ K := by
    have h2 : 0 < latticeBracketConst d (P.sigma - 1) := latticeBracketConst_pos hσd
    have h3 : 0 ≤ Background.streamNormA P.sigma (lam P τ - g) P.s τ ρ' :=
      Background.streamNormA_nonneg _ _ _ _ _
    have h1 := SD.hCW
    rw [hKdef]
    positivity
  -- each component of the bare field coefficient is dominated by the punctured field symbol
  have hcomp : ∀ (j : Fin d) (k : LatticeVec d),
      ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ ≤ ‖fieldSymbol W ρ' k‖ := by
    intro j k
    rw [norm_bareFieldCoeff, norm_fieldSymbol]
    by_cases hk : k = 0
    · subst hk
      have hz : ((0 : LatticeVec d) j : ℝ) = 0 := by simp
      rw [hz, abs_zero, zero_mul, zero_mul, latticeNorm_zero, zero_mul, zero_mul]
    · rw [hρ'def, punctureZeroMode_of_ne hk, ← hρdef]
      have h1 : |((k j : ℤ) : ℝ)| ≤ latticeNorm k := abs_intCast_le_latticeNorm k j
      have hW0 : (0 : ℝ) ≤ ‖W k‖ := norm_nonneg _
      have hρ0 : (0 : ℝ) ≤ ‖ρ k‖ := norm_nonneg _
      have hstep : |((k j : ℤ) : ℝ)| * ‖W k‖ ≤ latticeNorm k * ‖W k‖ :=
        mul_le_mul_of_nonneg_right h1 hW0
      exact mul_le_mul_of_nonneg_right hstep hρ0
  have hK : ∀ j : Fin d, ∑' k : LatticeVec d,
      latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ ≤ K := by
    intro j
    have hle : ∀ k : LatticeVec d,
        latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖
          ≤ latticeBracket k * ‖fieldSymbol W ρ' k‖ := by
      intro k
      rw [Nat.cast_one, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (hcomp j k) (latticeBracket_nonneg k)
    have hnn : ∀ k : LatticeVec d,
        (0 : ℝ) ≤ latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ :=
      fun k => mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
    have hsl : Summable fun k : LatticeVec d =>
        latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ :=
      Summable.of_nonneg_of_le hnn hle hsummE
    calc ∑' k : LatticeVec d,
          latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖
        ≤ ∑' k : LatticeVec d, latticeBracket k * ‖fieldSymbol W ρ' k‖ :=
          Summable.tsum_le_tsum hle hsl hsummE
      _ ≤ K := hboundE
  have hmain := phaseSupSobolevNorm_barePullbackField_le (N := 1) (W := W) (b := SD.f τ 0)
    (t := τ) (K := K) hτ hK0 (SD.hpolysumm τ) hK
  refine le_trans hmain (ENNReal.ofReal_le_ofReal ?_)
  -- spend the radius drop
  have hdrop : Background.streamNormA P.sigma (lam P τ - g) P.s τ ρ'
      ≤ Real.exp (-(g * jbr τ ^ P.s)) * streamDensityNorm P (SD.f τ 0) τ :=
    streamNormA_punctured_radius_drop_le (s_pos P).le hg0 ρ (SD.hstream τ)
  have h1τ : (0 : ℝ) ≤ 1 + τ := by linarith
  have hfmn : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hcst : (0 : ℝ) ≤ C_W * latticeBracketConst d (P.sigma - 1) := by
    have h2 : 0 < latticeBracketConst d (P.sigma - 1) := latticeBracketConst_pos hσd
    have h1 := SD.hCW
    positivity
  rw [pow_one, hKdef, scatFieldConst]
  calc (1 + τ) * (fourierModeNormalization d
        * (C_W * latticeBracketConst d (P.sigma - 1)
            * Background.streamNormA P.sigma (lam P τ - g) P.s τ ρ'))
      ≤ (1 + τ) * (fourierModeNormalization d
          * (C_W * latticeBracketConst d (P.sigma - 1)
              * (Real.exp (-(g * jbr τ ^ P.s)) * streamDensityNorm P (SD.f τ 0) τ))) := by
        gcongr
    _ = (1 + τ) * (fourierModeNormalization d * (C_W * latticeBracketConst d (P.sigma - 1))
          * (Real.exp (-(g * jbr τ ^ P.s)) * streamDensityNorm P (SD.f τ 0) τ)) := by ring

end Limit

end LandauDamping
