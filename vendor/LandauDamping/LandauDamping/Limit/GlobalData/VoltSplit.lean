import LandauDamping.Limit.GlobalData.VoltFields
import LandauDamping.Limit.GlobalData.TimeReg

/-!
# P23 Layer I item I2, part 1 — the five analytic slots of `Density.Hnl_eq_THL_add_Tnl`

`Density.Hnl_eq_THL_add_Tnl` (`Gevrey/Density/BootstrapImprovement/Split.lean`) splits the
nonlinear source into `T_HL + T_nl` **from five named hypotheses** — `hsum`, `hxiHL`, `hxiNL`,
`htauHL`, `htauNL` — and its own module docstring says why they are hypotheses there:

> Decision gate G2, branch (a). … nothing in the landed tree currently produces the dominating
> function `S(τ,ξ)`.

At the **regularized** density that dominating function is free, and this module produces it. One
idea: `Π_ε` gives the `ℓ`-sum finite support, so every one of the five slots is a *finite* sum of
Gaussian-dominated terms and the two engines of `Limit/Profile/VolterraIntegrability/Clauses.lean`
close all of them.

## The three mechanisms, in the order they are spent

1. **Finite support.** `Density.nlSummand`'s field factor is
   `CylinderFourier.fieldSymbol W (ρ̂ τ) ℓ`, and at the density trace of a coefficient family that
   is `FieldTrace.fieldCoeff ε W (b τ) τ ℓ` (item I1's `Limit.nlSummand_eq_regQuad_term`), which
   vanishes off `Limit.regModes` (`Limit.fieldCoeff_eq_zero_of_not_mem_regModes`). So the `tsum`
   over `ℓ ≠ 0` is a `Finset.sum` over `(regModes hε).subtype (· ≠ 0)` — with no summability
   hypothesis, which is the `hsum` slot.
2. **The Gaussian gain.** The outer regularizer of the flat decomposition is
   `r(k,ξ) = Π_ε(k)·σ_ε(k,ξ)`, and `σ_ε(k,ξ)` pays for the one power of `ξ` that the streaming
   symbol `i(ξ − τk)` costs — `Limit.sepsSymbol_mul_norm_shift_le`. So `r·∑_{ℓ≠0} c_ℓ·(ℓ-summand)`
   is bounded by `Limit.volterraNlBound` **uniformly in `ξ` and `k`**, for any contraction `c`.
   This is the same constant `Limit.norm_regQuad_le_envBound` produces, and for the same reason.
3. **Measurability, not continuity.** The region indicator `Density.indHL` is the indicator of an
   *open* set in `(τ, ξ)` — `HLregion` is a strict inequality between two continuous functions —
   hence measurable, but not continuous. That is why
   `Limit.integrable_thetaepsHeat_shift_mul` and `Limit.integrable_prod_thetaepsHeat_mul` now take
   `Measurable` hypotheses: the weakening is recorded on those two declarations and is what lets
   the indicator halves reuse the landed engines instead of duplicating them.

## Why one theorem serves both regions

`hxiHL`/`htauHL` and `hxiNL`/`htauNL` differ only in which indicator multiplies the summand, and
both indicators are contractions. `Limit.split_integrability_of_solution` is therefore stated at an
abstract coefficient family `c` with `‖c τ ξ ℓ‖ ≤ 1` and joint measurability, and item I2
instantiates it twice. Nothing about the `HL` geometry is used anywhere in this module beyond
`Density.norm_indHL_le_one` and the openness of the region.

## Interval and regime

`0 ≤ t`, every `0 < ε`, every `q₀ > d`, `C_W > 0`, `γ ≥ 1`, a potential obeying `ass:P00-potential`,
a solution carrying the pointwise envelope `Limit.EnvBound q₀ (Sb s) (S.a s 0)` with a
window-bounded budget (`hSloc`) and jointly continuous fibres (`hcont`, P23 item H1). The
`ξ`-clauses hold at **every** `τ ∈ Set.Ioc 0 t`, as the landed hypothesis asks, not merely a.e.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, `lem:P13-split` — the analytic side
conditions of the split identity. This module states no mathematics of the source's own and carries
no source label; its content is the licence discharge for `Density.Hnl_eq_THL_add_Tnl`.

## Main theorems

* `nlSummand_eq_zero_of_not_mem_regModes`, `tsum_nlSummand_mul_eq_finsetSum`,
  `summable_norm_nlSummand` — the finite-support mechanism and the `hsum` slot.
* `norm_nlSummand_le_envBound`, `norm_flatSymbol_mul_tsum_nlSummand_le` — the uniform bound.
* `continuous_nlSummand_of_envBound` — the `ℓ`-summand is jointly continuous in `(τ, ξ)`.
* `measurableSet_HLregion_prod`, `measurable_indHL_prod`, `measurable_indNotHL_prod` — the region
  indicators are measurable in `(ξ, τ)`.
* `split_integrability_of_solution` — the four integrability slots, at any contraction.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The finite-support mechanism -/

/-- **Off `Limit.regModes` the `ℓ`-summand vanishes.** The field factor of `Density.nlSummand` is
`FieldTrace.fieldCoeff` at the density trace (item I1), and `Π_ε` kills it above the cutoff.

Faithfulness: exact — the only hypothesis is `0 < ε`, which is what makes `regModes` finite. -/
theorem nlSummand_eq_zero_of_not_mem_regModes {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (τ : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) {l : {l : LatticeVec d // l ≠ 0}}
    (hl : l.1 ∉ regModes (d := d) hε) :
    Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l = 0 := by
  rw [nlSummand_eq_regQuad_term]
  have hz : ∀ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j = 0 :=
    fun j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (b τ) τ hl j
  simp only [hz, zero_mul, Finset.sum_const_zero]

/-- **The punctured lattice `tsum` is a `Finset.sum`** at `0 < ε`, for any coefficient family `c`.
This is the `hsum` slot's mechanism and the one that lets every later step be a finite sum. -/
theorem tsum_nlSummand_mul_eq_finsetSum {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (τ : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) (c : {l : LatticeVec d // l ≠ 0} → ℂ) :
    (∑' l : {l : LatticeVec d // l ≠ 0},
        c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l)
      = ∑ l ∈ (regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0),
          c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l := by
  classical
  refine tsum_eq_sum fun l hl => ?_
  have hnot : l.1 ∉ regModes (d := d) hε := fun h => hl (Finset.mem_subtype.mpr h)
  rw [nlSummand_eq_zero_of_not_mem_regModes hε W b τ k ξ hnot, mul_zero]

/-- **`Density.Hnl_eq_THL_add_Tnl`'s `hsum` slot, discharged.** The `ℓ`-summand has finite support,
so its norm is summable with no hypothesis on the potential, the datum or the time.

This is P23 item G4's observation (`MATH-P23-assP08R-free-at-regularized-density`) applied to the
reaction summand rather than to the weighted density. -/
theorem summable_norm_nlSummand {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (b : ℝ → MixedCoeffField d d) (τ : ℝ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      ‖Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖ := by
  classical
  refine summable_of_ne_finset_zero
    (s := (regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0)) fun l hl => ?_
  have hnot : l.1 ∉ regModes (d := d) hε := fun h => hl (Finset.mem_subtype.mpr h)
  rw [nlSummand_eq_zero_of_not_mem_regModes hε W b τ k ξ hnot, norm_zero]

/-! ## The uniform bound -/

/-- **One `ℓ`-summand, bounded by the two envelope legs and one power of the streaming symbol.**

`‖(ℓ-summand)‖ ≤ d·C_W·S²·‖ξ − τk‖`, uniformly in `ℓ` and `k`. Same three factors as
`Limit.norm_regQuad_le_envBound`'s inner estimate — `d` components, a field coefficient (`≤ C_W·S`)
against the streaming symbol (`≤ ‖ξ − τk‖`), a Gaussian symbol (`≤ 1`) and the datum (`≤ S`). -/
theorem norm_nlSummand_le_envBound {ε q0 C_W gamma Sv : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (b : ℝ → MixedCoeffField d d) {τ : ℝ} (henv : EnvBound q0 Sv (b τ))
    (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d))
    (l : {l : LatticeVec d // l ≠ 0}) :
    ‖Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
      ≤ (d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖ := by
  classical
  have hS0 : (0 : ℝ) ≤ Sv := henv.nonneg
  have hCWS : (0 : ℝ) ≤ C_W * Sv := mul_nonneg hCW.le hS0
  have hDv : (0 : ℝ) ≤ (d : ℝ) * (C_W * Sv) * ‖ξ - τ • latticeToEuclidean k‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hCWS) (norm_nonneg _)
  -- the streaming symbol, componentwise
  have hdt : ∀ j : Fin d,
      ‖Nonlinear.dtSymbol τ k ξ j‖ ≤ ‖ξ - τ • latticeToEuclidean k‖ := by
    intro j
    rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have h := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin d => ℝ)
      (ξ - τ • latticeToEuclidean (d := d) k) j
    rwa [Real.norm_eq_abs] at h
  -- the inner component sum
  have hinner : ‖∑ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j‖
      ≤ (d : ℝ) * (C_W * Sv) * ‖ξ - τ • latticeToEuclidean k‖ := by
    have hb : ∀ j : Fin d, ‖fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j‖
        ≤ C_W * Sv * ‖ξ - τ • latticeToEuclidean k‖ := by
      intro j
      rw [norm_mul]
      exact mul_le_mul (norm_fieldCoeff_le_of_envBound hε hq0 hCW hgam W hW henv τ l.1 j)
        (hdt j) (norm_nonneg _) hCWS
    calc ‖∑ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j‖
        ≤ ∑ j : Fin d, ‖fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, C_W * Sv * ‖ξ - τ • latticeToEuclidean k‖ :=
          Finset.sum_le_sum fun j _ => hb j
      _ = (d : ℝ) * (C_W * Sv) * ‖ξ - τ • latticeToEuclidean k‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- the shifted Gaussian symbol and the shifted datum
  have hsig : ‖((sepsSymbol ε (k - l.1) (ξ - τ • latticeToEuclidean l.1) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg ε (k - l.1) (ξ - τ • latticeToEuclidean l.1))]
    exact sepsSymbol_le_one ε _ _
  have hbb : ‖b τ (k - l.1) (ξ - τ • latticeToEuclidean l.1)‖ ≤ Sv := henv.norm_le hq0 _ _
  rw [nlSummand_eq_regQuad_term, norm_mul, norm_mul]
  calc ‖∑ j : Fin d, fieldCoeff ε W (b τ) τ l.1 j * Nonlinear.dtSymbol τ k ξ j‖
          * ‖((sepsSymbol ε (k - l.1) (ξ - τ • latticeToEuclidean l.1) : ℝ) : ℂ)‖
          * ‖b τ (k - l.1) (ξ - τ • latticeToEuclidean l.1)‖
      ≤ ((d : ℝ) * (C_W * Sv) * ‖ξ - τ • latticeToEuclidean k‖) * 1 * Sv := by
        refine mul_le_mul (mul_le_mul hinner hsig (norm_nonneg _) hDv) hbb (norm_nonneg _) ?_
        rw [mul_one]
        exact hDv
    _ = (d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖ := by ring

/-- **The flat outer regularizer times the whole `ℓ`-sum, bounded by `Limit.volterraNlBound`** —
uniformly in `ξ` and in `k`, and for **any** contraction `c` (in particular for either region
indicator, and for `c = 1`).

The Gaussian gain `σ_ε(k,ξ)·‖ξ − τk‖ ≤ (1 + |τ|)ε⁻¹` (`Limit.sepsSymbol_mul_norm_shift_le`) is what
turns the linear growth of the streaming symbol into the constant. -/
theorem norm_flatSymbol_mul_tsum_nlSummand_le {ε q0 C_W gamma Sv : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (b : ℝ → MixedCoeffField d d) {τ : ℝ} (henv : EnvBound q0 Sv (b τ))
    (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d))
    (c : {l : LatticeVec d // l ≠ 0} → ℂ) (hc : ∀ l, ‖c l‖ ≤ 1) :
    ‖((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
        * ∑' l : {l : LatticeVec d // l ≠ 0},
            c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
      ≤ volterraNlBound d hε C_W Sv τ := by
  classical
  have hS0 : (0 : ℝ) ≤ Sv := henv.nonneg
  have hA0 : (0 : ℝ) ≤ (d : ℝ) * (C_W * Sv) * Sv :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hCW.le hS0)) hS0
  have hcard0 : (0 : ℝ) ≤ ((regModes (d := d) hε).card : ℝ) := Nat.cast_nonneg _
  -- one summand, weighted by the contraction
  have hterm : ∀ l : {l : LatticeVec d // l ≠ 0},
      ‖c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
        ≤ (d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖ := by
    intro l
    rw [norm_mul]
    calc ‖c l‖ * ‖Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
        ≤ 1 * ((d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖) :=
          mul_le_mul (hc l)
            (norm_nlSummand_le_envBound hε hq0 hCW hgam W hW b henv k ξ l)
            (norm_nonneg _) zero_le_one
      _ = (d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖ := one_mul _
  -- the whole (finite) sum
  have hsum : ‖∑' l : {l : LatticeVec d // l ≠ 0},
        c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
      ≤ ((regModes (d := d) hε).card : ℝ)
          * ((d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖) := by
    rw [tsum_nlSummand_mul_eq_finsetSum hε W b τ k ξ c]
    have hcards : (((regModes (d := d) hε).subtype
        (fun l : LatticeVec d => l ≠ 0)).card : ℝ) ≤ ((regModes (d := d) hε).card : ℝ) := by
      exact_mod_cast le_trans (le_of_eq (Finset.card_subtype _ _)) (Finset.card_filter_le _ _)
    calc ‖∑ l ∈ (regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0),
            c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
        ≤ ∑ l ∈ (regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0),
            ‖c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _l ∈ (regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0),
            (d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖ :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = (((regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0)).card : ℝ)
            * ((d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((regModes (d := d) hε).card : ℝ)
            * ((d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖) := by
          have hnn : (0 : ℝ) ≤ (d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖ :=
            mul_nonneg hA0 (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right hcards hnn
  -- the mode cutoff is a contraction, and the Gaussian symbol pays for the streaming symbol
  have hr : ‖((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)‖ ≤ sepsSymbol ε k ξ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Pieps_nonneg ε k) (sepsSymbol_nonneg ε k ξ))]
    calc Pieps ε k * sepsSymbol ε k ξ ≤ 1 * sepsSymbol ε k ξ :=
          mul_le_mul_of_nonneg_right (Pieps_le_one ε k) (sepsSymbol_nonneg ε k ξ)
      _ = sepsSymbol ε k ξ := one_mul _
  rw [norm_mul, volterraNlBound]
  calc ‖((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)‖
          * ‖∑' l : {l : LatticeVec d // l ≠ 0},
              c l * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
      ≤ sepsSymbol ε k ξ * (((regModes (d := d) hε).card : ℝ)
          * ((d : ℝ) * (C_W * Sv) * Sv * ‖ξ - τ • latticeToEuclidean k‖)) :=
        mul_le_mul hr hsum (norm_nonneg _) (sepsSymbol_nonneg ε k ξ)
    _ = ((regModes (d := d) hε).card : ℝ) * ((d : ℝ) * (C_W * Sv) * Sv)
          * (sepsSymbol ε k ξ * ‖ξ - τ • latticeToEuclidean k‖) := by ring
    _ ≤ ((regModes (d := d) hε).card : ℝ) * ((d : ℝ) * (C_W * Sv) * Sv)
          * ((1 + |τ|) * ε⁻¹) := by
        refine mul_le_mul_of_nonneg_left (sepsSymbol_mul_norm_shift_le hε τ k ξ) ?_
        exact mul_nonneg hcard0 hA0

/-! ## Joint continuity of one `ℓ`-summand -/

/-- **The `ℓ`-summand is jointly continuous in `(τ, ξ)`** at a solution-shaped coefficient family.

Item I1 rewrites it into `Limit.regQuad_apply`'s spelling, after which every factor is one of the
factors `Limit.continuous_regQuad_of_envBound` already handles: the field coefficient (continuous in
`τ` alone, through the density trace), the streaming symbol, the shifted Gaussian symbol and the
datum at the sheared argument. -/
theorem continuous_nlSummand_of_envBound {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    (k : LatticeVec d) (l : {l : LatticeVec d // l ≠ 0}) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b p.1 k p.2 l := by
  classical
  have hcoord : ∀ j : Fin d,
      Continuous fun v : EuclideanSpace ℝ (Fin d) => ((v j : ℝ) : ℂ) := by
    intro j
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)
  have hrw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b p.1 k p.2 l)
      = fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          (∑ j : Fin d, fieldCoeff ε W (b p.1) p.1 l.1 j * Nonlinear.dtSymbol p.1 k p.2 j)
            * ((sepsSymbol ε (k - l.1) (p.2 - p.1 • latticeToEuclidean l.1) : ℝ) : ℂ)
            * b p.1 (k - l.1) (p.2 - p.1 • latticeToEuclidean l.1) := by
    funext p
    exact nlSummand_eq_regQuad_term ε W b p.1 k p.2 l
  rw [hrw]
  have hshiftl : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.2 - p.1 • latticeToEuclidean (d := d) l.1 :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hshiftk : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      p.2 - p.1 • latticeToEuclidean (d := d) k :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hdt : ∀ j : Fin d, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      Nonlinear.dtSymbol p.1 k p.2 j := by
    intro j
    simp only [Nonlinear.dtSymbol_apply]
    exact continuous_const.mul ((hcoord j).comp hshiftk)
  refine Continuous.mul (Continuous.mul ?_ ?_) ?_
  · refine continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_fieldCoeff_of_envBound hε hd W henv hSloc hcont l.1 j).comp
      continuous_fst).mul (hdt j)
  · exact Complex.continuous_ofReal.comp (continuous_sepsSymbol_comp ε (k - l.1) hshiftl)
  · exact (hcont (k - l.1)).comp (continuous_fst.prodMk hshiftl)

/-! ## The region indicators are measurable -/

/-- **`Density.HLregion` is open in `(τ, ξ)`**, hence measurable: it is a strict inequality between
two continuous functions of `(τ, ξ)` (`CylinderFourier.continuous_mixedBracket` at the sheared
arguments). This is the whole reason the split clauses are *measurability* statements and not
continuity ones. -/
theorem measurableSet_HLregion_prod (k l : LatticeVec d) :
    MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) | Density.HLregion k l p.1 p.2} := by
  have hlo : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      mixedBracket (k - l) (p.2 - p.1 • latticeToEuclidean l) :=
    (continuous_mixedBracket (k - l)).comp
      (continuous_snd.sub (continuous_fst.smul continuous_const))
  have hhi : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      (1 / 2 : ℝ) * mixedBracket l (p.1 • latticeToEuclidean l) :=
    continuous_const.mul
      ((continuous_mixedBracket l).comp (continuous_fst.smul continuous_const))
  exact measurableSet_lt hlo.measurable hhi.measurable

/-- The `HL` indicator, measurable in `(τ, ξ)`. -/
theorem measurable_indHL_prod (k l : LatticeVec d) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => Density.indHL k l p.1 p.2 := by
  classical
  have hrw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Density.indHL k l p.1 p.2)
      = Set.indicator {p : ℝ × EuclideanSpace ℝ (Fin d) | Density.HLregion k l p.1 p.2}
          (1 : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) := by
    funext p
    simp only [Density.indHL, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  rw [hrw]
  exact measurable_one.indicator (measurableSet_HLregion_prod k l)

/-- The complementary indicator, measurable in `(τ, ξ)`. -/
theorem measurable_indNotHL_prod (k l : LatticeVec d) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => Density.indNotHL k l p.1 p.2 := by
  classical
  have hrw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Density.indNotHL k l p.1 p.2)
      = Set.indicator {p : ℝ × EuclideanSpace ℝ (Fin d) | Density.HLregion k l p.1 p.2}ᶜ
          (1 : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) := by
    funext p
    simp only [Density.indNotHL, Set.indicator_apply, Set.mem_compl_iff, Set.mem_setOf_eq,
      Pi.one_apply]
  rw [hrw]
  exact measurable_one.indicator (measurableSet_HLregion_prod k l).compl

/-! ## The four integrability slots -/

/-- **The `Θ`-free part of the flat integrand is jointly measurable in `(τ, ξ)`**, at any jointly
measurable coefficient family `c`: the lattice `tsum` is a finite sum
(`Limit.tsum_nlSummand_mul_eq_finsetSum`), and each term is (measurable coefficient) times (a
continuous Gaussian symbol times a jointly continuous summand).

The heat kernel is deliberately **not** part of this statement: the two engines of
`Limit/Profile/VolterraIntegrability/Clauses.lean` supply it themselves. -/
theorem measurable_flatNlSum {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    (k : LatticeVec d)
    (c : ℝ → EuclideanSpace ℝ (Fin d) → {l : LatticeVec d // l ≠ 0} → ℂ)
    (hcmeas : ∀ l : {l : LatticeVec d // l ≠ 0},
      Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => c p.1 p.2 l) :
    Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ((Pieps ε k * sepsSymbol ε k p.2 : ℝ) : ℂ)
        * ∑' l : {l : LatticeVec d // l ≠ 0},
            c p.1 p.2 l
              * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b p.1 k p.2 l := by
  classical
  have hrw : (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        ((Pieps ε k * sepsSymbol ε k p.2 : ℝ) : ℂ)
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              c p.1 p.2 l
                * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b p.1 k p.2 l)
      = fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
          ∑ l ∈ (regModes (d := d) hε).subtype (fun l : LatticeVec d => l ≠ 0),
            c p.1 p.2 l * (((Pieps ε k * sepsSymbol ε k p.2 : ℝ) : ℂ)
              * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b p.1 k p.2 l) := by
    funext p
    rw [tsum_nlSummand_mul_eq_finsetSum hε W b p.1 k p.2 (c p.1 p.2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hrw]
  refine Finset.measurable_sum _ fun l _ => ?_
  refine (hcmeas l).mul (Measurable.mul ?_ ?_)
  · exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_sepsSymbol_comp ε k continuous_snd))).measurable
  · exact (continuous_nlSummand_of_envBound hε hd W henv hSloc hcont k l).measurable

/-- **P23 item I2, part 1 — the four integrability slots of `Density.Hnl_eq_THL_add_Tnl`,
discharged at a `Limit.RegProfileSolution` carrying the barrier envelope.**

The two conjuncts are the `ξ`-slot (`hxiHL`/`hxiNL`, at **every** `τ` in the window) and the
`τ`-slot (`htauHL`/`htauNL`), at an abstract contraction `c`; item I2 instantiates them at
`Density.indHL` and at `Density.indNotHL`.

Faithfulness: exact — the conjuncts are the landed hypotheses verbatim, with the outer regularizer
at the flat pinning `r(k,ξ) = Π_ε(k)σ_ε(k,ξ)` and the density at the solution's own trace. -/
theorem split_integrability_of_solution {ε q0 C_W gamma : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d)
    (c : ℝ → EuclideanSpace ℝ (Fin d) → {l : LatticeVec d // l ≠ 0} → ℂ)
    (hcmeas : ∀ l : {l : LatticeVec d // l ≠ 0},
      Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) => c p.1 p.2 l)
    (hcnorm : ∀ (τ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (l : {l : LatticeVec d // l ≠ 0}),
      ‖c τ ξ l‖ ≤ 1) :
    (∀ τ ∈ Set.Ioc (0 : ℝ) t,
        Integrable fun ξ : EuclideanSpace ℝ (Fin d) =>
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * ((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                c τ ξ l
                  * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l)
      ∧ IntegrableOn (fun τ : ℝ => ∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * ((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                c τ ξ l
                  * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l)
        (Set.Ioc 0 t) := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  obtain ⟨M, hM⟩ := hSloc t
  have hwin : ∀ τ ∈ Set.Ioc (0 : ℝ) t, Sb τ ≤ M := by
    intro τ hτ
    exact hM τ (by rw [abs_of_pos hτ.1]; exact hτ.2)
  -- the `Θ`-free part: jointly measurable, and bounded on the window by one constant
  have hmeas := measurable_flatNlSum hε hd W henv hSloc hcont k c hcmeas
  have hbd : ∀ τ ∈ Set.Ioc (0 : ℝ) t, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              c τ ξ l
                * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l‖
        ≤ volterraNlBound d hε C_W M t := by
    intro τ hτ ξ
    refine le_trans (norm_flatSymbol_mul_tsum_nlSummand_le hε hq0 hCW hgam W hW b (henv τ) k ξ
      (c τ ξ) (hcnorm τ ξ)) ?_
    refine volterraNlBound_le hε hCW.le (henv τ).nonneg (hwin τ hτ) ?_
    rw [abs_of_pos hτ.1, abs_of_nonneg ht]
    exact hτ.2
  -- the landed hypothesis reads `(Θ · r) · ∑`; both engines produce `Θ · (r · ∑)`
  refine ⟨fun τ hτ => ?_, ?_⟩
  · -- ⚠ two-step: build the composite first and `exact` it, never `.comp` against the expected
    -- type — the flexible-flexible unification unfolds `Density.nlSummand` through its `tsum`
    -- (`Limit/Profile/VolterraIntegrability/Clauses.lean`'s measured warning).
    have hpair : Measurable fun ξ : EuclideanSpace ℝ (Fin d) =>
        ((τ, ξ) : ℝ × EuclideanSpace ℝ (Fin d)) :=
      measurable_const.prodMk measurable_id
    have hfib0 := hmeas.comp hpair
    have hfib : Measurable fun ξ : EuclideanSpace ℝ (Fin d) =>
        ((Pieps ε k * sepsSymbol ε k ξ : ℝ) : ℂ)
          * ∑' l : {l : LatticeVec d // l ≠ 0},
              c τ ξ l
                * Density.nlSummand ε W (fun s k' => densityTrace ε (b s) s k') b τ k ξ l :=
      hfib0
    refine (integrable_thetaepsHeat_shift_mul hε (t • latticeToEuclidean k) hfib
      (C := volterraNlBound d hε C_W M t) (fun ξ => hbd τ hτ ξ)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    exact (mul_assoc _ _ _).symm
  · have hprod := integrable_prod_thetaepsHeat_mul hε (t • latticeToEuclidean k) hmeas
      (C := volterraNlBound d hε C_W M t) hbd
    refine hprod.integral_prod_right.congr (Filter.Eventually.of_forall fun τ => ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => (mul_assoc _ _ _).symm)

end

end Limit

end LandauDamping
