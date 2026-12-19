import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound

/-!
# `lem:P11-field-bound-flat` -- the repaired fibre `Θ_ε * L²` (P11 item 25)

Everything the repaired `Jeps` needs, and **nothing more**. After P11's slice-3 repair the fibre is

    Ĵ^♭_ε h_k(η) = Π_ε(k) · ∫ Θ_ε(η − ξ) ĥ_k(ξ) dξ,

whose inner factor is the bare coefficient `ĥ_k`, for which `MixedCoeffL2` supplies **only** `L²`.
So every fact about the fibre must be paid for out of `Θ_ε ∈ L²` and `ĥ_k ∈ L²` -- Cauchy-Schwarz
and nothing else.

## Why this file exists, and what it replaced

The pre-repair fibre convolved `ϑ̂_ε` against `S_ε ĥ_k`, a Gaussian times an `L²` function and
therefore **`L¹`**. That single fact (`Seps_integrable`) was the input of the whole `M008.d`/`M008.e`
derivative machinery: `contDiff_convKernel` and `integrable_smul_kernel` both take
`Integrable S`, because `KernelBounded`'s dominator is `M · ‖S‖`. `Seps_integrable`'s own docstring
records the obstruction exactly -- *"at `ε = 0` the fibre is `a k`, which is `L²` but need not be
`L¹`"* -- and the repair is precisely that degeneration.

Restoring the derivative chain would need a strictly stronger kernel class (Gaussian domination of
**every** iterated Fréchet derivative, locally uniform in the shift) and a parallel convolution
calculus for `L²` data. That was measured, priced, and **declined** at the P11 slice-3 gate: the
whole `∂^α J_ε` sub-chain has no consumer once `densityTrace_bound` is proved directly from
`norm_Jeps_le` below. See `FiberBounds.lean`'s disposal note for the four retired theorems.

## What is here

* `memLp_thetaepsHeatC` / `..._shift` and `eLpNorm_thetaepsHeatC_shift_toReal` -- `Θ_ε ∈ L²` with
  the **exact** norm `(8πε²)^{-n/4}` (P11 item 5's `sqrt_integral_thetaepsHeat_sq`);
* `integrable_thetaepsHeat_mul_fiber` -- the integrand is `L¹`, by Hölder `L²·L² ⊆ L¹`; this is
  what `Jeps_sub`'s integral split runs on;
* `norm_Jeps_le` -- **`lem:P11-field-bound-flat`**, the mode-wise Cauchy-Schwarz bound;
* `continuous_convHeat` -- continuity of the `L²` convolution, by dominated convergence with a
  **locally uniform** Gaussian dominator. This is what `densityTrace_wellDefined` now runs on;
  the old route (`contDiff_convKernel`, hence `C^∞`) is gone with the `L¹` factor.

## The locally uniform Gaussian dominator, once

`KernelBounded`'s uniform bound is useless against `L²` data. What works is the elementary
`‖η − ξ‖² ≥ ‖η₀ − ξ‖²/2 − 1` valid whenever `‖η − η₀‖ ≤ 1`, whose only content is `(u−1)² ≥ 0`:
it converts the moving Gaussian `Θ_ε(η − ·)` into a **fixed** Gaussian centred at `η₀`, at the cost
of the constant `e^{1/(4ε²)}` and half the rate. That fixed Gaussian is `L²`, so against `ĥ_k ∈ L²`
it is `L¹` and `continuousAt_of_dominated` applies.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped BigOperators ENNReal NNReal

namespace FieldTrace

noncomputable section

variable {d n : ℕ} {ε : ℝ}

/-! ## Two generic `L²` conversions -/

/-- The Bochner squared-`L²` integral is the square of the real `eLpNorm`, for any measure.

Generic form of `Wq2Aggregate.integral_norm_sq_eq_eLpNorm_toReal_sq` (which is stated on `X n`);
proved through the `L²` inner product on the `Lp` representative. -/
theorem integral_norm_sq_eq_eLpNorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ((eLpNorm f 2 μ).toReal) ^ 2 := by
  have hFf : ⇑(hf.toLp f) =ᵐ[μ] f := hf.coeFn_toLp
  have hii := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
  have h2 : (∫ x, RCLike.re (inner ℂ ((hf.toLp f) x) ((hf.toLp f) x)) ∂μ)
      = ∫ x, ‖(hf.toLp f) x‖ ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => inner_self_eq_norm_sq _))
  have hkey : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖(hf.toLp f) x‖ ^ 2 ∂μ := by
    calc ‖hf.toLp f‖ ^ 2
        = RCLike.re (inner ℂ (hf.toLp f) (hf.toLp f)) :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = ∫ x, ‖(hf.toLp f) x‖ ^ 2 ∂μ := by
          rw [L2.inner_def, ← h2]
          exact (RCLike.reCLM.integral_comp_comm hii).symm
  calc ∫ x, ‖f x‖ ^ 2 ∂μ
      = ∫ x, ‖(hf.toLp f) x‖ ^ 2 ∂μ :=
        integral_congr_ae (hFf.mono (fun x hx => by simp only [hx]))
    _ = ‖hf.toLp f‖ ^ 2 := hkey.symm
    _ = ((eLpNorm f 2 μ).toReal) ^ 2 := by rw [Lp.norm_toLp]

/-- The real `L²` norm as a square root, the shape `norm_Jeps_le` consumes. -/
theorem eLpNorm_two_toReal_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [integral_norm_sq_eq_eLpNorm_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]

/-! ## `Θ_ε ∈ L²`, with its exact norm -/

/-- A centred Gaussian of arbitrary positive rate is `L²`. Real-valued companion of
`memLp_gaussianC`, which is stated only at the rate `ε²`. -/
theorem memLp_gaussian_rate {c : ℝ} (hc : 0 < c) :
    MemLp (fun w : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖w‖ ^ 2)) 2 volume := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖w‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_gaussian_normSq (n := n) (show (0 : ℝ) < 2 * c by positivity)).congr ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **`Θ_ε ∈ L²`.** The unit-mass heat kernel of P11 item 5 is square integrable. -/
theorem memLp_thetaepsHeatC (hε : 0 < ε) :
    MemLp (fun w : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε w : ℂ)) 2 volume := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hcontR : Continuous (fun w : EuclideanSpace ℝ (Fin n) => thetaepsHeat ε w) := by
    simp only [thetaepsHeat]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_norm.pow 2).neg).div_const _))
  have hrw : (fun w : EuclideanSpace ℝ (Fin n) => thetaepsHeat ε w)
      = fun w : EuclideanSpace ℝ (Fin n) =>
          (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (4 * ε ^ 2)) * ‖w‖ ^ 2) := by
    funext w
    rw [thetaepsHeat]
    congr 1
    field_simp
  have hR : MemLp (fun w : EuclideanSpace ℝ (Fin n) => thetaepsHeat ε w) 2 volume := by
    rw [hrw]
    exact (memLp_gaussian_rate (n := n) (show (0 : ℝ) < 1 / (4 * ε ^ 2) by positivity)).const_mul _
  refine hR.of_le (Complex.continuous_ofReal.comp hcontR).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun w =>
    le_of_eq (by rw [Complex.norm_real]))

/-- The shifted kernel `ξ ↦ Θ_ε(η − ξ)` is `L²`, by translation-and-reflection invariance of
`volume` on `EuclideanSpace`. -/
theorem memLp_thetaepsHeatC_shift (hε : 0 < ε) (η : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ)) 2 volume :=
  (memLp_thetaepsHeatC (n := n) hε).comp_measurePreserving
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_sub_left η)

/-- **The exact constant of `eq:P11-field-flat`.** `‖Θ_ε(η − ·)‖_{L²} = (8πε²)^{-n/4}`,
independently of `η` -- P11 item 5's `sqrt_integral_thetaepsHeat_sq` after the shift. -/
theorem eLpNorm_thetaepsHeatC_shift_toReal (hε : 0 < ε) (η : EuclideanSpace ℝ (Fin n)) :
    (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ)) 2 volume).toReal
      = (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4) := by
  rw [eLpNorm_two_toReal_eq_sqrt (memLp_thetaepsHeatC_shift (n := n) hε η)]
  have hpt : (∫ ξ : EuclideanSpace ℝ (Fin n), ‖((thetaepsHeat ε (η - ξ) : ℝ) : ℂ)‖ ^ 2)
      = ∫ ξ : EuclideanSpace ℝ (Fin n), thetaepsHeat ε (η - ξ) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    show ‖((thetaepsHeat ε (η - ξ) : ℝ) : ℂ)‖ ^ 2 = thetaepsHeat ε (η - ξ) ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaepsHeat_nonneg hε _)]
  rw [hpt,
    integral_sub_left_eq_self (fun w : EuclideanSpace ℝ (Fin n) => thetaepsHeat ε w ^ 2)
      volume η]
  exact sqrt_integral_thetaepsHeat_sq hε

/-! ## The integrand is `L¹`, and the fibre bound -/

/-- **Hölder `L²·L² ⊆ L¹`.** The integrand of the repaired `Jeps` is integrable -- the single
fact the pre-repair chain got from `Seps_integrable` and no longer can. -/
theorem integrable_thetaepsHeat_mul_fiber (hε : 0 < ε) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) volume := by
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  exact memLp_one_iff_integrable.mp
    (MemLp.fun_mul (memLp_thetaepsHeatC_shift hε η) (memLp_fiber a ha k (hmeas k)))

/-- **`lem:P11-field-bound-flat` / `eq:P11-field-flat` -- P11 item 25.**

    ‖Ĵ^♭_ε h_k(η)‖  ≤  Π_ε(k) · (8πε²)^{-n/4} · ‖ĥ_k‖_{L²},

uniformly in `η`. Cauchy-Schwarz in `ξ` against `‖Θ_ε‖_{L²} = (8πε²)^{-n/4}`, and nothing else:
**no Sobolev embedding and no `S3Reg` bundle**. This is the statement that replaces the retired
`S3Reg`-and-Sobolev route from the fibre to the density trace. -/
theorem norm_Jeps_le (hε : 0 < ε) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)) :
    ‖Jeps ε a k η‖
      ≤ Pieps ε k * (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4)
          * (eLpNorm (a k) 2 volume).toReal := by
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hak : MemLp (a k) 2 volume := memLp_fiber a ha k (hmeas k)
  have hth : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ)) 2 volume :=
    memLp_thetaepsHeatC_shift hε η
  have hint := integrable_thetaepsHeat_mul_fiber hε a hmeas ha k η
  -- Hölder, in `ℝ≥0∞`
  have hholder :
      eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ)
          1 volume
        ≤ eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ)) 2 volume
            * eLpNorm (a k) 2 volume := by
    simpa only [smul_eq_mul, Pi.mul_def] using
      eLpNorm_smul_le_mul_eLpNorm (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
        hth.aestronglyMeasurable hak.aestronglyMeasurable
  have hL1 :
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ)
          1 volume).toReal
        = ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))]
  have hfin : eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ)) 2 volume
      * eLpNorm (a k) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top hth.eLpNorm_ne_top hak.eLpNorm_ne_top
  have hmain : ‖∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖
      ≤ (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4) * (eLpNorm (a k) 2 volume).toReal := by
    calc ‖∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖
        ≤ ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖ :=
          norm_integral_le_integral_norm _
      _ = (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) =>
              (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) 1 volume).toReal := hL1.symm
      _ ≤ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η - ξ) : ℂ)) 2 volume
              * eLpNorm (a k) 2 volume).toReal := ENNReal.toReal_mono hfin hholder
      _ = (8 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 4) * (eLpNorm (a k) 2 volume).toReal := by
          rw [ENNReal.toReal_mul, eLpNorm_thetaepsHeatC_shift_toReal hε η]
  rw [Jeps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Pieps_nonneg ε k), mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (Pieps_nonneg ε k)

/-! ## Continuity of the `L²` convolution -/

/-- **The locally uniform Gaussian dominator, in its only nontrivial line.** If `‖η − η₀‖ ≤ 1`
then `‖η − ξ‖² ≥ ‖η₀ − ξ‖²/2 − 1`; the content is the perfect square `(‖η − ξ‖ − 1)² ≥ 0`. -/
theorem normSq_sub_ge_half {η η₀ ξ : EuclideanSpace ℝ (Fin n)} (h : ‖η - η₀‖ ≤ 1) :
    ‖η₀ - ξ‖ ^ 2 / 2 - 1 ≤ ‖η - ξ‖ ^ 2 := by
  have htri : ‖η₀ - ξ‖ ≤ ‖η - ξ‖ + 1 := by
    calc ‖η₀ - ξ‖ = ‖(η₀ - η) + (η - ξ)‖ := by congr 1; abel
      _ ≤ ‖η₀ - η‖ + ‖η - ξ‖ := norm_add_le _ _
      _ ≤ 1 + ‖η - ξ‖ := by
          have : ‖η₀ - η‖ = ‖η - η₀‖ := by rw [← norm_neg]; congr 1; abel
          linarith [this ▸ h]
      _ = ‖η - ξ‖ + 1 := by ring
  nlinarith [norm_nonneg (η - ξ), norm_nonneg (η₀ - ξ), sq_nonneg (‖η - ξ‖ - 1)]

/-- **The repaired fibre is continuous**, hence `densityTrace`'s pointwise evaluation remains an
honest pointwise value (`lem:P00A-continuous-fibers`, debt `D-2`).

Dominated convergence with the locally uniform Gaussian dominator above; `L²·L² ⊆ L¹` makes that
dominator integrable. **The old route through `contDiff_convKernel` is unavailable** -- it needs
`Integrable (a k)`, which the repair destroys -- so this proves continuity only, not `C^∞`. -/
theorem continuous_convHeat (hε : 0 < ε) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) :
    Continuous (fun η : EuclideanSpace ℝ (Fin n) =>
      ∫ ξ : EuclideanSpace ℝ (Fin n), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) := by
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hA : (0 : ℝ) < (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hak : MemLp (a k) 2 volume := memLp_fiber a ha k (hmeas k)
  rw [continuous_iff_continuousAt]
  intro η₀
  set C : ℝ := (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (1 / (4 * ε ^ 2)) with hC
  have hCpos : 0 < C := by positivity
  -- the dominating function: a *fixed* Gaussian centred at `η₀`, times the `L²` fibre
  have hgauss : MemLp
      (fun ξ : EuclideanSpace ℝ (Fin n) => C * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2))
      2 volume := by
    have hbase : MemLp
        (fun w : EuclideanSpace ℝ (Fin n) => Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2)) 2 volume :=
      memLp_gaussian_rate (n := n) (show (0 : ℝ) < 1 / (8 * ε ^ 2) by positivity)
    exact (hbase.comp_measurePreserving
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_sub_left η₀)).const_mul C
  have hbound_int : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin n) =>
        C * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2) * ‖a k ξ‖) volume := by
    exact memLp_one_iff_integrable.mp (MemLp.fun_mul hgauss hak.norm)
  refine continuousAt_of_dominated ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall (fun η => ?_)
    have hcontR : Continuous
        (fun ξ : EuclideanSpace ℝ (Fin n) => ((thetaepsHeat ε (η - ξ) : ℝ) : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      simp only [thetaepsHeat]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _))
    exact hcontR.aestronglyMeasurable.mul (hmeas k)
  · refine Filter.eventually_iff_exists_mem.mpr
      ⟨Metric.closedBall η₀ 1, Metric.closedBall_mem_nhds η₀ one_pos, fun η hη => ?_⟩
    have hdist : ‖η - η₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hη
    refine Filter.Eventually.of_forall (fun ξ => ?_)
    have hkey : ‖η₀ - ξ‖ ^ 2 / 2 - 1 ≤ ‖η - ξ‖ ^ 2 := normSq_sub_ge_half hdist
    have hexp : Real.exp (-(‖η - ξ‖ ^ 2) / (4 * ε ^ 2))
        ≤ Real.exp (1 / (4 * ε ^ 2)) * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h4 : (0 : ℝ) < 4 * ε ^ 2 := by positivity
      rw [div_le_iff₀ h4]
      have hrhs : (1 / (4 * ε ^ 2) + -(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2) * (4 * ε ^ 2)
          = 1 - ‖η₀ - ξ‖ ^ 2 / 2 := by
        field_simp
        ring
      rw [hrhs]
      linarith [hkey]
    have hthbound : thetaepsHeat ε (η - ξ)
        ≤ C * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2) := by
      rw [thetaepsHeat, hC]
      calc (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(‖η - ξ‖ ^ 2) / (4 * ε ^ 2))
          ≤ (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2)
              * (Real.exp (1 / (4 * ε ^ 2))
                  * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp hA.le
        _ = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (1 / (4 * ε ^ 2))
              * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2) := by ring
    calc ‖(thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖
        = thetaepsHeat ε (η - ξ) * ‖a k ξ‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (thetaepsHeat_nonneg hε _)]
      _ ≤ C * Real.exp (-(1 / (8 * ε ^ 2)) * ‖η₀ - ξ‖ ^ 2) * ‖a k ξ‖ :=
          mul_le_mul_of_nonneg_right hthbound (norm_nonneg _)
  · refine Filter.Eventually.of_forall (fun ξ => ?_)
    have hcont : Continuous
        (fun η : EuclideanSpace ℝ (Fin n) => ((thetaepsHeat ε (η - ξ) : ℝ) : ℂ) * a k ξ) := by
      refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const
      simp only [thetaepsHeat]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const _))
    exact hcont.continuousAt

end

end FieldTrace
