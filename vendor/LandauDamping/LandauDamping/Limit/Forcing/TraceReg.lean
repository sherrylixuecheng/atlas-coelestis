import LandauDamping.Limit.Forcing.TraceR
import LandauDamping.Gevrey.Density.InitialNb

/-!
# P22 Layer B items B4–B5 — `eq:P08-T` at the **regularized** density trace

`Limit/Forcing/Trace.lean` proves the density-energy trace bound `eq:P08-T` at the **bare** trace
`Limit.bareTrace`, and `Limit/Forcing/TraceR.lean` packages it as `Limit.traceR`. Both bypass
`MATH-P08-trace`'s obstruction (b) — the uniform-in-`ε` `θ̂_ε` transfer — rather than solving it.
**This module solves it.**

## What is proved here

`Limit.streamNormA_densityTrace_le_enerFun_uniform` is `eq:P08-T` at
`FieldTrace.densityTrace ε (a 0) t`, i.e. at the trace of `J_ε f_ε` that the source's `ρ_ε`
actually is, with a constant `Limit.CTreg` that is **free of `ε`** and **uniform in `t ≥ 0`**,
for every `0 < ε ≤ 1`.

`Limit.traceRreg` is the corresponding density scalar `𝖱` and `Limit.traceRreg_le_enerFun` the
`GlobalData09.hTr` slot at it.

## Why the uniform-in-`ε` bound holds, and where each ingredient comes from

The regularized trace is `ρ̂_ε(t,k) = Π_ε(k)·∫Θ_ε(tk − ξ)â_0(k,ξ)dξ`
(`FieldTrace.densityTrace`, `FieldTrace.Jeps`), so the whole content is a **pointwise** transfer of
the Gevrey weight across the smearing, mode by mode:

    Ψ(k,tk)·|ρ̂_ε(t,k)|  ≤  2^{σ/2}·Γ_*(σ,λ(t),s)·sup_ξ (Ψ(k,ξ)|â_0(k,ξ)|).

That is exactly the landed `LandauDamping.Density.sup_conv_le_of_symbol_le` (`lem:P11-Jsup`, P11
item 12) at the bounded symbol `m := Π_ε` — `FieldTrace.Pieps_le_one` is what makes the cutoff
admissible, and it is used for nothing else. Its two ingredients are the Peetre weight split
`lem:P11-symbol-split` (the `2^{σ/2}`) and the Gevrey-weighted heat-kernel absorption
`FieldTrace.integral_thetaepsHeat_mul_gevrey_le` (`lem:P11-heat`, the `Γ_*`), and **the second is
where `0 < ε ≤ 1` is spent and where the uniformity in `ε` comes from**: the substitution `w = εy`
strips every `ε` out of the kernel's prefactor and out of its Gaussian, `⟨εy⟩ ≤ ⟨y⟩` needs `ε ≤ 1`,
and the `ε`-free majorant is finite because a Gaussian beats a stretched exponential
(`FieldTrace.gaussAbsorptionBound`, built from `GevreyScalarInequalities.supGevrey` — the fact
`PROM-P20-gaussian-gevrey` names). So `Γ_*(σ,μ,s)` does not depend on `ε` at all, and
`∫Θ_ε = 1` is not what is used: absorbing the weight costs `Γ_*`, not `1`.

Summing the pointwise bound in `ℓ²(k)` against `FieldTrace.tsum_fiber_sup_le` (`lem:P11-sup`) is
then the same three `ℝ≥0∞` moves `Limit/Forcing/Trace.lean` makes at the bare trace; the only new
step is that the constant now carries `Γ_*`, whose `t`-uniformity is
`FieldTrace.GammaStar_mono_mu` at `λ(t) ≤ λ(0)`, beside `FieldTrace.Csup_mono_mu`'s.

**`GammaStar_mono_mu` moved to `Base/GevreySymbol/GaussAbsorption.lean` on 2026-09-11**
(`HYG-P22-gammastar-mono-mu`, closed): it is a statement about `FieldTrace.GammaStar` and nothing
else, it belongs beside `GammaStar_pos` whose `bddAbove_range_gevreyGaussProfile` it reuses, and
R11 Part A is the second consumer the entry predicted.

## `ε ≤ 1` is not a real cost

It is a genuinely new hypothesis relative to P21's `hTr`, which was `ε`-free. It is implied by
`GlobalData13.heps_le : ε ≤ Density.eps1 P C_R γ C_W' G₀`, because
`Density.eps1 = min 1 (…)` (`eq:P11-eps1`) — so every consumer that has a `GlobalData13` has it for
free, by `min_le_left`.

## What this retires

All three of `Limit.traceR`'s disclosed departures from `eq:P09-Rfun` are gone at
`Limit.traceRreg`: the trace is **regularized** (this module), the Sobolev order is the source's
own `σ` and the mode sum is over the punctured lattice `ℤ^d_*` (both inherited from
`Limit.traceRof`, GATE P22-A and `DEC-P21-zero-mode`). `MATH-P08-trace` clause (b) is **discharged,
not bypassed**, and `DEC-P22-regularized-density`'s owed half is delivered.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `eq:P08-T` (the trace bound (T)), and
`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-Rfun` (the density scalar).
-/

namespace LandauDamping

namespace Limit

open Background CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## B4b — the constant `C_T^reg` -/

/-- **The `ε`-free, `t`-uniform constant of `eq:P08-T` at the regularized trace.**

    C_T^reg(d,q,P) = 2^{σ/2} · Γ_*(d, σ, λ(0), s) · C_sup(d, q, λ(0), s, σ+1). -/
def CTreg (d q : ℕ) (P : LDParameters d) : ℝ :=
  2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P 0) P.s
    * Csup d q (lam P 0) P.s (P.sigma + 1)

theorem CTreg_pos (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) : 0 < CTreg d q P := by
  have h2 : (0 : ℝ) < 2 ^ (P.sigma / 2) := Real.rpow_pos_of_pos two_pos _
  have hG : (0 : ℝ) < GammaStar d P.sigma (lam P 0) P.s :=
    GammaStar_pos (sigma_nonneg P) (lam_pos P 0).le (s_pos P) (by linarith [s_le_one P])
  have hC : (0 : ℝ) < Csup d q (lam P 0) P.s (P.sigma + 1) :=
    Csup_pos d q hq (lam P 0) P.s (P.sigma + 1)
  rw [CTreg]
  positivity

theorem CTreg_nonneg (d q : ℕ) (P : LDParameters d) (hq : d < 2 * q) : 0 ≤ CTreg d q P :=
  (CTreg_pos d q P hq).le

/-! ## B4c — the smeared modulus is integrable, from the energy hypothesis alone -/

/-- **Each fibre of a Gevrey-`L²` coefficient field is `L²` unweighted.** -/
theorem memLp_two_norm_of_weighted_sq_integrable {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu)
    {k : LatticeVec d} {b : MixedCoeffField d d}
    (hL2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖) ^ 2) volume) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => ‖b k ξ‖) 2 volume := by
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ sobolevGevreyWeight r mu p k ξ :=
    fun ξ => one_le_sobolevGevreyWeight hr hmu p k ξ
  have hpos : ∀ ξ : EuclideanSpace ℝ (Fin d), (0 : ℝ) < sobolevGevreyWeight r mu p k ξ :=
    fun ξ => lt_of_lt_of_le zero_lt_one (h1 ξ)
  -- (1) the weighted modulus is measurable, being the square root of an integrable square
  have hsqrt : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Real.sqrt ((sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖) ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hL2.aestronglyMeasurable
  have hprodmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖) volume := by
    refine hsqrt.congr (Filter.Eventually.of_forall fun ξ => ?_)
    exact Real.sqrt_sq (mul_nonneg (hpos ξ).le (norm_nonneg _))
  -- (2) dividing by the (measurable, nonvanishing) weight leaves the bare modulus
  have hnormmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖b k ξ‖) volume := by
    have hinv : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ)⁻¹) volume :=
      (measurable_sobolevGevreyWeight_inv (n := d) r mu p k).aestronglyMeasurable
    refine (hinv.mul hprodmeas).congr (Filter.Eventually.of_forall fun ξ => ?_)
    exact inv_mul_cancel_left₀ (hpos ξ).ne' _
  -- (3) the unweighted square is dominated by the weighted one, the weight being `≥ 1`
  have hsqint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖‖b k ξ‖‖ ^ 2) volume := by
    refine hL2.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable hnormmeas)
      (Filter.Eventually.of_forall fun ξ => ?_)
    have hbn : (0 : ℝ) ≤ ‖b k ξ‖ := norm_nonneg _
    have hcmp : ‖b k ξ‖ ≤ sobolevGevreyWeight r mu p k ξ * ‖b k ξ‖ := by
      nlinarith [h1 ξ]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖‖b k ξ‖‖ ^ 2),
      Real.norm_eq_abs, abs_of_nonneg hbn]
    exact pow_le_pow_left₀ hbn hcmp 2
  exact (memLp_two_iff_integrable_sq_norm hnormmeas).mpr hsqint

/-- **`Θ_ε ∈ L²`**, in its real-valued spelling. -/
theorem memLp_two_thetaepsHeat {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w) 2 volume := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hrw : (fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w)
      = fun w : EuclideanSpace ℝ (Fin d) =>
          (4 * Real.pi * ε ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (4 * ε ^ 2)) * ‖w‖ ^ 2) := by
    funext w
    rw [thetaepsHeat]
    congr 1
    field_simp
  rw [hrw]
  exact (memLp_gaussian_rate (n := d)
    (show (0 : ℝ) < 1 / (4 * ε ^ 2) by positivity)).const_mul _

/-- **`lem:P11-Jsup`'s integrability hypothesis, discharged from the energy hypothesis.** -/
theorem integrable_thetaepsHeat_mul_norm {ε : ℝ} (hε : 0 < ε) {k : LatticeVec d}
    {b : MixedCoeffField d d} (hb : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => ‖b k ξ‖) 2 volume)
    (η : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ) * ‖b k ξ‖) volume := by
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hth : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ)) 2 volume :=
    (memLp_two_thetaepsHeat (d := d) hε).comp_measurePreserving
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_sub_left η)
  exact memLp_one_iff_integrable.mp (hth.fun_mul hb)

/-! ## B4d — the pointwise weight transfer across `J_ε`, in `ℝ≥0∞` -/

/-- **The `θ_ε` transfer, mode by mode.** -/
theorem ofReal_weight_densityTrace_le (P : LDParameters d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL2 : ∀ k : LatticeVec d, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a 0 k ξ‖) ^ 2) volume)
    (k : LatticeVec d) :
    ENNReal.ofReal (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖densityTrace ε (a 0) t k‖)
      ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * ⨆ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * ‖a 0 k η‖) := by
  classical
  have hmu : (0 : ℝ) ≤ lam P t := (lam_pos P t).le
  have hr0 : (0 : ℝ) ≤ P.sigma := sigma_nonneg P
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp1 : P.s ≤ 1 := s_le_one P
  have hord : P.sigma ≤ P.sigma + 1 := by linarith
  have hC1pos : (0 : ℝ) < 2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s :=
    mul_pos (Real.rpow_pos_of_pos two_pos _)
      (GammaStar_pos hr0 hmu hp0 (by linarith))
  -- the `ℝ≥0∞` fibre supremum at the energy order
  have hle : ∀ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevGevreyWeight P.sigma (lam P t) P.s k η * ‖a 0 k η‖)
        ≤ ⨆ η' : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η'
              * ‖a 0 k η'‖) := by
    intro η
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (le_iSup (fun η' : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η' * ‖a 0 k η'‖)) η)
    exact mul_le_mul_of_nonneg_right
      (sobolevGevreyWeight_mono_sigma hord (lam P t) P.s k η) (norm_nonneg _)
  by_cases hM : (⨆ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a 0 k η‖)) = ⊤
  · rw [hM, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC1pos).ne']
    exact le_top
  · -- the finiteness of the `ℝ≥0∞` supremum is exactly `lem:P11-Jsup`'s `BddAbove`
    have hbdd : BddAbove (Set.range fun ξ : EuclideanSpace ℝ (Fin d) =>
        sobolevGevreyWeight P.sigma (lam P t) P.s k ξ * ‖a 0 k ξ‖) := by
      refine ⟨(⨆ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
          * ‖a 0 k η‖)).toReal, ?_⟩
      rintro y ⟨ξ, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hM).mp (hle ξ)
    -- `lem:P11-Jsup`'s integrability hypothesis, from the energy hypothesis alone
    have hint : ∀ (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          thetaepsHeat ε (η' - ξ) * ‖a 0 k' ξ‖) volume := fun k' η' =>
      integrable_thetaepsHeat_mul_norm hε0
        (memLp_two_norm_of_weighted_sq_integrable (by linarith) hmu (hL2 k')) η'
    have key := Density.sup_conv_le_of_symbol_le (d := d) hε0 hε1 hmu hp0 hp1 hr0
      (fun k' _ => Pieps ε k')
      (fun k' ξ => by
        rw [abs_of_nonneg (Pieps_nonneg ε k')]
        exact Pieps_le_one ε k')
      (a 0) hint k hbdd (t • latticeToEuclidean k)
    -- the smeared integral *is* the regularized density trace
    have hEq : (∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * ((Pieps ε k : ℝ) : ℂ) * a 0 k ξ)
        = densityTrace ε (a 0) t k := by
      have hcomm : (∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * ((Pieps ε k : ℝ) : ℂ)
              * a 0 k ξ)
          = ∫ ξ : EuclideanSpace ℝ (Fin d), ((Pieps ε k : ℝ) : ℂ)
              * ((thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * a 0 k ξ) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
      rw [densityTrace_def, Jeps_apply, hcomm]
      exact MeasureTheory.integral_const_mul _ _
    rw [hEq] at key
    calc ENNReal.ofReal (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖densityTrace ε (a 0) t k‖)
        ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s
            * ⨆ ξ : EuclideanSpace ℝ (Fin d),
                (sobolevGevreyWeight P.sigma (lam P t) P.s k ξ * ‖a 0 k ξ‖)) :=
          ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
            * ENNReal.ofReal (⨆ ξ : EuclideanSpace ℝ (Fin d),
                (sobolevGevreyWeight P.sigma (lam P t) P.s k ξ * ‖a 0 k ξ‖)) :=
          ENNReal.ofReal_mul hC1pos.le
      _ ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
            * ⨆ ξ : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (sobolevGevreyWeight P.sigma (lam P t) P.s k ξ * ‖a 0 k ξ‖) :=
          mul_le_mul_right (Density.ofReal_iSup_le _) _
      _ ≤ _ := mul_le_mul_right (iSup_le hle) _

/-! ## B4e — the `ℓ²(k)` sum -/

/-- **The regularized density norm against the `ℓ²(k)` norm of the fibre suprema.** -/
theorem ennStreamNormA_densityTrace_le_tsum_fiber_sup (P : LDParameters d) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL2 : ∀ k : LatticeVec d, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a 0 k ξ‖) ^ 2) volume) :
    ENNReal.ofReal (streamNormA P.sigma (lam P t) P.s t (densityTrace ε (a 0) t))
      ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  have hhalf : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  have hx0 : ∀ k : LatticeVec d, (0 : ℝ) ≤
      sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖densityTrace ε (a 0) t k‖ := fun k =>
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  have hnorm : streamNormA P.sigma (lam P t) P.s t (densityTrace ε (a 0) t)
      = Real.sqrt (∑' k : LatticeVec d,
          (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖densityTrace ε (a 0) t k‖) ^ 2) := rfl
  have hS0 : (0 : ℝ) ≤ ∑' k : LatticeVec d,
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖densityTrace ε (a 0) t k‖) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  -- crossing `ℝ → ℝ≥0∞` costs nothing, in either summability branch
  have hstep1 : ENNReal.ofReal (∑' k : LatticeVec d,
        (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
          * ‖densityTrace ε (a 0) t k‖) ^ 2)
      ≤ ∑' k : LatticeVec d, ENNReal.ofReal
          ((sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖densityTrace ε (a 0) t k‖) ^ 2) := by
    by_cases hsum : Summable fun k : LatticeVec d =>
        (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
          * ‖densityTrace ε (a 0) t k‖) ^ 2
    · exact le_of_eq (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum)
    · rw [tsum_eq_zero_of_not_summable hsum]
      simp
  -- the constant comes out of the `ℓ²(k)` norm
  have hpull : (∑' k : LatticeVec d,
        (ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * ⨆ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [tsum_congr fun k => mul_pow
        (ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s))
        (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η * ‖a 0 k η‖)) 2,
      ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hhalf]
    congr 1
    rw [← enn_rpow_two (ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)),
      ← ENNReal.rpow_mul]
    norm_num
  calc ENNReal.ofReal (streamNormA P.sigma (lam P t) P.s t (densityTrace ε (a 0) t))
      = ENNReal.ofReal (∑' k : LatticeVec d,
          (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖densityTrace ε (a 0) t k‖) ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [hnorm, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hS0 hhalf]
    _ ≤ (∑' k : LatticeVec d, ENNReal.ofReal
          ((sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖densityTrace ε (a 0) t k‖) ^ 2)) ^ ((1 : ℝ) / 2) := by
        gcongr
    _ = (∑' k : LatticeVec d, (ENNReal.ofReal
          (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖densityTrace ε (a 0) t k‖)) ^ 2) ^ ((1 : ℝ) / 2) := by
        congr 1
        exact tsum_congr fun k => ENNReal.ofReal_pow (hx0 k) 2
    _ ≤ (∑' k : LatticeVec d,
          (ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
            * ⨆ η : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                  * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2) := by
        gcongr with k
        exact ofReal_weight_densityTrace_le P hε0 hε1 t a hL2 k
    _ = _ := hpull

/-- **`eq:P08-T` at the regularized trace, with the `t`-dependent constant.** -/
theorem streamNormA_densityTrace_le_enerFun (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a α k ξ‖) ^ 2) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a α)) ≠ ⊤) :
    streamNormA P.sigma (lam P t) P.s t (densityTrace ε (a 0) t)
      ≤ 2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s
          * Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
        * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t := by
  classical
  have hC1 : (0 : ℝ) ≤ 2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s :=
    (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (GammaStar_pos (sigma_nonneg P) (lam_pos P t).le (s_pos P)
        (by linarith [s_le_one P]))).le
  have hCsup : (0 : ℝ) ≤ Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1) :=
    (Csup_pos d (Nat.floor P.m) hq (lam P t) P.s (P.sigma + 1)).le
  have hE : (0 : ℝ) ≤ EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t :=
    EnergyBootstrap.enerFun_nonneg P _ t
  -- the right-hand side of `lem:P11-sup`, rewritten as `ofReal (C_sup · 𝖤)`
  have hrhs : ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1))
        * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
              (mixedCoeffUncurry (a α)) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
          * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t) := by
    rw [ENNReal.ofReal_mul hCsup, EnergyBootstrap.enerFun,
      ENNReal.ofReal_sum_of_nonneg fun α _ => gevreyNormB_nonneg P t (mixedCoeffUncurry (a α))]
    refine congrArg (fun z =>
      ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)) * z) ?_
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [gevreyNormB_def, ofReal_sqrt_toReal _ (hfin α hα)]
  refine (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hC1 hCsup) hE)).mp ?_
  calc ENNReal.ofReal (streamNormA P.sigma (lam P t) P.s t (densityTrace ε (a 0) t))
      ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η
                * ‖a 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2) :=
        ennStreamNormA_densityTrace_le_tsum_fiber_sup P hε0 hε1 t a
          (fun k => hL2 k 0 (zero_mem_multiIndexLeDeg d (Nat.floor P.m)))
    _ ≤ ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * (ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1))
            * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
                  (mixedCoeffUncurry (a α)) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_right
          (tsum_fiber_sup_le (Nat.floor P.m) hq (lam_pos P t).le (s_le_one P) a hvel hreg hL2) _
    _ = ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s)
          * ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
            * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t) := by
        rw [hrhs]
    _ = ENNReal.ofReal (2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s
          * (Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
            * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t)) :=
        (ENNReal.ofReal_mul hC1).symm
    _ = _ := by congr 1; ring

/-! ## B4 — `eq:P08-T` at the regularized trace, uniformly in `t` and free of `ε` -/

/-- **B4: `eq:P08-T` at the `J_ε`-regularized density trace, uniformly in `0 < ε ≤ 1`.** -/
theorem streamNormA_densityTrace_le_enerFun_uniform (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖a α k ξ‖) ^ 2) volume)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (a α)) ≠ ⊤) :
    streamNormA P.sigma (lam P t) P.s t (densityTrace ε (a 0) t)
      ≤ CTreg d (Nat.floor P.m) P
        * EnergyBootstrap.enerFun P (fun _τ α => mixedCoeffUncurry (a α)) t := by
  refine le_trans
    (streamNormA_densityTrace_le_enerFun P hq hε0 hε1 t a hvel hreg hL2 hfin) ?_
  have h2 : (0 : ℝ) ≤ 2 ^ (P.sigma / 2) := Real.rpow_nonneg (by norm_num) _
  have hΓ0 : (0 : ℝ) ≤ GammaStar d P.sigma (lam P t) P.s :=
    (GammaStar_pos (sigma_nonneg P) (lam_pos P t).le (s_pos P) (by linarith [s_le_one P])).le
  have hCs0 : (0 : ℝ) ≤ Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1) :=
    (Csup_pos d (Nat.floor P.m) hq (lam P t) P.s (P.sigma + 1)).le
  have hΓ : GammaStar d P.sigma (lam P t) P.s ≤ GammaStar d P.sigma (lam P 0) P.s :=
    FieldTrace.GammaStar_mono_mu (sigma_nonneg P) (lam_pos P t).le (lam_le_lam_zero P ht) (s_pos P)
      (by linarith [s_le_one P])
  have hC : Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) :=
    Csup_mono_mu d (Nat.floor P.m) (lam_pos P t).le (lam_le_lam_zero P ht) P.s
      (by linarith [sigma_nonneg P])
  have hconst : 2 ^ (P.sigma / 2) * GammaStar d P.sigma (lam P t) P.s
        * Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1)
      ≤ CTreg d (Nat.floor P.m) P := by
    rw [CTreg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ h2) hC hCs0
      (mul_nonneg h2 (le_trans hΓ0 hΓ))
  exact mul_le_mul_of_nonneg_right hconst (EnergyBootstrap.enerFun_nonneg P _ t)

/-! ## B5 — the regularized density scalar `𝖱` -/

/-- **B5: `eq:P09-Rfun` at the regularized density trace.** -/
def traceRreg (P : LDParameters d) (ε : ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) : ℝ :=
  traceRof P (fun τ => Jeps ε (A τ 0)) t

theorem traceRreg_eq (P : LDParameters d) (ε : ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) :
    traceRreg P ε A t
      = punctStreamNormA P.sigma (lam P t) P.s t (densityTrace ε (A t 0) t) := rfl

theorem traceRreg_nonneg (P : LDParameters d) (ε : ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) : 0 ≤ traceRreg P ε A t :=
  traceRof_nonneg P (fun τ => Jeps ε (A τ 0)) t

/-- **`eq:P08-T` at `Limit.traceRreg` — the `GlobalData09.hTr` slot at the regularized density.** -/
theorem traceRreg_le_enerFun (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ t ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (A t))
    (hreg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * A t 0 k (xToEuclidean ζ)))
    (hL2 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖A t α k ξ‖) ^ 2) volume)
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A t α)) ≠ ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), traceRreg P ε A t
      ≤ CTreg d (Nat.floor P.m) P
        * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
  intro t ht
  rw [traceRreg_eq]
  refine le_trans (punctStreamNormA_le_streamNormA P.sigma (lam P t) P.s t
    (densityTrace ε (A t 0) t)) ?_
  exact streamNormA_densityTrace_le_enerFun_uniform P hq hε0 hε1 ht (A t) (hvel t ht)
    (hreg t ht) (hL2 t ht) (hfin t ht)

end

end Limit

end LandauDamping
