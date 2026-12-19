import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.EuclideanVelocity
import LandauDamping.Base.MixedL2Sum
import AnalysisBase.HarmonicAnalysis.Cylinder.Trilinear.EnnEstimate

/-!
# P08 slice 10, item 68 Step 3 (engine) — the sheared `ℓ¹ ∗ ℓ²_k L²_η → ℓ²_k L²_η` estimate

The `ℓ`-sum estimate that Step 3 of `lem:P08-L2` runs on
(`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, tex 1920–1937). With
`Y = (k-ℓ, η - tℓ)`:

    | Φ(X) | ≤ ∑'_ℓ H_ℓ |Ψ(Y)|   ⟹   Φ ∈ ℓ²_k L²_η  and  ‖Φ‖ ≤ (∑_ℓ H_ℓ) ‖Ψ‖ .

This is the tex's "take `ℓ²_k L²_η`-norms and apply Minkowski's inequality in the `ℓ`-sum together
with the shift invariance `‖G(·-ℓ, ·-tℓ)‖_{ℓ²_kL²_η} = ‖G‖_{ℓ²_kL²_η}` --- these are exactly facts
(a) and (b) of Packet P05's `formal` list, i.e. translation invariance of Lebesgue measure on `ℝ^d`
and the discrete Young inequality `ℓ¹ ∗ ℓ² → ℓ²`". It is separated from
`Decomposition/L2.lean` because it is one idea and mentions no weight, no field and no Gevrey
symbol: only a nonnegative lattice weight, a coefficient field, and the shear `(k,η) ↦ (k-ℓ, η-tℓ)`.

## Weighted Cauchy–Schwarz, not Minkowski

`ennTsum_weighted_sq_le` is `(∑ H_ℓ g_ℓ)² ≤ (∑ H_ℓ)(∑ H_ℓ g_ℓ²)`: splitting `H = √H·√H` and applying
`ennL2_tsum_mul_le` (discrete Cauchy–Schwarz, itself Hölder against `Measure.count`) produces two
square roots of `∑H` which recombine to the single factor `Ξ_ε(t)` the tex's constant carries. The
**conclusion is the tex's**, with the same constant; only the internal route differs, and it
needs no countable Minkowski inequality.

## Everything runs in `[0,∞]`, and the single conversion carries its own finiteness

`ennMixedL2_enorm_shearConv_le` is total: `tsum` and `∫⁻` in `[0,∞]` need no summability, so no
consumer has to carry an absolute-convergence hypothesis for the `ℓ`-sum it is majorizing
(`enorm_tsum_le_tsum_enorm` is unconditional there). This is gate G6-A's discipline, the same as
`AnalysisBase`'s `Cylinder/Trilinear/EnnEstimate.lean` (which until 2026-08-10 was this
repository's own `Nonlinear/Trilinear/EnnCore.lean`; register `PROM-P08-enncore`).

⚠️ The one conversion to `ℝ` is `memLp_summable_and_mixedL2_le_of_ennMixedL2_le`, and it puts the
**two finiteness clauses in its conclusion**: `mixedL2` is `√(∑' k, (eLpNorm ·).toReal²)` and
returns `0` on either junk branch (`toReal ⊤ = 0`; a real `tsum` of a non-summable family is `0`),
so an inequality on `mixedL2` alone is satisfiable with the object outside the space. It is the
converse of `ennMixedL2_enorm_ne_top_and_eq` (item 44), which needs those clauses as
hypotheses; a majorant
argument needs them produced.

## Promotion status

Nothing in this module mentions a Landau-damping object: every statement is about `ennMixedL2` /
`mixedL2` on `(Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ` with an arbitrary shear vector
`t • latticeToEuclidean ℓ`. It is therefore a promotion candidate for `AnalysisBase` beside
`CylinderFourier.fiberL2_sub_right`, and travels with `Base/MixedL2Sum.lean`'s batch. It lives here
because item 68 is its only consumer.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-L2` Step 3 (tex 1920–1937),
`lem:P08-P05` facts (a), (b).
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Two `ℝ≥0∞` facts

Both are total: no summability, no finiteness, `⊤` a legitimate value. -/

/-- `‖(x : ℂ)‖ₑ = ENNReal.ofReal x` for a nonnegative real `x`. -/
theorem enorm_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖((x : ℝ) : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

/-- `(x^{1/2})² = x` and `(x²)^{1/2} = x` in `[0,∞]`, unconditionally. -/
theorem ennRpowHalf_sq (x : ℝ≥0∞) : (x ^ ((2 : ℝ)⁻¹)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast (x ^ ((2 : ℝ)⁻¹)) 2, ← ENNReal.rpow_mul]
  norm_num

theorem ennSq_rpowHalf (x : ℝ≥0∞) : (x ^ 2) ^ ((2 : ℝ)⁻¹) = x := by
  rw [← ENNReal.rpow_natCast x 2, ← ENNReal.rpow_mul]
  norm_num

/-- **Weighted Cauchy–Schwarz on the lattice, in `[0,∞]`**:

    (∑'_ℓ H_ℓ g_ℓ)² ≤ (∑'_ℓ H_ℓ) · (∑'_ℓ H_ℓ g_ℓ²).

This is what replaces the tex's "Minkowski in the `ℓ`-sum": splitting `H = √H·√H` and applying
`ennL2_tsum_mul_le` (discrete Cauchy–Schwarz, itself Hölder against `Measure.count`) produces the
two square roots of `∑H`, which recombine to the single factor `Ξ_ε(t)` the tex's constant carries.
No summability and no finiteness hypothesis; both sides may be `⊤`. -/
theorem ennTsum_weighted_sq_le (H g : (Fin d → ℤ) → ℝ≥0∞) :
    (∑' ℓ : Fin d → ℤ, H ℓ * g ℓ) ^ 2
      ≤ (∑' ℓ : Fin d → ℤ, H ℓ) * ∑' ℓ : Fin d → ℤ, H ℓ * g ℓ ^ 2 := by
  have hprod : ∀ ℓ : Fin d → ℤ,
      H ℓ ^ ((2 : ℝ)⁻¹) * (H ℓ ^ ((2 : ℝ)⁻¹) * g ℓ) = H ℓ * g ℓ := by
    intro ℓ
    rw [← mul_assoc, ← pow_two, ennRpowHalf_sq]
  have hA : ennL2 (fun ℓ : Fin d → ℤ => H ℓ ^ ((2 : ℝ)⁻¹))
      = (∑' ℓ : Fin d → ℤ, H ℓ) ^ ((2 : ℝ)⁻¹) := by
    rw [ennL2]
    congr 1
    exact tsum_congr fun ℓ => ennRpowHalf_sq (H ℓ)
  have hB : ennL2 (fun ℓ : Fin d → ℤ => H ℓ ^ ((2 : ℝ)⁻¹) * g ℓ)
      = (∑' ℓ : Fin d → ℤ, H ℓ * g ℓ ^ 2) ^ ((2 : ℝ)⁻¹) := by
    rw [ennL2]
    congr 1
    refine tsum_congr fun ℓ => ?_
    rw [mul_pow, ennRpowHalf_sq]
  have hcs := ennL2_tsum_mul_le (d := d)
    (fun ℓ : Fin d → ℤ => H ℓ ^ ((2 : ℝ)⁻¹))
    (fun ℓ : Fin d → ℤ => H ℓ ^ ((2 : ℝ)⁻¹) * g ℓ)
  rw [hA, hB, tsum_congr hprod] at hcs
  calc (∑' ℓ : Fin d → ℤ, H ℓ * g ℓ) ^ 2
      ≤ ((∑' ℓ : Fin d → ℤ, H ℓ) ^ ((2 : ℝ)⁻¹)
          * (∑' ℓ : Fin d → ℤ, H ℓ * g ℓ ^ 2) ^ ((2 : ℝ)⁻¹)) ^ 2 := pow_le_pow_left' hcs 2
    _ = (∑' ℓ : Fin d → ℤ, H ℓ) * ∑' ℓ : Fin d → ℤ, H ℓ * g ℓ ^ 2 := by
        rw [mul_pow, ennRpowHalf_sq, ennRpowHalf_sq]

/-! ## Step 3's `ℓ`-sum estimate -/

/-- **`ennMixedL2` of a sheared `ℓ¹`-convolution, in `[0,∞]`.** With `Y = (k-ℓ, η - tℓ)`,

    ‖ ∑'_ℓ H_ℓ |Ψ(Y)| ‖_{ℓ²_k L²_η}  ≤  (∑'_ℓ H_ℓ) · ‖Ψ‖_{ℓ²_k L²_η}.

This is the whole of the tex's "take `ℓ²_k L²_η`-norms and apply Minkowski's inequality in the
`ℓ`-sum together with the shift invariance `‖G(·-ℓ, ·-tℓ)‖ = ‖G‖`" — facts (a) and (b) of Packet
P05's `formal` list, i.e. translation invariance of Lebesgue measure on `ℝ^d` and the discrete
`ℓ¹∗ℓ² → ℓ²` inequality.

Route: `ennTsum_weighted_sq_le` fibrewise, then Tonelli (`lintegral_tsum`) to move `∫⁻` inside the
`ℓ`-sum, then the two invariances — `lintegral_norm_sq_sub_right` in `η` and the `Equiv.subRight`
reindex in `k` — and finally `ENNReal.tsum_comm` to put the `ℓ`-sum outside.

Regime: every `d`, every `t` (no sign condition), every `[0,∞]`-valued lattice weight `H` (`⊤`
allowed), and every `Ψ` with `AEStronglyMeasurable` fibres — which is all that `MemLp` supplies.
**No summability and no finiteness hypothesis**: both sides may be `⊤`. -/
theorem ennMixedL2_enorm_shearConv_le (t : ℝ) (H : (Fin d → ℤ) → ℝ≥0∞)
    (Ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hΨ : ∀ k, AEStronglyMeasurable (Ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k η => ∑' ℓ : Fin d → ℤ,
        H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ)
      ≤ (∑' ℓ : Fin d → ℤ, H ℓ) * ennMixedL2 fun k η => ‖Ψ k η‖ₑ := by
  -- `ennMixedL2` as a single sum-integral
  have hmix : ∀ F : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
      ennMixedL2 F = (∑' k : Fin d → ℤ, ∫⁻ η, F k η ^ 2) ^ ((2 : ℝ)⁻¹) := by
    intro F
    rw [ennMixedL2, ennL2]
    congr 1
    exact tsum_congr fun k => ennFiberL2_sq F k
  -- the shifted fibres are `AEStronglyMeasurable`, hence their enorms `AEMeasurable`
  have hsh : ∀ k ℓ : Fin d → ℤ, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k ℓ
    exact ((hΨ (k - ℓ)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean ℓ))).enorm
  -- the fibre bound
  have hfib : ∀ k : Fin d → ℤ,
      (∫⁻ η, (∑' ℓ : Fin d → ℤ,
          H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) ^ 2)
        ≤ (∑' ℓ : Fin d → ℤ, H ℓ)
            * ∑' ℓ : Fin d → ℤ, H ℓ * ∫⁻ η, ‖Ψ (k - ℓ) η‖ₑ ^ 2 := by
    intro k
    have hmeas2 : AEMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ∑' ℓ : Fin d → ℤ,
        H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ ^ 2)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      AEMeasurable.tsum fun ℓ => ((hsh k ℓ).pow_const 2).const_mul _
    calc (∫⁻ η, (∑' ℓ : Fin d → ℤ,
            H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) ^ 2)
        ≤ ∫⁻ η, (∑' ℓ : Fin d → ℤ, H ℓ)
            * ∑' ℓ : Fin d → ℤ, H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ ^ 2 :=
          lintegral_mono fun η => ennTsum_weighted_sq_le H _
      _ = (∑' ℓ : Fin d → ℤ, H ℓ)
            * ∫⁻ η, ∑' ℓ : Fin d → ℤ,
                H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ ^ 2 :=
          lintegral_const_mul'' _ hmeas2
      _ = (∑' ℓ : Fin d → ℤ, H ℓ)
            * ∑' ℓ : Fin d → ℤ,
                ∫⁻ η, H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ ^ 2 := by
          rw [lintegral_tsum fun ℓ => ((hsh k ℓ).pow_const 2).const_mul _]
      _ = (∑' ℓ : Fin d → ℤ, H ℓ)
            * ∑' ℓ : Fin d → ℤ, H ℓ * ∫⁻ η, ‖Ψ (k - ℓ) η‖ₑ ^ 2 := by
          congr 1
          refine tsum_congr fun ℓ => ?_
          rw [lintegral_const_mul'' _ ((hsh k ℓ).pow_const 2),
            Internal.EuclideanVelocity.lintegral_norm_sq_sub_right (Ψ (k - ℓ))
              (t • latticeToEuclidean ℓ)]
  -- assemble over `k`
  have hmain : (∑' k : Fin d → ℤ, ∫⁻ η, (∑' ℓ : Fin d → ℤ,
        H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) ^ 2)
      ≤ (∑' ℓ : Fin d → ℤ, H ℓ) ^ 2
          * ∑' k : Fin d → ℤ, ∫⁻ η, ‖Ψ k η‖ₑ ^ 2 := by
    calc (∑' k : Fin d → ℤ, ∫⁻ η, (∑' ℓ : Fin d → ℤ,
            H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) ^ 2)
        ≤ ∑' k : Fin d → ℤ, (∑' ℓ : Fin d → ℤ, H ℓ)
            * ∑' ℓ : Fin d → ℤ, H ℓ * ∫⁻ η, ‖Ψ (k - ℓ) η‖ₑ ^ 2 :=
          ENNReal.tsum_le_tsum hfib
      _ = (∑' ℓ : Fin d → ℤ, H ℓ) * ∑' k : Fin d → ℤ,
            ∑' ℓ : Fin d → ℤ, H ℓ * ∫⁻ η, ‖Ψ (k - ℓ) η‖ₑ ^ 2 := ENNReal.tsum_mul_left
      _ = (∑' ℓ : Fin d → ℤ, H ℓ) * ∑' ℓ : Fin d → ℤ,
            ∑' k : Fin d → ℤ, H ℓ * ∫⁻ η, ‖Ψ (k - ℓ) η‖ₑ ^ 2 := by
          rw [ENNReal.tsum_comm]
      _ = (∑' ℓ : Fin d → ℤ, H ℓ) * ∑' ℓ : Fin d → ℤ,
            H ℓ * ∑' k : Fin d → ℤ, ∫⁻ η, ‖Ψ (k - ℓ) η‖ₑ ^ 2 := by
          congr 1
          exact tsum_congr fun ℓ => ENNReal.tsum_mul_left
      _ = (∑' ℓ : Fin d → ℤ, H ℓ) * ∑' ℓ : Fin d → ℤ,
            H ℓ * ∑' k : Fin d → ℤ, ∫⁻ η, ‖Ψ k η‖ₑ ^ 2 := by
          congr 1
          refine tsum_congr fun ℓ => ?_
          congr 1
          exact (Equiv.subRight ℓ).tsum_eq fun k => ∫⁻ η, ‖Ψ k η‖ₑ ^ 2
      _ = (∑' ℓ : Fin d → ℤ, H ℓ) ^ 2 * ∑' k : Fin d → ℤ, ∫⁻ η, ‖Ψ k η‖ₑ ^ 2 := by
          rw [ENNReal.tsum_mul_right, ← mul_assoc, ← pow_two]
  rw [hmix, hmix]
  calc (∑' k : Fin d → ℤ, ∫⁻ η, (∑' ℓ : Fin d → ℤ,
            H ℓ * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) ^ 2) ^ ((2 : ℝ)⁻¹)
      ≤ ((∑' ℓ : Fin d → ℤ, H ℓ) ^ 2
          * ∑' k : Fin d → ℤ, ∫⁻ η, ‖Ψ k η‖ₑ ^ 2) ^ ((2 : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow hmain (by norm_num)
    _ = (∑' ℓ : Fin d → ℤ, H ℓ)
          * (∑' k : Fin d → ℤ, ∫⁻ η, ‖Ψ k η‖ₑ ^ 2) ^ ((2 : ℝ)⁻¹) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹), ennSq_rpowHalf]

/-! ## The conversion to `ℝ`, with the finiteness in the conclusion -/

/-- **The bridge from a finite `ennMixedL2` back to `ℝ`**, with both finiteness clauses in the
conclusion.

`ennMixedL2_enorm_ne_top_and_eq` (item 44) goes the other way — it needs `MemLp` and `Summable` as
hypotheses. This is the converse a majorant argument needs: a bound on the total `[0,∞]` norm
*produces* the two clauses, because `∑' k (eLpNorm (a k) 2)² ≤ (ofReal C)² < ⊤` forces every fibre
norm to be finite and the family of squares to be summable.

⚠️ Without this direction, `mixedL2 a ≤ C` alone would be vacuous — `toReal ⊤ = 0` and a real `tsum`
of a non-summable family is `0`, so the inequality is satisfiable with `a` outside the space. This
is the discipline of blueprint item 36 in its converse form.

Regime: every `d`, every field with `AEStronglyMeasurable` fibres, every `C ≥ 0`. -/
theorem memLp_summable_and_mixedL2_le_of_ennMixedL2_le
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ham : ∀ k, AEStronglyMeasurable (a k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {C : ℝ} (hC : 0 ≤ C)
    (h : ennMixedL2 (fun k η => ‖a k η‖ₑ) ≤ ENNReal.ofReal C) :
    (∀ k, MemLp (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k : Fin d → ℤ => fiberL2 a k ^ 2)
      ∧ mixedL2 a ≤ C := by
  -- the squared total, bounded
  have hsq : (∑' k : Fin d → ℤ,
      eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2)
      ≤ ENNReal.ofReal C ^ 2 := by
    have hval : ennMixedL2 (fun k η => ‖a k η‖ₑ)
        = (∑' k : Fin d → ℤ,
            eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2) ^ ((2 : ℝ)⁻¹) := by
      rw [ennMixedL2, ennL2]
      congr 1
      exact tsum_congr fun k => by rw [ennFiberL2_enorm_eq_eLpNorm a k (ham k)]
    rw [hval] at h
    have := pow_le_pow_left' h 2
    rwa [ennRpowHalf_sq] at this
  have hne : (∑' k : Fin d → ℤ,
      eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hsq
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- every fibre is `L²`
  have hmem : ∀ k, MemLp (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
    have hterm : eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2
        ≤ ∑' k' : Fin d → ℤ,
            eLpNorm (a k') 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2 :=
      le_tsum (fun j : Fin d → ℤ => eLpNorm (a j) 2 volume ^ 2) k
    have hk : eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2 ≠ ⊤ :=
      ne_top_of_le_ne_top hne hterm
    exact lt_top_iff_ne_top.mpr fun hcon => hk (by rw [hcon]; simp)
  -- the fibre norms are square-summable
  have hsum : Summable fun k : Fin d → ℤ => fiberL2 a k ^ 2 := by
    have h1 : Summable fun k : Fin d → ℤ =>
        (eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ^ 2).toReal :=
      ENNReal.summable_toReal hne
    refine h1.congr fun k => ?_
    rw [ENNReal.toReal_pow, fiberL2]
  refine ⟨hmem, hsum, ?_⟩
  have hbridge := (ennMixedL2_enorm_ne_top_and_eq a hmem hsum).2
  rw [hbridge] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h

/-- **Step 3's `ℓ`-sum estimate, in `ℝ`.** If `Φ` is majorized fibrewise by the sheared
`ℓ¹`-convolution of a lattice weight `H` against a field `Ψ` that lies in `ℓ²_k L²_η`, then `Φ` lies
in `ℓ²_k L²_η` too, with `‖Φ‖ ≤ (∑_ℓ H_ℓ)‖Ψ‖`.

**Both finiteness clauses are in the conclusion**, and both hypotheses on `Ψ` are the same pair: the
inequality alone would be satisfiable with `Φ` outside the space, and false without `Ψ` inside it.

The majorant hypothesis `hΦ` is stated with `‖·‖ₑ` and an `[0,∞]`-valued `tsum` on purpose. That is
where the absolute convergence of the source's `ℓ`-sum stops being a side condition: in `[0,∞]` the
bound `‖∑'_ℓ f_ℓ‖ₑ ≤ ∑'_ℓ ‖f_ℓ‖ₑ` (`enorm_tsum_le_tsum_enorm`) is unconditional, so no consumer has
to carry a summability hypothesis for the `ℓ`-sum it is majorizing.

Regime: every `d`, every `t`, every nonnegative summable real weight `H`, every `Ψ` in the space and
every `Φ` with measurable fibres satisfying the majorant bound. -/
theorem memLp_summable_and_mixedL2_le_of_enorm_le_shearConv (t : ℝ)
    (H : (Fin d → ℤ) → ℝ) (hH0 : ∀ ℓ, 0 ≤ H ℓ) (hHs : Summable H)
    (Ψ Φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hΨ : ∀ k, MemLp (Ψ k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΨs : Summable fun k : Fin d → ℤ => fiberL2 Ψ k ^ 2)
    (hΦm : ∀ k, AEStronglyMeasurable (Φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hΦ : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)), ‖Φ k η‖ₑ
      ≤ ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)
          * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) :
    (∀ k, MemLp (Φ k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k : Fin d → ℤ => fiberL2 Φ k ^ 2)
      ∧ mixedL2 Φ ≤ (∑' ℓ : Fin d → ℤ, H ℓ) * mixedL2 Ψ := by
  have hΞ0 : (0 : ℝ) ≤ ∑' ℓ : Fin d → ℤ, H ℓ := tsum_nonneg hH0
  have hC0 : (0 : ℝ) ≤ (∑' ℓ : Fin d → ℤ, H ℓ) * mixedL2 Ψ :=
    mul_nonneg hΞ0 (mixedL2_nonneg Ψ)
  refine memLp_summable_and_mixedL2_le_of_ennMixedL2_le Φ hΦm hC0 ?_
  calc ennMixedL2 (fun k η => ‖Φ k η‖ₑ)
      ≤ ennMixedL2 (fun k η => ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)
          * ‖Ψ (k - ℓ) (η - t • latticeToEuclidean ℓ)‖ₑ) :=
        ennMixedL2_mono fun k η => hΦ k η
    _ ≤ (∑' ℓ : Fin d → ℤ, ENNReal.ofReal (H ℓ)) * ennMixedL2 fun k η => ‖Ψ k η‖ₑ :=
        ennMixedL2_enorm_shearConv_le t _ Ψ fun k => (hΨ k).aestronglyMeasurable
    _ = ENNReal.ofReal ((∑' ℓ : Fin d → ℤ, H ℓ) * mixedL2 Ψ) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hH0 hHs,
          (ennMixedL2_enorm_ne_top_and_eq Ψ hΨ hΨs).2, ← ENNReal.ofReal_mul hΞ0]

end

end LandauDamping.Nonlinear
