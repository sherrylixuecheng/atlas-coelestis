/-
# `lem:P11-repair-inert` and `thm:P11-assembly-flat` — P11 items 29 and 30

Two things:

* **`lem:P11-repair-inert` (item 29).** `thm:P11-initial` and `thm:P11-easy` hold **verbatim, with
  the same constants `C_in` and `C_nl`**, for the repaired model. Neither is re-proved and neither
  is assumed: both landed statements carry the regularizing factor as an *arbitrary bounded symbol*
  `m`, so the repaired forms are instantiations — at `m = Π_ε(k)` for `H^in` (`eq:P11-Hin-flat`) and
  at `m = Π_ε(k)·σ_ε(k,ξ)` for `T_{LH}+T_{HH}` (`eq:P11-Hnl-flat`). The **inner** `σ_ε(k−ℓ,ξ−ℓτ)`
  is untouched: it comes from the equation's inner `S_ε`, which the repair does not move.

  ⚠ `it:repair-c` is explicit that this must land *before* item 30, "or a formalizer will either
  re-prove [items 14 and 23] (wasted) or assume them (unsound)".

* **`thm:P11-assembly-flat` (item 30)**, the packet's deliverable: for `ε ≤ ε₁`,

      N_b[ρ̂_ε](T) ≤ 2(1+C_res)·[C_in·ε₀ + (C_nl + C_HL)·N_b[ρ̂_ε](T)·Ener_ε(T)],

  **unconditionally in `T` and uniformly in `ε ∈ (0,ε₁]`**.

**Fidelity of item 30: weaker, conditionally.** It is conditional on P12's `hHL`
(`MATH-P11-THL`, flag F2 — `T_HL` is out of scope for this packet) and on
`hfin : N_b[ρ̂_ε](T) ≠ ⊤`, an `ε`-dependent qualitative input that comes from P00 and is not proved
here. Both are named hypotheses and neither is omitted; `rem:P11-finiteness-flat` is explicit that
`hfin` must **not** be proved `ε`-uniformly. The final `(H3)` arithmetic of `eq:P11-eps0`
(`Rho_ε ≤ 2Kε₀` on the admissible region) belongs to P13's admissibility surface and is **not** an
item here — see `_formalization/deferrals.yaml#DEC-P09-twoK`, the open decision about exactly which
`K` that statement quantifies over.
-/
import Mathlib
import LandauDamping.Gevrey.Density.RepairDefect
import LandauDamping.Gevrey.Density.InitialNb
import LandauDamping.Gevrey.Density.EasyBound

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal
open scoped ContDiff

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Minkowski in `ℓ²(kstar; L²(0,T))`

`N_b` is an `ℓ²(kstar)` norm of `L²((0,T))` norms, so it obeys the triangle inequality. The landed
subtree deliberately avoids this (`Nb_le_of_mode_le` replaces it wherever the constant is `k`-free),
but `thm:P11-assembly-flat` genuinely needs it: the four summands of `H_ε` carry four different
constants. -/

/-- The `ℓ²(ℝ≥0∞)` triangle inequality over a countable index — the binary case of
`FieldTrace.rpow_tsum_sq_finset_sum_le`, extracted because the four-term split is built by
iteration and not by a `Finset` induction. -/
theorem rpow_tsum_sq_add_le {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    [Countable K] (a b : K → ℝ≥0∞) :
    (∑' k : K, (a k + b k) ^ 2) ^ ((1 : ℝ) / 2)
      ≤ (∑' k : K, (a k) ^ 2) ^ ((1 : ℝ) / 2) + (∑' k : K, (b k) ^ 2) ^ ((1 : ℝ) / 2) := by
  have hf : AEMeasurable a (Measure.count : Measure K) := (measurable_of_countable _).aemeasurable
  have hg : AEMeasurable b (Measure.count : Measure K) := (measurable_of_countable _).aemeasurable
  have hmink := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure K)) (p := 2) hf hg
    one_le_two
  simp only [Pi.add_apply, FieldTrace.enn_rpow_two] at hmink
  rw [lintegral_count, lintegral_count, lintegral_count] at hmink
  simpa using hmink

/-- **`N_b` is subadditive.** `N_b[u+v](T) ≤ N_b[u](T) + N_b[v](T)`, with `u+v` named by a
hypothesis rather than by `Pi.add` so that the four-way split of `eq:P11-assembly-flat` can be
applied to abstractly-named summands.

Per mode it is the `L²((0,∞))` triangle inequality on the truncated weighted moduli (which is where
the two measurability hypotheses are spent); across modes it is `rpow_tsum_sq_add_le`. -/
theorem Nb_add_le (P : LDParameters d) {T : ℝ} {u v w : ℝ → LatticeVec d → ℂ}
    (hu : ∀ k : LatticeVec d, Measurable fun t => u t k)
    (hv : ∀ k : LatticeVec d, Measurable fun t => v t k)
    (hw : ∀ (t : ℝ) (k : LatticeVec d), w t k = u t k + v t k) :
    Volterra.Resolvent.Nb P T w ≤ Volterra.Resolvent.Nb P T u + Volterra.Resolvent.Nb P T v := by
  have hmode : ∀ k : LatticeVec d,
      Volterra.Resolvent.NbSqMode P T w k
        ≤ (Volterra.Resolvent.NbSqMode P T u k ^ ((1 : ℝ) / 2)
            + Volterra.Resolvent.NbSqMode P T v k ^ ((1 : ℝ) / 2)) ^ 2 := by
    intro k
    have hdom : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖Volterra.Resolvent.wAbsTrunc P T w k t‖
          ≤ (Volterra.Resolvent.wAbsTrunc P T u k
              + Volterra.Resolvent.wAbsTrunc P T v k) t := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hval : (Volterra.Resolvent.wAbsTrunc P T u k
            + Volterra.Resolvent.wAbsTrunc P T v k) t
          = Volterra.Resolvent.wAbsTrunc P T u k t
            + Volterra.Resolvent.wAbsTrunc P T v k t := rfl
      rw [Real.norm_of_nonneg (Volterra.Resolvent.wAbsTrunc_nonneg P T w k t), hval]
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) T
      · rw [Volterra.Resolvent.wAbsTrunc_apply ht, Volterra.Resolvent.wAbsTrunc_apply ht,
          Volterra.Resolvent.wAbsTrunc_apply ht, Volterra.Resolvent.wAbs_def,
          Volterra.Resolvent.wAbs_def, Volterra.Resolvent.wAbs_def, hw t k]
        have hW : (0 : ℝ) ≤ jbr t ^ P.b * streamSymbolA P t k :=
          (Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P t k).le
        have htri : ‖u t k + v t k‖ ≤ ‖u t k‖ + ‖v t k‖ := norm_add_le _ _
        nlinarith [mul_le_mul_of_nonneg_left htri hW]
      · rw [Volterra.Resolvent.wAbsTrunc, Set.indicator_of_notMem ht]
        exact add_nonneg (Volterra.Resolvent.wAbsTrunc_nonneg P T u k t)
          (Volterra.Resolvent.wAbsTrunc_nonneg P T v k t)
    have hstep : Volterra.Resolvent.NbSqMode P T w k ^ ((1 : ℝ) / 2)
        ≤ Volterra.Resolvent.NbSqMode P T u k ^ ((1 : ℝ) / 2)
          + Volterra.Resolvent.NbSqMode P T v k ^ ((1 : ℝ) / 2) := by
      have hu' : AEStronglyMeasurable (Volterra.Resolvent.wAbsTrunc P T u k)
          (volume.restrict (Set.Ioi 0)) :=
        (Volterra.Resolvent.measurable_wAbsTrunc P T (hu k)).aestronglyMeasurable
      have hv' : AEStronglyMeasurable (Volterra.Resolvent.wAbsTrunc P T v k)
          (volume.restrict (Set.Ioi 0)) :=
        (Volterra.Resolvent.measurable_wAbsTrunc P T (hv k)).aestronglyMeasurable
      rw [← Volterra.Resolvent.eLpNorm_wAbsTrunc P T u k hu',
        ← Volterra.Resolvent.eLpNorm_wAbsTrunc P T v k hv']
      exact (Volterra.Resolvent.NbSqMode_rpow_le_of_ae_norm_le P T w k
        (hu'.add hv') hdom).trans (eLpNorm_add_le (by norm_num))
    calc Volterra.Resolvent.NbSqMode P T w k
        = (Volterra.Resolvent.NbSqMode P T w k ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ (Volterra.Resolvent.NbSqMode P T u k ^ ((1 : ℝ) / 2)
            + Volterra.Resolvent.NbSqMode P T v k ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hstep (by norm_num)
      _ = (Volterra.Resolvent.NbSqMode P T u k ^ ((1 : ℝ) / 2)
            + Volterra.Resolvent.NbSqMode P T v k ^ ((1 : ℝ) / 2)) ^ 2 :=
          FieldTrace.enn_rpow_two _
  have hsq : ∀ x : ℝ≥0∞, (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
    intro x
    rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
  calc Volterra.Resolvent.Nb P T w
      = (∑' k : {k : LatticeVec d // k ≠ 0},
          Volterra.Resolvent.NbSqMode P T w k.1) ^ ((1 : ℝ) / 2) := rfl
    _ ≤ (∑' k : {k : LatticeVec d // k ≠ 0},
          (Volterra.Resolvent.NbSqMode P T u k.1 ^ ((1 : ℝ) / 2)
            + Volterra.Resolvent.NbSqMode P T v k.1 ^ ((1 : ℝ) / 2)) ^ 2) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun k => hmode k.1) (by norm_num)
    _ ≤ (∑' k : {k : LatticeVec d // k ≠ 0},
            (Volterra.Resolvent.NbSqMode P T u k.1 ^ ((1 : ℝ) / 2)) ^ 2) ^ ((1 : ℝ) / 2)
          + (∑' k : {k : LatticeVec d // k ≠ 0},
            (Volterra.Resolvent.NbSqMode P T v k.1 ^ ((1 : ℝ) / 2)) ^ 2) ^ ((1 : ℝ) / 2) :=
        rpow_tsum_sq_add_le _ _
    _ = Volterra.Resolvent.Nb P T u + Volterra.Resolvent.Nb P T v := by
        simp only [hsq]
        rfl
/-! ## `lem:P11-repair-inert` — P11 item 29 -/

/-- **`lem:P11-repair-inert`, the initial half.** `thm:P11-initial` holds verbatim for the repaired
initial term `eq:P11-Hin-flat`,

`H^in(t,k) = Π_ε(k)∫Θ_ε(kt−ξ)f̂_{ε,in;k}(ξ)dξ`,

with the **same** constant `C_in`. An `exact` instantiation of item 14 at `m = Π_ε(k)`: item 14 was
stated at an arbitrary bounded symbol precisely so that this costs nothing, and `Pieps_le_one` is
the whole proof. -/
theorem Nb_Hin_flat_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (T : ℝ)
    {lam' mu : ℝ} (hlamlo : lam P 0 ≤ lam') (hlamhi : lam' ≤ mu)
    (hmuhi : mu ≤ P.lam1)
    (fin : (Fin d → ℕ) → FieldTrace.MixedCoeffField d d) (eps0 : ℝ)
    (hsmall : SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0)
    (hvel : FieldTrace.IsVelocityMomentFamily fin)
    (hreg : ∀ k : LatticeVec d, FieldTrace.S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * fin 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2))
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        FieldTrace.thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖) volume)
    (hbdd : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖)))
    (Hin : ℝ → LatticeVec d → ℂ)
    (hHin : ∀ (t : ℝ) (k : LatticeVec d), Hin t k
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (FieldTrace.Pieps ε k : ℂ) * fin 0 k ξ) :
    Volterra.Resolvent.Nb P T Hin ≤ ENNReal.ofReal (Cin d (Nat.floor P.m) P * eps0) :=
  Nb_Hin_le P hq hε0 hε1 T hlamlo hlamhi hmuhi fin eps0 hsmall hvel hreg hL2 hint hbdd
    (fun k _ => FieldTrace.Pieps ε k)
    (fun k _ => by
      rw [abs_of_nonneg (FieldTrace.Pieps_nonneg ε k)]
      exact FieldTrace.Pieps_le_one ε k)
    Hin hHin

/-- **`lem:P11-repair-inert`, the easy half.** `thm:P11-easy` holds verbatim for the repaired
nonlinear term `eq:P11-Hnl-flat`, whose outer regularizing factor is `Π_ε(k)·σ_ε(k,ξ)` instead of
`σ_ε(k,ξ)²`, with the **same** constant `C_nl`.

An `exact` instantiation of item 23 at `m = Π_ε(k)·σ_ε(k,ξ)`: the only property of that factor any
step of `sec:P11-easy` uses is `|m| ≤ 1`. The **inner** `σ_ε(k−ℓ, ξ−ℓτ)` is unchanged — it comes
from the equation's inner `S_ε`, which `def:P11-Pi` does not touch. -/
theorem Nb_easy_flat_le (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) {T : ℝ}
    {C_W : ℝ} (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau))
    (hreg : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * A tau 0 k (xToEuclidean ζ)))
    (hL2 : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2))
    (hfin : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (A tau α)) ≠ ⊤)
    (hbddE : BddAbove ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T))
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l)
    (hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P (fun t => A t 0) rho tau k)
    (Tnl : ℝ → LatticeVec d → ℂ)
    (hsplit : ∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((Pieps eps k' * sepsSymbol eps k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((sepsSymbol eps (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1)) :
    Volterra.Resolvent.Nb P T Tnl
      ≤ ENNReal.ofReal (Cnl d (Nat.floor P.m) P C_W) * Volterra.Resolvent.Nb P T rho
          * ENNReal.ofReal (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T) :=
  Nb_easy_le P hq has heps0 heps1 W rho hW A hvel hreg hL2 hfin hbddE hrho hV
    (fun k' xi => Pieps eps k' * sepsSymbol eps k' xi)
    (fun k' xi => by
      have h1 : (0 : ℝ) ≤ Pieps eps k' := Pieps_nonneg eps k'
      have h2 : Pieps eps k' ≤ 1 := Pieps_le_one eps k'
      have h3 : (0 : ℝ) ≤ sepsSymbol eps k' xi := sepsSymbol_nonneg eps k' xi
      have h4 : sepsSymbol eps k' xi ≤ 1 := sepsSymbol_le_one eps k' xi
      rw [abs_of_nonneg (mul_nonneg h1 h3)]
      nlinarith)
    Tnl hsplit

/-! ## `eq:P11-eps1` and the absorption device -/

/-- **`eq:P11-eps1`.** `ε₁ = min{1, [1+2(1+C_res)C^♭_def]^{-1}} ∈ (0,1]`, the threshold at which the
defect term is absorbed by half of the left-hand side. This sufficient threshold differs
from the source by the added 1, allowing zero defect while preserving absorption. It depends only on `(C_R, γ)` through
`C_res` and on `(C_W', G₀)` through `C^♭_def` — **not** on `T` and not on `ε`. -/
noncomputable def eps1 (P : LDParameters d) (C_R gamma C_W' G0 : ℝ) : ℝ :=
  min 1 (1 + 2 * (1 + Volterra.Resolvent.Cres P C_R gamma) * CdefFlat P C_W' G0)⁻¹

/-- The sufficient regularization threshold is positive, including zero defect. -/
theorem eps1_pos {P : LDParameters d} {C_R gamma C_W' G0 : ℝ}
    (hR : 0 ≤ Volterra.Resolvent.Cres P C_R gamma)
    (hD : 0 ≤ CdefFlat P C_W' G0) : 0 < eps1 P C_R gamma C_W' G0 := by
  unfold eps1
  apply lt_min zero_lt_one
  apply inv_pos.mpr
  have hA := mul_nonneg (show 0 ≤ 2 * (1 + Volterra.Resolvent.Cres P C_R gamma) by linarith) hD
  linarith

/-- Absorption at the smaller positive threshold; constants are horizon independent. -/
theorem eps1_absorb {P : LDParameters d} {C_R gamma C_W' G0 eps : ℝ}
    (hR : 0 ≤ Volterra.Resolvent.Cres P C_R gamma)
    (hD : 0 ≤ CdefFlat P C_W' G0) (heps : 0 ≤ eps)
    (hle : eps ≤ eps1 P C_R gamma C_W' G0) :
    (1 + Volterra.Resolvent.Cres P C_R gamma) *
      (CdefFlat P C_W' G0 * eps) ≤ 1 / 2 := by
  have hA : 0 ≤ 2 * (1 + Volterra.Resolvent.Cres P C_R gamma) * CdefFlat P C_W' G0 :=
    mul_nonneg (by linarith) hD
  have hden : 0 < 1 + 2 * (1 + Volterra.Resolvent.Cres P C_R gamma) * CdefFlat P C_W' G0 :=
    by linarith
  have hinv : eps ≤ (1 + 2 * (1 + Volterra.Resolvent.Cres P C_R gamma) *
      CdefFlat P C_W' G0)⁻¹ := le_trans hle (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_right hinv hden.le
  rw [inv_mul_cancel₀ hden.ne'] at hmul
  nlinarith

/-- **The absorption step, in `[0,∞]`.** From `a ≤ b + a/2` and `a ≠ ⊤`, conclude `a ≤ 2b`.

`hfin` is exactly what licenses the subtraction: at `a = ⊤` the hypothesis is vacuous and the
conclusion false, which is `rem:P11-finiteness-flat`'s point. -/
theorem le_two_mul_of_le_add_half {a b : ℝ≥0∞} (ha : a ≠ ⊤) (h : a ≤ b + a / 2) : a ≤ 2 * b := by
  have hhalf : a / 2 ≠ ⊤ := by
    exact (ENNReal.div_lt_top ha (by norm_num : (2 : ℝ≥0∞) ≠ 0)).ne
  have h1 : a / 2 + a / 2 ≤ b + a / 2 := by rwa [ENNReal.add_halves]
  have h2 : a / 2 ≤ b := (ENNReal.add_le_add_iff_right hhalf).mp h1
  calc a = a / 2 + a / 2 := (ENNReal.add_halves a).symm
    _ = 2 * (a / 2) := (two_mul _).symm
    _ ≤ 2 * b := mul_le_mul_right h2 2

/-! ## `thm:P11-assembly-flat` — P11 item 30, the packet's deliverable -/

/-- **`thm:P11-assembly-flat` (`eq:P11-eps1`, `eq:P11-assembly-flat`) — P11 item 30.**

For every `ε ∈ (0, ε₁]`,

`N_b[ρ̂_ε](T) ≤ 2(1+C_res)·[C_in·ε₀ + (C_nl + C_HL)·N_b[ρ̂_ε](T)·Ener_ε(T)]`,

**unconditionally in `T` and uniformly in `ε ∈ (0,ε₁]`**: `C_res`, `C_in`, `C_nl` and `ε₁` are all
free of `T` and of `ε`.

**Route.** `prop:P11-volterra-flat` (item 26) puts `ρ̂_ε` in Volterra form at the
`ε`-**independent** kernel `K` — that is the entire point of the repair — so P10's landed
`volterra_solve` and `reduction` apply verbatim and give `N_b[ρ̂] ≤ (1+C_res)N_b[H]`. The `hK`
hypothesis of `volterra_solve` is discharged by `integrableOn_Kern`, which is the second reason
item 26a exists. Minkowski in `ℓ²(kstar;L²)` (`Nb_add_le`) splits `N_b[H]` four ways; items 29 and
28 bound three of the four pieces and `hHL` the fourth; and for `ε ≤ ε₁` the defect is at most
`½N_b[ρ̂]`, which `hfin` licenses subtracting.

**Fidelity: weaker, conditionally** — on P12's `hHL` (`MATH-P11-THL`, flag F2) and on
`hfin : N_b[ρ̂_ε](T) ≠ ⊤`, an `ε`-dependent qualitative input from P00 that is **not** proved here
and must not be proved `ε`-uniformly (`rem:P11-finiteness-flat`). Both are named hypotheses and
neither is omitted. The `(H3)` arithmetic of `eq:P11-eps0` is deliberately **not** an item here
(`DEC-P09-twoK`).

The remaining hypotheses are the bundles of items 14, 23 and 28, carried so that the three bounds
are *applied* rather than assumed (`it:repair-c`): `fin`/`hsmall`/… are item 14's,
`A`/`hvel`/`hreg`/… item 23's, and `hW'`/`hgrad`/`hG0` item 27's `(H_{f⁰})`. `hf0meas`/`hf0bd` are
`eq:P10-Kern-bdd`'s, used only to put `K(·,k)` in `L¹(0,T)`. -/
theorem assembly_flat (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) (has : P.a < P.s)
    {lam' mu : ℝ} (hlamlo : lam P 0 ≤ lam') (hlamhi : lam' ≤ mu)
    (hmuhi : mu ≤ P.lam1)
    {ε C_R gamma C_W C_W' G0 C_HL eps0 M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ eps1 P C_R gamma C_W' G0)
    {T : ℝ} (hT : 0 < T) (hg : 0 < gamma) (hCR0 : 0 ≤ C_R) (hCW0 : 0 < C_W) (hCHL : 0 ≤ C_HL)
    (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    {gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (hW' : ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W' * latticeNorm l ^ (-2 : ℝ))
    (hgrad : ∀ ζ, HasFDerivAt f0hat (gradf0hat ζ) ζ)
    (hG0 : ∀ ζ : EuclideanSpace ℝ (Fin d),
      Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0)
    (hf0meas : Measurable f0hat) (hf0bd : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ M)
    (Res : ℝ → LatticeVec d → ℂ) (hres : Volterra.Resolvent.ResDecay Res C_R gamma)
    (hRmeas : ∀ k : LatticeVec d, Measurable fun t => Res t k)
    (hid : Volterra.Resolvent.ResIdent (Kern W f0hat) Res)
    (rho H Hin THL Tnl Hdef : ℝ → LatticeVec d → ℂ)
    (hrhomeas : ∀ k : LatticeVec d, Measurable fun t => rho t k)
    (hHmeas : ∀ k : LatticeVec d, Measurable fun t => H t k)
    (hHinmeas : ∀ k : LatticeVec d, Measurable fun t => Hin t k)
    (hTHLmeas : ∀ k : LatticeVec d, Measurable fun t => THL t k)
    (hTnlmeas : ∀ k : LatticeVec d, Measurable fun t => Tnl t k)
    (hHdefmeas : ∀ k : LatticeVec d, Measurable fun t => Hdef t k)
    (hrhoint : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => rho t k) (Set.Ioc 0 T))
    (hHint : ∀ k : LatticeVec d, k ≠ 0 → IntegrableOn (fun t => H t k) (Set.Ioc 0 T))
    (hvolt : ∀ k : LatticeVec d, k ≠ 0 → ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rho t k = H t k + ∫ tau in Set.Ioc (0 : ℝ) t, Kern W f0hat (t - tau) k * rho tau k)
    (hHsplit : ∀ (t : ℝ) (k : LatticeVec d),
      H t k = Hin t k + THL t k + Tnl t k + Hdef t k)
    (hfin : Volterra.Resolvent.Nb P T rho ≠ ⊤)
    (fin : (Fin d → ℕ) → FieldTrace.MixedCoeffField d d)
    (hsmall : SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0)
    (hvelin : FieldTrace.IsVelocityMomentFamily fin)
    (hregin : ∀ k : LatticeVec d, FieldTrace.S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * fin 0 k (xToEuclidean ζ)))
    (hL2in : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2))
    (hintin : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        FieldTrace.thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖) volume)
    (hbddin : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖)))
    (hHin : ∀ (t : ℝ) (k : LatticeVec d), Hin t k
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (FieldTrace.Pieps ε k : ℂ) * fin 0 k ξ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ tau ∈ Set.Icc (0 : ℝ) T, IsVelocityMomentFamily (A tau))
    (hreg : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : Geometry.X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * A tau 0 k (xToEuclidean ζ)))
    (hL2 : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
        (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2))
    (hfinA : ∀ tau ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (A tau α)) ≠ ⊤)
    (hbddE : BddAbove ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T))
    (hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P (fun t => A t 0) rho tau k)
    (hsplit : ∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((sepsSymbol ε (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1))
    (hHdef : ∀ (t : ℝ) (k : LatticeVec d), Hdef t k
      = ∫ tau in Set.Ioc (0 : ℝ) t,
          (Kflat ε W f0hat (t - tau) k - Kern W f0hat (t - tau) k) * rho tau k)
    (hHL : Volterra.Resolvent.Nb P T THL
      ≤ ENNReal.ofReal C_HL * Volterra.Resolvent.Nb P T rho
          * ENNReal.ofReal (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T)) :
    Volterra.Resolvent.Nb P T rho
      ≤ ENNReal.ofReal (2 * (1 + Volterra.Resolvent.Cres P C_R gamma))
          * (ENNReal.ofReal (Cin d (Nat.floor P.m) P * eps0)
              + ENNReal.ofReal (Cnl d (Nat.floor P.m) P C_W + C_HL)
                  * Volterra.Resolvent.Nb P T rho
                  * ENNReal.ofReal (Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T)) := by
  classical
  set q : ℕ := Nat.floor P.m with hqdef
  set Ener : ℝ := Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T with hEner
  set Cr : ℝ := Volterra.Resolvent.Cres P C_R gamma with hCr
  have hCres0 : (0 : ℝ) ≤ Cr := Volterra.Resolvent.Cres_nonneg P hCR0 hg
  have hεle1 : ε ≤ 1 := le_trans hε1 (min_le_left _ _)
  have habs : (1 + Cr) * (CdefFlat P C_W' G0 * ε) ≤ 1 / 2 := by
    by_cases hD : 0 ≤ CdefFlat P C_W' G0
    · exact eps1_absorb hCres0 hD hε0.le hε1
    · have hDneg : CdefFlat P C_W' G0 ≤ 0 := (not_le.mp hD).le
      have hprod := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 1 + Cr by linarith) (mul_nonpos_of_nonpos_of_nonneg hDneg hε0.le)
      linarith
  have hHinle : Volterra.Resolvent.Nb P T Hin ≤ ENNReal.ofReal (Cin d q P * eps0) :=
    Nb_Hin_flat_le P hq hε0 hεle1 T hlamlo hlamhi hmuhi fin eps0 hsmall hvelin hregin hL2in hintin
      hbddin Hin hHin
  have hTnlle : Volterra.Resolvent.Nb P T Tnl
      ≤ ENNReal.ofReal (Cnl d q P C_W) * Volterra.Resolvent.Nb P T rho
          * ENNReal.ofReal Ener :=
    Nb_easy_flat_le P hq has hε0 hεle1 W rho hW A hvel hreg hL2 hfinA hbddE hrhomeas hV Tnl hsplit
  have hHdefle : Volterra.Resolvent.Nb P T Hdef
      ≤ ENNReal.ofReal (CdefFlat P C_W' G0 * ε) * Volterra.Resolvent.Nb P T rho :=
    Nb_defect_le P hε0 hεle1 W hW' hgrad hG0 hrhomeas hfin hHdef
  set A1 : ℝ → LatticeVec d → ℂ := fun t k => Hin t k + THL t k with hA1
  set A2 : ℝ → LatticeVec d → ℂ := fun t k => A1 t k + Tnl t k with hA2
  have hA1meas : ∀ k : LatticeVec d, Measurable fun t => A1 t k := fun k =>
    (hHinmeas k).add (hTHLmeas k)
  have hA2meas : ∀ k : LatticeVec d, Measurable fun t => A2 t k := fun k =>
    (hA1meas k).add (hTnlmeas k)
  have hsplitH : Volterra.Resolvent.Nb P T H
      ≤ Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL
        + Volterra.Resolvent.Nb P T Tnl + Volterra.Resolvent.Nb P T Hdef := by
    have h1 : Volterra.Resolvent.Nb P T A1
        ≤ Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL :=
      Nb_add_le P hHinmeas hTHLmeas (fun t k => rfl)
    have h2 : Volterra.Resolvent.Nb P T A2
        ≤ Volterra.Resolvent.Nb P T A1 + Volterra.Resolvent.Nb P T Tnl :=
      Nb_add_le P hA1meas hTnlmeas (fun t k => rfl)
    have h3 : Volterra.Resolvent.Nb P T H
        ≤ Volterra.Resolvent.Nb P T A2 + Volterra.Resolvent.Nb P T Hdef :=
      Nb_add_le P hA2meas hHdefmeas (fun t k => hHsplit t k)
    calc Volterra.Resolvent.Nb P T H
        ≤ Volterra.Resolvent.Nb P T A2 + Volterra.Resolvent.Nb P T Hdef := h3
      _ ≤ (Volterra.Resolvent.Nb P T A1 + Volterra.Resolvent.Nb P T Tnl)
            + Volterra.Resolvent.Nb P T Hdef := add_le_add h2 le_rfl
      _ ≤ ((Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL)
            + Volterra.Resolvent.Nb P T Tnl) + Volterra.Resolvent.Nb P T Hdef :=
          add_le_add (add_le_add h1 le_rfl) le_rfl
  have hEnerne : ENNReal.ofReal Ener ≠ ⊤ := ENNReal.ofReal_ne_top
  have hHfin : Volterra.Resolvent.Nb P T H ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hsplitH
    have h1 : Volterra.Resolvent.Nb P T Hin ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHinle
    have h2 : Volterra.Resolvent.Nb P T THL ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hHL
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hEnerne
    have h3 : Volterra.Resolvent.Nb P T Tnl ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hTnlle
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hEnerne
    have h4 : Volterra.Resolvent.Nb P T Hdef ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ hHdefle
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, h3⟩, h4⟩
  have hK : ∀ k : LatticeVec d, k ≠ 0 →
      IntegrableOn (fun t => Kern W f0hat t k) (Set.Ioc 0 T) :=
    fun k _ => integrableOn_Kern W hf0meas hf0bd hT.le k
  have hstep := Volterra.Resolvent.volterra_solve T hT hres hRmeas hid hK hrhoint hHint hvolt
  have hred := Volterra.Resolvent.reduction P hg hres hHmeas hstep hHfin
  have hone : (1 : ℝ≥0∞) + ENNReal.ofReal Cr = ENNReal.ofReal (1 + Cr) := by
    rw [ENNReal.ofReal_add zero_le_one hCres0, ENNReal.ofReal_one]
  have hhalf : ENNReal.ofReal (1 + Cr) * (ENNReal.ofReal (CdefFlat P C_W' G0 * ε)
      * Volterra.Resolvent.Nb P T rho) ≤ Volterra.Resolvent.Nb P T rho / 2 := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + Cr),
      ENNReal.div_eq_inv_mul]
    refine mul_le_mul' ?_ le_rfl
    have h2 : ENNReal.ofReal ((1 + Cr) * (CdefFlat P C_W' G0 * ε))
        ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal habs
    refine le_trans h2 (le_of_eq ?_)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hthree : Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL
        + Volterra.Resolvent.Nb P T Tnl
      ≤ ENNReal.ofReal (Cin d q P * eps0)
        + ENNReal.ofReal (Cnl d q P C_W + C_HL) * Volterra.Resolvent.Nb P T rho
            * ENNReal.ofReal Ener := by
    have hCnl0 : (0 : ℝ) ≤ Cnl d q P C_W := (Cnl_pos d q P hq has hCW0).le
    have hsum : ENNReal.ofReal C_HL * Volterra.Resolvent.Nb P T rho * ENNReal.ofReal Ener
          + ENNReal.ofReal (Cnl d q P C_W) * Volterra.Resolvent.Nb P T rho
              * ENNReal.ofReal Ener
        = ENNReal.ofReal (Cnl d q P C_W + C_HL) * Volterra.Resolvent.Nb P T rho
            * ENNReal.ofReal Ener := by
      rw [ENNReal.ofReal_add hCnl0 hCHL]
      ring
    calc Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL
            + Volterra.Resolvent.Nb P T Tnl
        ≤ ENNReal.ofReal (Cin d q P * eps0)
            + ENNReal.ofReal C_HL * Volterra.Resolvent.Nb P T rho * ENNReal.ofReal Ener
            + ENNReal.ofReal (Cnl d q P C_W) * Volterra.Resolvent.Nb P T rho
                * ENNReal.ofReal Ener :=
          add_le_add (add_le_add hHinle hHL) hTnlle
      _ = ENNReal.ofReal (Cin d q P * eps0)
            + (ENNReal.ofReal C_HL * Volterra.Resolvent.Nb P T rho * ENNReal.ofReal Ener
              + ENNReal.ofReal (Cnl d q P C_W) * Volterra.Resolvent.Nb P T rho
                  * ENNReal.ofReal Ener) := by rw [add_assoc]
      _ = ENNReal.ofReal (Cin d q P * eps0)
            + ENNReal.ofReal (Cnl d q P C_W + C_HL) * Volterra.Resolvent.Nb P T rho
                * ENNReal.ofReal Ener := by rw [hsum]
  have hmain : Volterra.Resolvent.Nb P T rho
      ≤ ENNReal.ofReal (1 + Cr)
          * (ENNReal.ofReal (Cin d q P * eps0)
              + ENNReal.ofReal (Cnl d q P C_W + C_HL) * Volterra.Resolvent.Nb P T rho
                  * ENNReal.ofReal Ener)
        + Volterra.Resolvent.Nb P T rho / 2 := by
    calc Volterra.Resolvent.Nb P T rho
        ≤ (1 + ENNReal.ofReal Cr) * Volterra.Resolvent.Nb P T H := hred
      _ = ENNReal.ofReal (1 + Cr) * Volterra.Resolvent.Nb P T H := by rw [hone]
      _ ≤ ENNReal.ofReal (1 + Cr)
            * (Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL
                + Volterra.Resolvent.Nb P T Tnl + Volterra.Resolvent.Nb P T Hdef) :=
          mul_le_mul' le_rfl hsplitH
      _ = ENNReal.ofReal (1 + Cr)
            * (Volterra.Resolvent.Nb P T Hin + Volterra.Resolvent.Nb P T THL
                + Volterra.Resolvent.Nb P T Tnl)
          + ENNReal.ofReal (1 + Cr) * Volterra.Resolvent.Nb P T Hdef := by rw [mul_add]
      _ ≤ ENNReal.ofReal (1 + Cr)
            * (ENNReal.ofReal (Cin d q P * eps0)
                + ENNReal.ofReal (Cnl d q P C_W + C_HL) * Volterra.Resolvent.Nb P T rho
                    * ENNReal.ofReal Ener)
          + ENNReal.ofReal (1 + Cr)
              * (ENNReal.ofReal (CdefFlat P C_W' G0 * ε) * Volterra.Resolvent.Nb P T rho) :=
          add_le_add (mul_le_mul' le_rfl hthree) (mul_le_mul' le_rfl hHdefle)
      _ ≤ ENNReal.ofReal (1 + Cr)
            * (ENNReal.ofReal (Cin d q P * eps0)
                + ENNReal.ofReal (Cnl d q P C_W + C_HL) * Volterra.Resolvent.Nb P T rho
                    * ENNReal.ofReal Ener)
          + Volterra.Resolvent.Nb P T rho / 2 := add_le_add le_rfl hhalf
  have hfinal := le_two_mul_of_le_add_half hfin hmain
  refine le_trans hfinal (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
  ring

end LandauDamping.Density
