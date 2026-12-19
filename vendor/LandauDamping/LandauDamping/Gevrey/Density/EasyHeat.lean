/-
# The velocity-frequency block of `thm:P11-easy` (P11 item 23, the `w`-half)

`lem:P11-majorant` leaves the density source under a `dw` integral against

    Φ(w) = Θ_ε(w)·e^{λ̄⟨w⟩^s}·⟨w⟩^σ   (`Density.wblock`),

paired with `μ_w(t,τ)`. This file discharges that half of item 23, and it needs **no** Minkowski
inequality in `w` — the reason being `eq:P11-mu`'s separation
`μ_w(t,τ) = A_μ(t,τ) + ⟨w⟩^{sα}·B_μ(t,τ)` (`Density.muw_eq_separated`), which turns the `dw dτ`
double integral into a sum of two *products* of a `w`-integral with a `τ`-integral.

The two `w`-integrals that survive are `∫Φ` and `∫Φ·⟨w⟩^{sα}`, i.e. item 8 (`lem:P11-heat`) at the
two Sobolev orders `r = σ` and `r = σ + sα` — exactly the two `Γ_*` factors of `eq:P11-Cnl`. Both are
`ε`-uniform, which is the property that makes `C_nl` independent of the regularization.
-/
import Mathlib
import LandauDamping.Gevrey.Density.MajorantBound

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Parameter facts spent here -/

theorem s_lt_two (P : LDParameters d) : P.s < 2 := by linarith [s_le_one P]

theorem lam_zero_nonneg (P : LDParameters d) : 0 ≤ lam P 0 := (lam_pos P 0).le

theorem zero_le_sigma_add (P : LDParameters d) (has : P.a < P.s) :
    0 ≤ P.sigma + P.s * alphaP11 P := by
  have h1 : 0 < alphaP11 P := alphaP11_pos P has
  have h2 : 0 < P.s := s_pos P
  have h3 : 0 ≤ P.sigma := sigma_nonneg P
  nlinarith

/-! ## The two heat integrals (`lem:P11-heat` at `r = σ` and `r = σ + sα`) -/

/-- `∫⁻ Θ_ε(w) e^{λ̄⟨w⟩^s}⟨w⟩^r dw = ofReal(∫ …)`, the `ℝ≥0∞` reading of item 8's integrand; the
Bochner integral is genuinely finite, so nothing is lost. -/
theorem lintegral_gevreyHeat_le (P : LDParameters d) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (thetaepsHeat eps w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ r))
      ≤ ENNReal.ofReal (GammaStar d r (lam P 0) P.s) := by
  have hmu : (0 : ℝ) ≤ lam P 0 := lam_zero_nonneg P
  have hp0 : (0 : ℝ) < P.s := s_pos P
  have hp2 : P.s < 2 := s_lt_two P
  have hint : Integrable (fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat eps w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ r) volume :=
    integrable_thetaepsHeat_mul_gevrey heps0 heps1 hr hmu hp0 hp2
  have hnn : ∀ w : EuclideanSpace ℝ (Fin d),
      0 ≤ thetaepsHeat eps w * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ r := by
    intro w
    exact mul_nonneg (mul_nonneg (thetaepsHeat_nonneg heps0 w) (Real.exp_pos _).le)
      (Real.rpow_nonneg (jbr_pos w).le _)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall hnn)]
  exact ENNReal.ofReal_le_ofReal
    (integral_thetaepsHeat_mul_gevrey_le heps0 heps1 hr hmu hp0 hp2)

/-- **`∫⁻ Φ ≤ Γ_*(σ, λ̄, s)`** — item 8 at `r = σ`, the first `Γ_*` factor of `eq:P11-Cnl`. -/
theorem lintegral_wblock_le (P : LDParameters d) {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w)
      ≤ ENNReal.ofReal (GammaStar d P.sigma (lam P 0) P.s) := by
  refine le_trans (le_of_eq (lintegral_congr fun w => ?_))
    (lintegral_gevreyHeat_le P heps0 heps1 (sigma_nonneg P))
  rw [wblock]

/-- **`∫⁻ Φ·⟨w⟩^{sα} ≤ Γ_*(σ+sα, λ̄, s)`** — item 8 at `r = σ + sα`, the second `Γ_*` factor of
`eq:P11-Cnl`. The extra power is the one `eq:P11-timegap` charges for the far time branch, and it is
absorbed by the same heat kernel at no cost in `ε`. -/
theorem lintegral_wblock_mul_jbr_le (P : LDParameters d) (has : P.a < P.s) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d),
        wblock P eps w * ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)))
      ≤ ENNReal.ofReal (GammaStar d (P.sigma + P.s * alphaP11 P) (lam P 0) P.s) := by
  refine le_trans (le_of_eq (lintegral_congr fun w => ?_))
    (lintegral_gevreyHeat_le P heps0 heps1 (zero_le_sigma_add P has))
  rw [wblock, ← ENNReal.ofReal_mul (by
    refine mul_nonneg (mul_nonneg (thetaepsHeat_nonneg heps0 w) (Real.exp_pos _).le) ?_
    exact Real.rpow_nonneg (jbr_pos w).le _)]
  congr 1
  rw [mul_assoc, ← Real.rpow_add (jbr_pos w)]

/-! ## The `dw dτ` separation, in the order `thm:P11-easy` consumes

`Density.lintegral_lintegral_muw_comm` records that both orders reduce to the same pair of products;
what item 23 needs is the *value* of the `w`-outside order, which is that pair. Isolating it is what
lets the `w`-integral be discharged by item 8 once and for all, before the Schur step ever runs. -/

/-- **The separation of `eq:P11-majorant`'s right-hand side.** With `μ_w` separated,

`∫⁻_w Φ(w)·∫⁻_τ μ_w(t,τ)V(τ) = (∫⁻ Φ)·(∫⁻_τ A_μ V) + (∫⁻ Φ·⟨w⟩^{sα})·(∫⁻_τ B_μ V)`,

an identity, with the only hypothesis being measurability of `V` in `τ`. No product measure is
formed and no Tonelli theorem is used. -/
theorem lintegral_wblock_muw_eq (P : LDParameters d) (has : P.a < P.s) (eps : ℝ) (t : ℝ)
    (V : ℝ → ℝ≥0∞) (hV : Measurable V) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w
        * ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau)
      = (∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w)
          * (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Amu P t tau) * V tau)
        + (∫⁻ w : EuclideanSpace ℝ (Fin d),
              wblock P eps w * ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)))
            * (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Bmu P t tau) * V tau) := by
  set jw : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)) with hjw
  have hjwmeas : Measurable jw :=
    ENNReal.measurable_ofReal.comp ((continuous_jbr_rpow (P.s * alphaP11 P)).measurable)
  have hPhi : Measurable (wblock P eps) := measurable_wblock P eps
  set IA : ℝ≥0∞ := ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Amu P t tau) * V tau with hIA
  set IB : ℝ≥0∞ := ∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (Bmu P t tau) * V tau with hIB
  have hBmeas : Measurable fun tau : ℝ => ENNReal.ofReal (Bmu P t tau) * V tau :=
    (ENNReal.measurable_ofReal.comp (measurable_Bmu P t)).mul hV
  have hAmeas : Measurable fun tau : ℝ => ENNReal.ofReal (Amu P t tau) * V tau :=
    (ENNReal.measurable_ofReal.comp (measurable_Amu P t)).mul hV
  have hinner : ∀ w : EuclideanSpace ℝ (Fin d),
      (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau) = IA + jw w * IB := by
    intro w
    have hpt : ∀ tau : ℝ, ENNReal.ofReal (muw P w t tau) * V tau
        = ENNReal.ofReal (Amu P t tau) * V tau
          + jw w * (ENNReal.ofReal (Bmu P t tau) * V tau) := by
      intro tau
      rw [ofReal_muw_separated P has w t tau, hjw]
      ring
    rw [lintegral_congr hpt, hIA, hIB, lintegral_add_left hAmeas _, lintegral_const_mul _ hBmeas]
  have hpt2 : ∀ w : EuclideanSpace ℝ (Fin d),
      wblock P eps w * (∫⁻ tau in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (muw P w t tau) * V tau)
        = wblock P eps w * IA + (wblock P eps w * jw w) * IB := by
    intro w
    rw [hinner w]
    ring
  have hPhiIA : Measurable (fun w => wblock P eps w * IA) := hPhi.mul measurable_const
  have hPhiJw : Measurable (fun w => wblock P eps w * jw w) := hPhi.mul hjwmeas
  rw [lintegral_congr hpt2, lintegral_add_left hPhiIA _,
    lintegral_mul_const _ hPhi, lintegral_mul_const _ hPhiJw]

end LandauDamping.Density
