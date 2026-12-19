/-
# `lem:P11-majorant`'s integral assembly (P11 item 22, headline)

`Gevrey/Density/Majorant.lean` is the chain library: the pointwise core (Steps 2–4 composed) and the
`dτ dw` interchange. This file carries the integral assembly on top of it — Step 1, the substitution
`ξ = kt − w`, and the reassembly of the `ℓ`-sum into `Vsum`.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Majorant
import LandauDamping.Gevrey.Density.Pairing

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The substitution `ξ = kt − w`

Lebesgue measure on `EuclideanSpace ℝ (Fin d)` is invariant under `ξ ↦ a − ξ` (translation composed
with reflection), so the substitution costs nothing — no Jacobian, no orientation bookkeeping. This
records it in the `lintegral` form the majorant needs. -/
theorem lintegral_sub_left_comp (a : EuclideanSpace ℝ (Fin d))
    {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ xi : EuclideanSpace ℝ (Fin d), F (a - xi)) = ∫⁻ w : EuclideanSpace ℝ (Fin d), F w :=
  (Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin d))) a).lintegral_comp
    hF

/-! ## The per-`ℓ` integrand bound

This is where every landed piece of item 22 meets: `pointwise_majorant_core` (Steps 2–4),
`norm_cdot_field_le` (the pairing with `lem:P11-prefactor` and `lem:P11-field`), `sepsSymbol_le_one`,
and `le_Phisharp`. The output is one summand of `Vsum`, so the `ℓ`-sum reassembles by
`ENNReal.tsum_le_tsum`. -/

/-- **The per-`ℓ` integrand bound of `lem:P11-majorant`.**

At fixed `(τ, ξ, ℓ)` with `w = kt − ξ`, the weighted modulus of `eq:P11-Hnl`'s `ℓ`-summand is bounded
by `C_* ·(w-block)·μ_w(t,τ)·⟨L⟩^{1−σ}·ϱ(τ,ℓ)·Φ^♯(τ,k−ℓ)` — the `ℓ`-summand of `Vsum`, times the two
factors the outer integrals consume.

Inside the reaction region `HL` the summand is `0` and the bound is trivial; outside it,
`pointwise_majorant_core` applies, which is exactly why the partition rewrite `1_{LH}+1_{HH} = 1−1_{HL}`
has to happen before this point. -/
theorem enorm_summand_le (P : LDParameters d) (has : P.a < P.s) {C_W : ℝ}
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (a : ℝ → FieldTrace.MixedCoeffField d d) (eps : ℝ)
    {t tau : ℝ} (h0 : 0 ≤ tau) (hle : tau ≤ t) {k : LatticeVec d} (hk : k ≠ 0)
    (l : {l : LatticeVec d // l ≠ 0}) (xi : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
        * ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
              (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
            * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                (fieldSymbol W (rho tau) l.1)
            * ((FieldTrace.sepsSymbol eps (k - l.1)
                (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
            * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
      ≤ ENNReal.ofReal (Cstar P C_W)
          * ENNReal.ofReal (Real.exp (lam P 0 * jbr (t • latticeToEuclidean k - xi) ^ P.s)
              * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
          * ENNReal.ofReal (muw P (t • latticeToEuclidean k - xi) t tau)
          * (ENNReal.ofReal (mixedBracket l.1 (tau • latticeToEuclidean l.1) ^ (1 - P.sigma))
              * varrho P rho tau l.1 * Phisharp P a tau (k - l.1)) := by
  classical
  by_cases hHL : HLregion k l.1 tau xi
  · rw [Set.indicator_of_notMem (by simpa using hHL)]
    simp
  -- outside `HL`
  rw [Set.indicator_of_mem (by simpa using hHL)]
  simp only [Pi.one_apply, one_mul]
  set w : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean k - xi with hwdef
  have hxi : t • latticeToEuclidean k - w = xi := by rw [hwdef]; abel
  set L : ℝ := mixedBracket l.1 (tau • latticeToEuclidean l.1) with hL
  set M : ℝ := mixedBracket (k - l.1) (xi - tau • latticeToEuclidean l.1) with hM
  have hL0 : (0 : ℝ) < L := mixedBracket_pos _ _
  have hM0 : (0 : ℝ) < M := mixedBracket_pos _ _
  have hCW0 : (0 : ℝ) ≤ C_W :=
    le_trans (mul_nonneg (latticeNorm_nonneg l.1) (norm_nonneg _)) (hW l.1 l.2)
  -- the three norm factors
  have hpair : ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
      (fieldSymbol W (rho tau) l.1)‖ ≤ 2 * C_W * L * M * ‖rho tau l.1‖ :=
    norm_cdot_field_le W (rho tau) hW k l.2 h0 xi
  have hseps : FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) ≤ 1 :=
    FieldTrace.sepsSymbol_le_one _ _ _
  have hseps0 : (0 : ℝ)
      ≤ FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) :=
    FieldTrace.sepsSymbol_nonneg _ _ _
  -- collapse the `enorm` of the product into a real product
  have henorm : ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
          (fieldSymbol W (rho tau) l.1)
        * ((FieldTrace.sepsSymbol eps (k - l.1)
            (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
        * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
      ≤ ENNReal.ofReal ((2 * C_W * L * M * ‖rho tau l.1‖)
          * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) := by
    rw [← ofReal_norm_eq_enorm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hseps0]
    have hstep : ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
            (fieldSymbol W (rho tau) l.1)‖
          * FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1)
        ≤ (2 * C_W * L * M * ‖rho tau l.1‖) * 1 := by
      refine mul_le_mul hpair hseps hseps0 ?_
      positivity
    rw [mul_one] at hstep
    exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
  -- the real chain: `pointwise_majorant_core` times the two norms
  have hcore := pointwise_majorant_core P has h0 hle hk l.1 w (by rw [hxi]; exact hHL)
  rw [hxi] at hcore
  have hreal : (jbr t ^ P.b * streamSymbolA P t k)
        * ((2 * C_W * L * M * ‖rho tau l.1‖)
            * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)
      ≤ Cstar P C_W
          * (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * muw P w t tau
          * (L ^ (1 - P.sigma)
              * (jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖)
              * (symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
                  * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by
    have hfac0 : (0 : ℝ) ≤ 2 * C_W * ‖rho tau l.1‖
        * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcore hfac0
    calc (jbr t ^ P.b * streamSymbolA P t k)
            * ((2 * C_W * L * M * ‖rho tau l.1‖)
                * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)
        = (jbr t ^ P.b * streamSymbolA P t k * (L * M))
            * (2 * C_W * ‖rho tau l.1‖
                * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) := by ring
      _ ≤ (2 ^ (P.sigma / 2) * 3 ^ P.sigma
              * (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma) * muw P w t tau
              * (L ^ (1 - P.sigma) * (jbr tau ^ P.b * streamSymbolA P tau l.1)
                  * symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)))
            * (2 * C_W * ‖rho tau l.1‖
                * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) := hmul
      _ = _ := by rw [Cstar]; ring
  -- lift the real chain to `ℝ≥0∞` and finish with `le_Phisharp`
  have hW0 : (0 : ℝ) ≤ Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma := by
    have h1 : (0 : ℝ) < Real.exp (lam P 0 * jbr w ^ P.s) := Real.exp_pos _
    have h2 : (0 : ℝ) < jbr w ^ P.sigma := Real.rpow_pos_of_pos (jbr_pos w) _
    positivity
  have hLs0 : (0 : ℝ) ≤ L ^ (1 - P.sigma) := (Real.rpow_pos_of_pos hL0 _).le
  have hvar0 : (0 : ℝ) ≤ jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖ := by
    have h1 : (0 : ℝ) < jbr tau ^ P.b := Real.rpow_pos_of_pos (jbr_pos tau) _
    have h2 : (0 : ℝ) < streamSymbolA P tau l.1 := streamSymbolA_pos P tau l.1
    positivity
  have hB0 : (0 : ℝ) ≤ symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
      * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ :=
    mul_nonneg (symbolB_pos P tau _ _).le (norm_nonneg _)
  calc ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
          * ‖cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
              (fieldSymbol W (rho tau) l.1)
              * ((FieldTrace.sepsSymbol eps (k - l.1)
                  (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
              * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
      ≤ ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k)
          * ENNReal.ofReal ((2 * C_W * L * M * ‖rho tau l.1‖)
              * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖) :=
        mul_le_mul_right henorm _
    _ = ENNReal.ofReal ((jbr t ^ P.b * streamSymbolA P t k)
          * ((2 * C_W * L * M * ‖rho tau l.1‖)
              * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by
        rw [← ENNReal.ofReal_mul]
        have h1 : (0 : ℝ) < jbr t ^ P.b := Real.rpow_pos_of_pos (jbr_pos t) _
        have h2 : (0 : ℝ) < streamSymbolA P t k := streamSymbolA_pos P t k
        positivity
    _ ≤ ENNReal.ofReal (Cstar P C_W
          * (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * muw P w t tau
          * (L ^ (1 - P.sigma)
              * (jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖)
              * (symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
                  * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖))) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Cstar P C_W)
          * ENNReal.ofReal (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * ENNReal.ofReal (muw P w t tau)
          * (ENNReal.ofReal (L ^ (1 - P.sigma))
              * ENNReal.ofReal (jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖)
              * ENNReal.ofReal (symbolB P tau (k - l.1) (xi - tau • latticeToEuclidean l.1)
                  * ‖a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖)) := by
        have hC0 : (0 : ℝ) ≤ Cstar P C_W := Cstar_nonneg P hCW0
        have hmu0 : (0 : ℝ) ≤ muw P w t tau := muw_nonneg P has w t tau
        have hp1 : (0 : ℝ) ≤ Cstar P C_W
            * (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma) := mul_nonneg hC0 hW0
        have hp2 : (0 : ℝ) ≤ Cstar P C_W
            * (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma) * muw P w t tau :=
          mul_nonneg hp1 hmu0
        have hq1 : (0 : ℝ) ≤ L ^ (1 - P.sigma)
            * (jbr tau ^ P.b * streamSymbolA P tau l.1 * ‖rho tau l.1‖) :=
          mul_nonneg hLs0 hvar0
        rw [ENNReal.ofReal_mul hp2, ENNReal.ofReal_mul hp1, ENNReal.ofReal_mul hC0,
          ENNReal.ofReal_mul hq1, ENNReal.ofReal_mul hLs0]
    _ ≤ ENNReal.ofReal (Cstar P C_W)
          * ENNReal.ofReal (Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)
          * ENNReal.ofReal (muw P w t tau)
          * (ENNReal.ofReal (L ^ (1 - P.sigma)) * varrho P rho tau l.1
              * Phisharp P a tau (k - l.1)) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        exact le_Phisharp P a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)

/-! ## The `w`-block, and its measurability -/

/-- `eq:P11-majorant`'s `w`-block `Θ_ε(w)·e^{λ̄⟨w⟩^s}·⟨w⟩^σ`, in `ℝ≥0∞`. -/
noncomputable def wblock (P : LDParameters d) (eps : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (FieldTrace.thetaepsHeat eps w
    * Real.exp (lam P 0 * jbr w ^ P.s) * jbr w ^ P.sigma)

theorem continuous_thetaepsHeat (eps : ℝ) :
    Continuous fun w : EuclideanSpace ℝ (Fin d) => FieldTrace.thetaepsHeat eps w := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) => FieldTrace.thetaepsHeat eps w)
      = fun w => (4 * Real.pi * eps ^ 2) ^ (-(d : ℝ) / 2)
          * Real.exp (-(‖w‖ ^ 2) / (4 * eps ^ 2)) := by
    funext w; rw [FieldTrace.thetaepsHeat]
  rw [hfun]
  refine continuous_const.mul (Real.continuous_exp.comp ?_)
  exact (continuous_neg.comp (continuous_norm.pow 2)).div_const _

theorem measurable_wblock (P : LDParameters d) (eps : ℝ) :
    Measurable (wblock P eps) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  exact ((continuous_thetaepsHeat eps).mul
    (Real.continuous_exp.comp (continuous_const.mul
      (FieldTrace.continuous_jbr_rpow P.s)))).mul (FieldTrace.continuous_jbr_rpow P.sigma)

/-! ## Step 1 — the norm of the double Bochner integral -/

/-- **Step 1 of `lem:P11-majorant`.** The modulus of `eq:P11-Hnl`'s double integral is bounded by the
double `lintegral` of the moduli, with the **outer** regularizer factor discarded by `|m| ≤ 1`.

⚠ The outer factor is carried as an **arbitrary bounded symbol `m`**, exactly as item 12 carries it
for `H^in`, and *not* as the concrete `σ_ε(k,ξ)²`. That is what makes this chain independent of
slice 3's repair: `lem:P11-repair-inert` instantiates it at `Π_ε(k)·σ_ε(k,ξ)` for the repaired
model and at `σ_ε(k,ξ)²` for the unrepaired one, and no estimate below inspects which. The **inner**
factor `σ_ε(k−ℓ, ξ−ℓτ)` stays concrete: it comes from the equation's inner `S_ε`, which the repair
does not touch.

`enorm_integral_le_lintegral_enorm` is unconditional — no integrability hypothesis is needed, because
a non-integrable Bochner integral is `0` and the right-hand side is nonnegative. `hsplit` is a naming
hypothesis, exactly as `hHin` is in item 14. -/
theorem enorm_Tnl_le {eps : ℝ} (heps : 0 < eps)
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (a : ℝ → FieldTrace.MixedCoeffField d d)
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k' xi, |m k' xi| ≤ 1)
    (Tnl : ℝ → LatticeVec d → ℂ)
    (hsplit : ∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((m k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((FieldTrace.sepsSymbol eps (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * a tau (k' - l.1) (xi - tau • latticeToEuclidean l.1))
    (t : ℝ) (k : LatticeVec d) :
    ‖Tnl t k‖ₑ
      ≤ ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ := by
  rw [hsplit t k, enorm_neg]
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun tau => ?_)
  refine le_trans (enorm_integral_le_lintegral_enorm _) (lintegral_mono fun xi => ?_)
  set S : ℂ := ∑' l : {l : LatticeVec d // l ≠ 0},
    Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
          (fieldSymbol W (rho tau) l.1)
      * ((FieldTrace.sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
      * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1) with hS
  have hth0 : (0 : ℝ) ≤ FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi) :=
    FieldTrace.thetaepsHeat_nonneg heps _
  calc ‖(FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
          * ((m k xi : ℝ) : ℂ) * S‖ₑ
      = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
          * ENNReal.ofReal |m k xi| * ‖S‖ₑ := by
        rw [enorm_mul, enorm_mul, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hth0]
    _ ≤ ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
          * 1 * ‖S‖ₑ := by
        have hle1 : ENNReal.ofReal |m k xi| ≤ (1 : ℝ≥0∞) := by
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
          exact ENNReal.ofReal_le_ofReal (hm k xi)
        exact mul_le_mul_left (mul_le_mul_right hle1 _) _
    _ = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi)) * ‖S‖ₑ := by
        rw [mul_one]
    _ ≤ _ := mul_le_mul_right (by rw [hS]; exact enorm_tsum_le_tsum_enorm) _

theorem measurable_ofReal_muw (P : LDParameters d) (has : P.a < P.s) (t tau : ℝ) :
    Measurable fun w : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (muw P w t tau) := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (muw P w t tau))
      = fun w : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Amu P t tau)
          + ENNReal.ofReal (jbr w ^ (P.s * alphaP11 P)) * ENNReal.ofReal (Bmu P t tau) := by
    funext w
    exact ofReal_muw_separated P has w t tau
  rw [hfun]
  exact measurable_const.add
    ((ENNReal.measurable_ofReal.comp (FieldTrace.continuous_jbr_rpow _).measurable).mul
      measurable_const)

/-! ## `lem:P11-majorant` -/

/-- **`lem:P11-majorant` (`eq:P11-majorant`, `eq:P11-Cstar`, `eq:P11-mu`) — P11 item 22.**

`⟨t⟩^b·𝒜(t;k,kt)·|T_{LH}+T_{HH}(t,k)| ≤ C_*·∫Θ_ε(w)e^{λ̄⟨w⟩^s}⟨w⟩^σ ∫_0^t μ_w(t,τ)V(τ,k) dτ dw`.

The five landed layers meet here: Step 1 (`enorm_Tnl_le`), the per-`ℓ` integrand bound
(`enorm_summand_le`, itself Steps 2–4 plus the pairing), the reassembly of the `ℓ`-sum into `Vsum` by
`ENNReal.tsum_mul_left`, the substitution `ξ = kt − w` (`lintegral_sub_left_comp`), and the `dτ dw`
interchange (`lintegral_lintegral_muw_comm`).

⚠ Two hypotheses beyond the source's own quantifier ranges:
* `hsplit` is a **naming** hypothesis, not a definition — `T_{LH}+T_{HH}` is named by its formula so
  that the `ℓ`-sum's absolute convergence (P10's `ass:P10-D`) stays visible instead of being hidden
  inside a definition. Same pattern as `hHin` in item 14.
* `hV`, measurability in `τ` of `τ ↦ Vsum P a ρ τ k`, is what the interchange needs. It is genuinely
  not automatic: `Vsum` is a `tsum` over `kstar` whose summand contains
  `Phisharp P a τ (k−ℓ) = ⨆_η …`, an **uncountable** supremum, and `varrho`'s `‖ρ̂(τ,ℓ)‖`. It is
  carried in the narrowest available form — in `τ` alone, never jointly in `(τ,w)` — which is exactly
  what the separation of `μ_w` buys.

Note `0 < T` and `t ∈ Ioc 0 T` of the blueprint's signature are **absent**: the estimate holds at
every real `t`, because the `τ`-window `Ioc 0 t` is empty when `t ≤ 0` and every other step is
pointwise. A strengthening. -/
theorem majorant_le (P : LDParameters d) (has : P.a < P.s) {C_W : ℝ} {eps : ℝ} (heps : 0 < eps)
    (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (hW : ∀ l : LatticeVec d, l ≠ 0 → latticeNorm l * ‖W l‖ ≤ C_W)
    (a : ℝ → FieldTrace.MixedCoeffField d d)
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k' xi, |m k' xi| ≤ 1)
    (Tnl : ℝ → LatticeVec d → ℂ)
    (hsplit : ∀ (t' : ℝ) (k' : LatticeVec d), Tnl t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((m k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((FieldTrace.sepsSymbol eps (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * a tau (k' - l.1) (xi - tau • latticeToEuclidean l.1))
    (t : ℝ) {k : LatticeVec d} (hk : k ≠ 0)
    (hV : Measurable fun tau : ℝ => Vsum P a rho tau k) :
    ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k) * ‖Tnl t k‖ₑ
      ≤ ENNReal.ofReal (Cstar P C_W)
          * ∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w
              * ∫⁻ tau in Set.Ioc (0 : ℝ) t,
                  ENNReal.ofReal (muw P w t tau) * Vsum P a rho tau k := by
  classical
  set c : ℝ≥0∞ := ENNReal.ofReal (jbr t ^ P.b * streamSymbolA P t k) with hc
  -- the pointwise bound on the `(τ, ξ)`-integrand, after the `ℓ`-sum is reassembled
  have hpt : ∀ tau : ℝ, 0 ≤ tau → tau ≤ t → ∀ xi : EuclideanSpace ℝ (Fin d),
      c * (ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ)
        ≤ ENNReal.ofReal (Cstar P C_W)
            * (wblock P eps (t • latticeToEuclidean k - xi)
                * (ENNReal.ofReal (muw P (t • latticeToEuclidean k - xi) t tau)
                    * Vsum P a rho tau k)) := by
    intro tau h0 hle xi
    have hth0 : (0 : ℝ) ≤ FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi) :=
      FieldTrace.thetaepsHeat_nonneg heps _
    -- move the constant onto each summand
    have hmove : c * (ENNReal.ofReal (FieldTrace.thetaepsHeat eps
            (t • latticeToEuclidean k - xi))
          * ∑' l : {l : LatticeVec d // l ≠ 0}, ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                          (fieldSymbol W (rho tau) l.1)
                      * ((FieldTrace.sepsSymbol eps (k - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ)
        = ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                c * ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                          (fieldSymbol W (rho tau) l.1)
                      * ((FieldTrace.sepsSymbol eps (k - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ := by
      rw [ENNReal.tsum_mul_left]
      ring
    rw [hmove]
    -- bound each summand, then reassemble `Vsum`
    have hsum : ∑' l : {l : LatticeVec d // l ≠ 0},
          c * ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                  (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                    (fieldSymbol W (rho tau) l.1)
                * ((FieldTrace.sepsSymbol eps (k - l.1)
                    (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ
        ≤ ENNReal.ofReal (Cstar P C_W)
            * ENNReal.ofReal (Real.exp (lam P 0
                * jbr (t • latticeToEuclidean k - xi) ^ P.s)
                * jbr (t • latticeToEuclidean k - xi) ^ P.sigma)
            * ENNReal.ofReal (muw P (t • latticeToEuclidean k - xi) t tau)
            * Vsum P a rho tau k := by
      rw [Vsum, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun l => by
        rw [hc]; exact enorm_summand_le P has W rho hW a eps h0 hle hk l xi
    refine le_trans (mul_le_mul_right hsum _) (le_of_eq ?_)
    have hexp0 : (0 : ℝ)
        ≤ Real.exp (lam P 0 * jbr (t • latticeToEuclidean k - xi) ^ P.s) := (Real.exp_pos _).le
    have hprod0 : (0 : ℝ) ≤ FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi)
        * Real.exp (lam P 0 * jbr (t • latticeToEuclidean k - xi) ^ P.s) :=
      mul_nonneg hth0 hexp0
    rw [wblock, ENNReal.ofReal_mul hprod0, ENNReal.ofReal_mul hth0, ENNReal.ofReal_mul hexp0]
    ring
  -- assemble
  calc c * ‖Tnl t k‖ₑ
      ≤ c * ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                      (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                    * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                        (fieldSymbol W (rho tau) l.1)
                    * ((FieldTrace.sepsSymbol eps (k - l.1)
                        (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                    * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ :=
        mul_le_mul_right (enorm_Tnl_le heps W rho a m hm Tnl hsplit t k) _
    _ = ∫⁻ tau in Set.Ioc (0 : ℝ) t, c * ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0}, ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                          (fieldSymbol W (rho tau) l.1)
                      * ((FieldTrace.sepsSymbol eps (k - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ :=
        (lintegral_const_mul' _ _ (by rw [hc]; exact ENNReal.ofReal_ne_top)).symm
    _ = ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          c * (ENNReal.ofReal (FieldTrace.thetaepsHeat eps (t • latticeToEuclidean k - xi))
            * ∑' l : {l : LatticeVec d // l ≠ 0}, ‖Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l.1 tau p}
                        (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                      * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
                          (fieldSymbol W (rho tau) l.1)
                      * ((FieldTrace.sepsSymbol eps (k - l.1)
                          (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                      * a tau (k - l.1) (xi - tau • latticeToEuclidean l.1)‖ₑ) :=
        lintegral_congr fun tau =>
          (lintegral_const_mul' _ _ (by rw [hc]; exact ENNReal.ofReal_ne_top)).symm
    _ ≤ ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ xi : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Cstar P C_W)
            * (wblock P eps (t • latticeToEuclidean k - xi)
                * (ENNReal.ofReal (muw P (t • latticeToEuclidean k - xi) t tau)
                    * Vsum P a rho tau k)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun tau htau => ?_
        exact lintegral_mono fun xi => hpt tau htau.1.le htau.2 xi
    _ = ∫⁻ tau in Set.Ioc (0 : ℝ) t, ∫⁻ w : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (Cstar P C_W)
            * (wblock P eps w * (ENNReal.ofReal (muw P w t tau) * Vsum P a rho tau k)) := by
        refine lintegral_congr fun tau => ?_
        exact lintegral_sub_left_comp (t • latticeToEuclidean k)
          (measurable_const.mul ((measurable_wblock P eps).mul
            ((measurable_ofReal_muw P has t tau).mul measurable_const)))
    _ = ENNReal.ofReal (Cstar P C_W) * ∫⁻ tau in Set.Ioc (0 : ℝ) t,
          ∫⁻ w : EuclideanSpace ℝ (Fin d),
            wblock P eps w * (ENNReal.ofReal (muw P w t tau) * Vsum P a rho tau k) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
        exact lintegral_congr fun tau =>
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Cstar P C_W) * ∫⁻ w : EuclideanSpace ℝ (Fin d), wblock P eps w
          * ∫⁻ tau in Set.Ioc (0 : ℝ) t,
              ENNReal.ofReal (muw P w t tau) * Vsum P a rho tau k := by
        rw [lintegral_lintegral_muw_comm P has t (wblock P eps) (measurable_wblock P eps)
          (fun tau => Vsum P a rho tau k) hV]

end LandauDamping.Density
