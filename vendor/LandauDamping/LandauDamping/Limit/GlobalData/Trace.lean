import LandauDamping.Limit.Forcing.TraceReg
import LandauDamping.Gevrey.BootstrapContinuity.Density

/-!
# P22 Layer D item D2 — `eq:P09-Ibounds`, the two Cauchy–Schwarz trace bounds

`GlobalData09.hI1` and `hI2` are the source's `eq:P09-Ibounds`:

    ∫₀^T ⟨τ⟩ 𝖱(τ) dτ ≤ C_{b,1}·Rho_ε(T) ,      ∫₀^T ⟨τ⟩² 𝖱(τ) dτ ≤ C_{b,2}·Rho_ε(T) .

They are pure Cauchy–Schwarz in time — **once the two sides are measured at the same symbol**.
`eq:P09-Rfun` defines `𝖱(t) = ‖𝖠ρ_ε(t)‖_{ℓ²_k}` and `eq:P09-P01quantities` defines
`Rho_ε(T) = (∫₀^T ⟨t⟩^{2b}𝖱(t)²dt)^{1/2}` at the **same** symbol `𝖠`, so

    ∫₀^T⟨τ⟩^{j}𝖱 = ∫₀^T (⟨τ⟩^{j−b})·(⟨τ⟩^{b}𝖱) ≤ (∫₀^∞⟨τ⟩^{2j−2b})^{1/2}·Rho_ε(T) ,

convergent exactly when `2b − 2j > 1`, i.e. `b > 3/2` at `j = 1` and `b > 5/2` at `j = 2`. Both
follow from `LDParameters.hb : 6 < b` with room to spare.

## Why this item is the one GATE P22-A exists for

**At P21's landed density order `σ + 1` this statement is false**, and no constant repairs it: the
Lean `Rho_eps` is built on `LandauDamping.streamSymbolA`, which is
`sobolevGevreyWeight P.sigma (lam P t) P.s`, while `Limit.traceR` was built at `P.sigma + 1`. Put
all the density mass at one mode `|k| = K` on `τ ∈ [0,1]`: the ratio `𝖱/Rho_ε` grows like `K`, the
excess being a **frequency** power, which neither the time weight nor the Gevrey exponential can
pay. `DEC-P22-density-order` records the decision and its price. This module is stated at
`Limit.traceRreg` — order `σ`, punctured lattice, regularized trace (P22 Layer B) — where the two
sides are measured at one and the same symbol and the estimate is a two-line Hölder.

## What the proof spends, and what it does not

Everything except the density's own finiteness is unconditional. In particular:

* **no measurability of `𝖱` in time is assumed.** If `⟨τ⟩^{j}𝖱` fails to be integrable on the
  window, the Bochner integral on the left is Mathlib's junk `0` and the inequality is trivial; and
  in the integrable branch the second Hölder factor `⟨τ⟩^{b}𝖱` inherits its measurability from the
  left-hand integrand by multiplication with the continuous `⟨τ⟩^{b−j}`. This is why the statement
  needs no `Measurable (traceRreg P ε A)` slot, which no landed theorem supplies;
* `hfinRho` — the finiteness of `∫⁻ rhoIntegrand` on each window, which is `GlobalData13.hfinRho`
  — is genuinely needed, and not as bookkeeping: without it `Rho_eps` is the `toReal` of `⊤`, i.e.
  the junk value `0`, and the inequality would be **false** rather than vacuous;
* `Limit.ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand`, the pointwise link
  `⟨τ⟩^{2b}𝖱(τ)² ≤ rhoIntegrand(τ)`, holds with **no** summability hypothesis: on a
  non-summable mode family the real `tsum` inside `𝖱` is `0` while the `[0,∞]` one is `⊤`, so the
  inequality survives in the only direction it is used.

## Interval and regime

Every `d`, every `P`, every `ε`, every coefficient family. The horizons are `0 ≤ T` and the window
is the **half-open** `Set.Ioc 0 T`, which is `Rho_eps`' own. The constants `Limit.Cb1Of` and
`Limit.Cb2Of` are functions of `P` alone — bound outside the horizon, as `GlobalData09`'s `Cb1`,
`Cb2` binders require.

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`: `eq:P09-Ibounds` (the two bounds),
`eq:P09-Rfun` (`𝖱`), `eq:P09-P01quantities` (`Rho_ε`).

## Main declarations

* `Cb1Of`, `Cb2Of`, with `Cb1Of_nonneg` / `Cb1Of_pos` and their `Cb2` siblings.
* `ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand` -- the pointwise link.
* `measurable_rhoIntegrand_of_solution` -- the time-measurability of the density integrand.
* `integral_jbr_rpow_mul_traceRreg_le` -- the Hölder bound at a free time exponent.
* `hI_of_traceRreg` -- items `GlobalData09.hI1` and `hI2`.
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two constants -/

/-- **The tail `L²` mass of a time weight is positive.** The integrand `⟨τ⟩^{β}` is everywhere
positive and `Set.Ioi 0` has infinite volume, so the integral cannot vanish; integrability is
`Limit.integrable_jbr_rpow` at `β < −1`. The sibling of
`LandauDamping.integral_jbr_rpow_Ioi_pos`, at a free exponent. -/
theorem integral_jbr_rpow_Ioi_zero_pos {β : ℝ} (hβ : β < -1) :
    0 < ∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ β := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrable_jbr_rpow hβ).integrableOn).mpr ?_
  · exact Filter.Eventually.of_forall fun τ => (Real.rpow_pos_of_pos (jbr_pos τ) _).le
  · have hsupp : Function.support (fun τ : ℝ => jbr τ ^ β) = Set.univ := by
      ext τ
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
      exact (Real.rpow_pos_of_pos (jbr_pos τ) _).ne'
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- **`eq:P09-Ibounds`' first constant.** `C_{b,1} = (∫₀^∞⟨τ⟩^{2−2b}dτ)^{1/2}`, the `L²(0,∞)`
mass of the time weight `⟨τ⟩^{1−b}`. Finite because `2 − 2b < −1` at `b > 3/2`, which
`LDParameters.hb` gives with room to spare. -/
def Cb1Of (P : LDParameters d) : ℝ :=
  Real.sqrt (∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ (2 - 2 * P.b))

/-- **`eq:P09-Ibounds`' second constant.** `C_{b,2} = (∫₀^∞⟨τ⟩^{4−2b}dτ)^{1/2}`, finite because
`4 − 2b < −1` at `b > 5/2`. -/
def Cb2Of (P : LDParameters d) : ℝ :=
  Real.sqrt (∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ (4 - 2 * P.b))

theorem Cb1Of_nonneg (P : LDParameters d) : 0 ≤ Cb1Of P := Real.sqrt_nonneg _

theorem Cb2Of_nonneg (P : LDParameters d) : 0 ≤ Cb2Of P := Real.sqrt_nonneg _

theorem Cb1Of_pos (P : LDParameters d) : 0 < Cb1Of P := by
  have hb : (6 : ℝ) < P.b := P.hb
  rw [Cb1Of]
  exact Real.sqrt_pos.mpr (integral_jbr_rpow_Ioi_zero_pos (by linarith))

theorem Cb2Of_pos (P : LDParameters d) : 0 < Cb2Of P := by
  have hb : (6 : ℝ) < P.b := P.hb
  rw [Cb2Of]
  exact Real.sqrt_pos.mpr (integral_jbr_rpow_Ioi_zero_pos (by linarith))

/-! ## The pointwise link between `𝖱²` and the density integrand -/

/-- **`⟨τ⟩^{2b}·𝖱(τ)² ≤ rhoIntegrand(τ)`, pointwise and unconditionally.**

`Limit.traceRreg` is the punctured `ℓ²` norm of `𝖠(τ,k)‖ρ̂_ε(τ,k)‖` and
`LandauDamping.rhoIntegrand` is `⟨τ⟩^{2b}` times the `[0,∞]`-valued sum of the *same* squares,
by `Background.streamSymbolA_eq_sobolevGevreyWeight` — this is GATE P22-A's whole content, and it
is why the two sides can be compared at all.

**No summability hypothesis.** On a non-summable mode family the real `tsum` inside `𝖱` takes
Mathlib's junk value `0` while the `ℝ≥0∞` one is `⊤`, so the inequality holds in that branch too;
in the summable branch it is an equality (`ENNReal.ofReal_tsum_of_nonneg`).

Regime: every `d`, every `P`, every `ε`, every family, every real `τ`. Faithfulness: exact. -/
theorem ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand (P : LDParameters d) (ε : ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (τ : ℝ) :
    ENNReal.ofReal (jbr τ ^ (2 * P.b) * traceRreg P ε A τ ^ 2)
      ≤ rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k) τ := by
  classical
  have hFnn : ∀ k : {k : LatticeVec d // k ≠ 0},
      (0 : ℝ) ≤ streamSymbolA P τ k.1 ^ 2 * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2 := by
    intro k
    positivity
  -- `𝖱²` is the real sum of the same summands
  have hsq : traceRreg P ε A τ ^ 2
      = ∑' k : {k : LatticeVec d // k ≠ 0},
          streamSymbolA P τ k.1 ^ 2 * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
        (sobolevGevreyWeight P.sigma (lam P τ) P.s k.1 (τ • latticeToEuclidean k.1)
          * ‖densityTrace ε (A τ 0) τ k.1‖) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rw [traceRreg_eq, punctStreamNormA, Real.sq_sqrt hnn]
    refine tsum_congr fun k => ?_
    rw [streamSymbolA_eq_sobolevGevreyWeight]
    ring
  -- crossing to `[0,∞]` costs nothing in either summability branch
  have hcross : ENNReal.ofReal (traceRreg P ε A τ ^ 2)
      ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
          ENNReal.ofReal (streamSymbolA P τ k.1 ^ 2
            * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2) := by
    by_cases hsum : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
        streamSymbolA P τ k.1 ^ 2 * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2
    · rw [hsq]
      exact le_of_eq (ENNReal.ofReal_tsum_of_nonneg hFnn hsum)
    · rw [hsq, tsum_eq_zero_of_not_summable hsum]
      simp
  have hjnn : (0 : ℝ) ≤ jbr τ ^ (2 * P.b) := Real.rpow_nonneg (jbr_pos τ).le _
  rw [rhoIntegrand, ENNReal.ofReal_mul hjnn]
  exact mul_le_mul_right hcross _

/-! ## Measurability of the density integrand in time -/

/-- **The density integrand is measurable in time**, from the modewise measurability of the
regularized trace alone.

`LandauDamping.streamSymbolA P · k` is continuous in the time — it is
`exp(λ(t)⟨k,tk⟩^{s})·⟨k,tk⟩^{σ}` with `LandauDamping.continuous_lam` and the continuity of
`t ↦ t·k` — and the mode index is countable, so `Measurable.tsum` assembles the sum.

Regime: every `d`, every `P`, every `ε`, every family. Faithfulness: exact (helper). -/
theorem measurable_rhoIntegrand_of_solution (P : LDParameters d) (ε : ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d,
      Measurable fun t : ℝ => densityTrace ε (A t 0) t k) :
    Measurable (rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k)) := by
  classical
  have hline : ∀ k : LatticeVec d,
      Continuous fun t : ℝ => t • latticeToEuclidean k :=
    fun k => continuous_id.smul continuous_const
  have hstream : ∀ k : LatticeVec d, Continuous fun t : ℝ => streamSymbolA P t k := by
    intro k
    have h1 : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) ^ P.s :=
      (continuous_mixedBracket_rpow P.s k).comp (hline k)
    have h2 : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) ^ P.sigma :=
      (continuous_mixedBracket_rpow P.sigma k).comp (hline k)
    exact (((continuous_lam P).mul h1).rexp).mul h2
  have hjbr : Measurable fun t : ℝ => ENNReal.ofReal (jbr t ^ (2 * P.b)) :=
    ((continuous_jbr.rpow_const fun t => Or.inl (jbr_pos t).ne').measurable).ennreal_ofReal
  have hterm : ∀ k : {k : LatticeVec d // k ≠ 0},
      Measurable fun t : ℝ => ENNReal.ofReal
        (streamSymbolA P t k.1 ^ 2 * ‖densityTrace ε (A t 0) t k.1‖ ^ 2) :=
    fun k => ((((hstream k.1).measurable).pow_const 2).mul
      (((hmeas k.1).norm).pow_const 2)).ennreal_ofReal
  have hrw : rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k)
      = fun t : ℝ => ENNReal.ofReal (jbr t ^ (2 * P.b))
        * ∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
            (streamSymbolA P t k.1 ^ 2 * ‖densityTrace ε (A t 0) t k.1‖ ^ 2) := rfl
  rw [hrw]
  exact hjbr.mul (Measurable.tsum hterm)

/-! ## The Hölder bound, at a free time exponent -/

/-- **`eq:P09-Ibounds` at a free time exponent `j`.**

    ∫_{(0,T]} ⟨τ⟩^{j}·𝖱(τ) dτ ≤ (∫_{(0,∞)}⟨τ⟩^{2j−2b})^{1/2}·Rho_ε(T) ,

for every `j` with `2j − 2b < −1`. Both `GlobalData09.hI1` (`j = 1`) and `hI2` (`j = 2`) are
instances.

Three steps. **(i)** If the left integrand is not integrable on the window the Bochner integral is
`0` and the bound is trivial — this is what removes any need for a measurability hypothesis on
`𝖱`. **(ii)** In the integrable branch, split `⟨τ⟩^{j}𝖱 = (⟨τ⟩^{j−b})·(⟨τ⟩^{b}𝖱)`; the second
factor is measurable because it is `⟨τ⟩^{b−j}` times the first integrand. **(iii)** Hölder at
`p = q = 2` (`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`), then bound the first factor's
`L²` mass by its tail integral over `Set.Ioi 0` and the second's by
`Limit.ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand` and
`LandauDamping.Rho_eps_eq_sqrt_integral`.

Regime: every `d`, every `P`, every `ε`, every family, every `0 ≤ T` and every `j` with
`2j − 2b < −1`. Faithfulness: exact. -/
theorem integral_jbr_rpow_mul_traceRreg_le (P : LDParameters d) {ε : ℝ}
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hmeasRho : Measurable (rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k)))
    (hfinRho : ∀ T : ℝ, 0 ≤ T →
      (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k) t) ≠ ⊤)
    {j : ℝ} (hj : 2 * j - 2 * P.b < -1) {T : ℝ} (hT : 0 ≤ T) :
    (∫ τ in Set.Ioc 0 T, jbr τ ^ j * traceRreg P ε A τ)
      ≤ Real.sqrt (∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ (2 * j - 2 * P.b))
        * Rho_eps P (fun t k => densityTrace ε (A t 0) t k) T := by
  classical
  set rhohat : ℝ → LatticeVec d → ℂ := fun t k => densityTrace ε (A t 0) t k with hrhodef
  set f : ℝ → ℝ := fun τ => (rhoIntegrand P rhohat τ).toReal with hfdef
  have hCnn : (0 : ℝ) ≤ Real.sqrt (∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ (2 * j - 2 * P.b)) :=
    Real.sqrt_nonneg _
  have hRhonn : (0 : ℝ) ≤ Rho_eps P rhohat T := Rho_eps_nonneg _ _ _
  by_cases hint : IntegrableOn (fun τ => jbr τ ^ j * traceRreg P ε A τ) (Set.Ioc 0 T) volume
  · -- the two Hölder factors
    set u : ℝ → ℝ := fun τ => jbr τ ^ (j - P.b) with hudef
    set v : ℝ → ℝ := fun τ => jbr τ ^ P.b * traceRreg P ε A τ with hvdef
    have hunn : ∀ τ : ℝ, 0 ≤ u τ := fun τ => Real.rpow_nonneg (jbr_pos τ).le _
    have hvnn : ∀ τ : ℝ, 0 ≤ v τ := fun τ =>
      mul_nonneg (Real.rpow_nonneg (jbr_pos τ).le _) (traceRreg_nonneg P ε A τ)
    have hsplit : ∀ τ : ℝ, u τ * v τ = jbr τ ^ j * traceRreg P ε A τ := by
      intro τ
      rw [hudef, hvdef, ← mul_assoc, ← Real.rpow_add (jbr_pos τ),
        show j - P.b + P.b = j by ring]
    have hucont : Continuous u :=
      continuous_jbr.rpow_const fun τ => Or.inl (jbr_pos τ).ne'
    have hgmeas : AEStronglyMeasurable (fun τ => jbr τ ^ j * traceRreg P ε A τ)
        (volume.restrict (Set.Ioc (0 : ℝ) T)) := hint.1
    have hvmeas : AEStronglyMeasurable v (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      have hc : Continuous fun τ : ℝ => jbr τ ^ (P.b - j) :=
        continuous_jbr.rpow_const fun τ => Or.inl (jbr_pos τ).ne'
      refine (hc.aestronglyMeasurable.mul hgmeas).congr
        (Filter.Eventually.of_forall fun τ => ?_)
      change jbr τ ^ (P.b - j) * (jbr τ ^ j * traceRreg P ε A τ)
        = jbr τ ^ P.b * traceRreg P ε A τ
      rw [← mul_assoc, ← Real.rpow_add (jbr_pos τ), show P.b - j + j = P.b by ring]
    -- the density side
    have hfint : IntegrableOn f (Set.Ioc 0 T) volume :=
      integrableOn_rhoIntegrand_toReal P rhohat hmeasRho hT (hfinRho T hT)
    have hae : ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), rhoIntegrand P rhohat τ < ⊤ :=
      ae_lt_top hmeasRho (hfinRho T hT)
    have hvsq : ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), ‖‖v τ‖ ^ 2‖ ≤ f τ := by
      filter_upwards [hae] with τ hτ
      have hid : v τ ^ 2 = jbr τ ^ (2 * P.b) * traceRreg P ε A τ ^ 2 := by
        have hpow : (jbr τ ^ P.b) ^ 2 = jbr τ ^ (2 * P.b) := by
          rw [← Real.rpow_natCast (jbr τ ^ P.b) 2, ← Real.rpow_mul (jbr_pos τ).le]
          congr 1
          push_cast
          ring
        rw [hvdef, mul_pow, hpow]
      have hle := ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand P ε A τ
      rw [← hid] at hle
      have hreal : v τ ^ 2 ≤ f τ :=
        (ENNReal.ofReal_le_iff_le_toReal hτ.ne).mp hle
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v τ‖ ^ 2),
        Real.norm_eq_abs, abs_of_nonneg (hvnn τ)]
      exact hreal
    have hv2int : Integrable (fun τ => ‖v τ‖ ^ 2)
        (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      hfint.mono' (hvmeas.norm.pow 2) hvsq
    -- the two `MemLp` slots of Hölder
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hu2 : ∀ τ : ℝ, ‖u τ‖ ^ 2 = jbr τ ^ (2 * j - 2 * P.b) := by
      intro τ
      rw [hudef, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (jbr_pos τ).le _),
        ← Real.rpow_natCast (jbr τ ^ (j - P.b)) 2, ← Real.rpow_mul (jbr_pos τ).le]
      congr 1
      push_cast
      ring
    have hu2int : Integrable (fun τ => ‖u τ‖ ^ 2)
        (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      refine ((integrable_jbr_rpow hj).integrableOn (s := Set.Ioc (0 : ℝ) T)).congr ?_
      exact Filter.Eventually.of_forall fun τ => (hu2 τ).symm
    have humem : MemLp u (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      rw [h2]
      exact (memLp_two_iff_integrable_sq_norm hucont.aestronglyMeasurable).mpr hu2int
    have hvmem : MemLp v (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      rw [h2]
      exact (memLp_two_iff_integrable_sq_norm hvmeas).mpr hv2int
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := volume.restrict (Set.Ioc (0 : ℝ) T)) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hunn) (Filter.Eventually.of_forall hvnn) humem hvmem
    -- identify the three integrals
    have hprod : (∫ τ in Set.Ioc 0 T, u τ * v τ)
        = ∫ τ in Set.Ioc 0 T, jbr τ ^ j * traceRreg P ε A τ :=
      integral_congr_ae (Filter.Eventually.of_forall fun τ => hsplit τ)
    have hupow : (∫ τ in Set.Ioc 0 T, u τ ^ (2 : ℝ))
        = ∫ τ in Set.Ioc 0 T, jbr τ ^ (2 * j - 2 * P.b) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      change u τ ^ (2 : ℝ) = jbr τ ^ (2 * j - 2 * P.b)
      rw [← hu2 τ, Real.norm_eq_abs, abs_of_nonneg (hunn τ),
        ← Real.rpow_natCast (u τ) 2]
      congr 1
    have hvpow : (∫ τ in Set.Ioc 0 T, v τ ^ (2 : ℝ))
        = ∫ τ in Set.Ioc 0 T, ‖v τ‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      change v τ ^ (2 : ℝ) = ‖v τ‖ ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (hvnn τ), ← Real.rpow_natCast (v τ) 2]
      congr 1
    -- the first factor, against its tail integral
    have hufac : (∫ τ in Set.Ioc 0 T, u τ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ Real.sqrt (∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ (2 * j - 2 * P.b)) := by
      rw [hupow, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_le_sqrt (setIntegral_mono_set
        ((integrable_jbr_rpow hj).integrableOn) ?_ ?_)
      · exact Filter.Eventually.of_forall fun τ => (Real.rpow_pos_of_pos (jbr_pos τ) _).le
      · exact Filter.Eventually.of_forall fun τ hτ => hτ.1
    -- the second factor, against `Rho_ε`
    have hvfac : (∫ τ in Set.Ioc 0 T, v τ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ Rho_eps P rhohat T := by
      rw [hvpow, ← Real.sqrt_eq_rpow,
        Rho_eps_eq_sqrt_integral P rhohat hmeasRho hT (hfinRho T hT)]
      refine Real.sqrt_le_sqrt (integral_mono_ae hv2int hfint ?_)
      filter_upwards [hvsq] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v τ‖ ^ 2)] at hτ
      exact hτ
    have hchain : (∫ τ in Set.Ioc 0 T, u τ * v τ)
        ≤ Real.sqrt (∫ τ in Set.Ioi (0 : ℝ), jbr τ ^ (2 * j - 2 * P.b))
          * Rho_eps P rhohat T := by
      refine le_trans hholder ?_
      refine mul_le_mul hufac hvfac ?_ hCnn
      exact Real.rpow_nonneg (integral_nonneg fun τ => Real.rpow_nonneg (hvnn τ) _) _
    rwa [hprod] at hchain
  · rw [integral_undef hint]
    exact mul_nonneg hCnn hRhonn

/-! ## The two clauses -/

/-- **P22 item D2 — `GlobalData09.hI1` and `hI2` at the regularized density scalar.**

    ∫_{(0,T]}⟨τ⟩𝖱 ≤ C_{b,1}·Rho_ε(T) ,     ∫_{(0,T]}⟨τ⟩²𝖱 ≤ C_{b,2}·Rho_ε(T) ,

for every `0 ≤ T`, at `𝖱 := Limit.traceRreg P ε A` and `ρ̂ := FieldTrace.densityTrace ε (A · 0) ·`,
i.e. at exactly the pair `GlobalData09` pins together. The exponents `2·1 − 2b < −1` and
`2·2 − 2b < −1` are `LDParameters.hb : 6 < b`.

⚠ **This is the item GATE P22-A exists for.** At P21's landed `Limit.traceR` — Sobolev order
`σ + 1`, full lattice, bare trace — the statement is false at every constant; see the module
docstring and `DEC-P22-density-order`.

Regime: `0 ≤ T`, the half-open window `Set.Ioc 0 T`; every `d`, every `P`, every `ε`, every
coefficient family whose density integrand is measurable in time and has finite window mass.

Faithfulness: exact — `GlobalData09.hI1`/`hI2` character for character at
`Cb1 := Limit.Cb1Of P`, `Cb2 := Limit.Cb2Of P`. -/
theorem hI_of_traceRreg (P : LDParameters d) {ε : ℝ}
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, Measurable fun t : ℝ => densityTrace ε (A t 0) t k)
    (hfinRho : ∀ T : ℝ, 0 ≤ T →
      (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k) t) ≠ ⊤) :
    (∀ T : ℝ, 0 ≤ T →
      (∫ τ in Set.Ioc 0 T, jbr τ * traceRreg P ε A τ)
        ≤ Cb1Of P * Rho_eps P (fun t k => densityTrace ε (A t 0) t k) T)
    ∧ (∀ T : ℝ, 0 ≤ T →
      (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * traceRreg P ε A τ)
        ≤ Cb2Of P * Rho_eps P (fun t k => densityTrace ε (A t 0) t k) T) := by
  have hb : (6 : ℝ) < P.b := P.hb
  have hmeasRho := measurable_rhoIntegrand_of_solution P ε A hmeas
  constructor
  · intro T hT
    have h := integral_jbr_rpow_mul_traceRreg_le P A hmeasRho hfinRho
      (j := (1 : ℝ)) (by linarith) hT
    rw [show (2 : ℝ) * 1 - 2 * P.b = 2 - 2 * P.b by ring] at h
    rw [Cb1Of]
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    change jbr τ * traceRreg P ε A τ = jbr τ ^ (1 : ℝ) * traceRreg P ε A τ
    rw [Real.rpow_one]
  · intro T hT
    have h := integral_jbr_rpow_mul_traceRreg_le P A hmeasRho hfinRho
      (j := (2 : ℝ)) (by linarith) hT
    rw [show (2 : ℝ) * 2 - 2 * P.b = 4 - 2 * P.b by ring] at h
    rw [Cb2Of]
    exact h

end

end Limit

end LandauDamping
