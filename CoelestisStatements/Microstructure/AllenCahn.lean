import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# MK-13 · Allen–Cahn equation: gradient flow, energy decrease, tanh standing wave (statement)

**Theory.** (Allen and Cahn 1979, antiphase-boundary motion.) A non-conserved order parameter
`φ(t, x)` (for example the long-range order of an ordering alloy) relaxes by the Allen–Cahn
equation `∂ₜφ = ε² ∂ₓ²φ − (φ³ − φ)`, the `L²` gradient flow of the Ginzburg–Landau energy
`E[φ] = ∫ (ε² (∂ₓφ)²/2 + (φ² − 1)²/4) dx` (double well `(φ² − 1)²/4`, ordered phases `φ = ±1`,
gradient coefficient `ε²`, so `ε` sets the interface width). Two consequences are stated here:

* **(i) Standing wave.** `φ(x) = tanh(x / (√2 ε))` solves the stationary equation
  `ε² φ″ = φ³ − φ` and connects the phases: `φ → 1` as `x → +∞`, `φ → −1` as `x → −∞`
  (MK-13.1–13.3). Checked by hand: `φ′ = (1 − φ²)/(√2 ε)`, `φ″ = −φ(1 − φ²)/ε²`, so
  `ε² φ″ = φ³ − φ`.
* **(ii) Energy decrease.** For an `L`-periodic solution, with `E(t) = ∫₀^L (…) dx` over one period,
  `dE/dt = −∫₀^L (∂ₜφ)² dx ≤ 0` (MK-13.4–13.7). Derivation: differentiate under the integral,
  integrate `ε² ∂ₓφ ∂ₓ∂ₜφ` by parts over a period (the boundary term cancels by periodicity), and use
  the equation: `∫ (−ε² ∂ₓ²φ + φ³ − φ) ∂ₜφ = −∫ (∂ₜφ)²`. Both formulas of the task check out as
  stated; nothing had to be corrected.

**Setting.** One space dimension, real-valued `φ : ℝ → ℝ → ℝ` written `φ t x`. Derivatives are
Mathlib's (`deriv`, `HasDerivAt`); `∫ x in (0)..L` is the interval integral. Two versions of (ii):
* `hasDerivAt_allenCahnEnergy` / `allenCahnEnergy_antitone`: the partial derivatives are given as
  functions `φt = ∂ₜφ`, `φx = ∂ₓφ`, `φxx = ∂ₓ²φ`, `φxt = ∂ₜ∂ₓφ` through explicit `HasDerivAt`
  hypotheses, with the equality of mixed partials `∂ₓ(∂ₜφ) = ∂ₜ(∂ₓφ)` (`hMixed`) and joint
  continuity of `φ, φx, φxx, φt, φxt` on `ℝ²` (which justifies differentiating under the integral)
  stated as hypotheses;
* `hasDerivAt_allenCahnEnergy_of_contDiff` / `allenCahnEnergy_antitone_of_contDiff`: the single
  hypothesis that `(t, x) ↦ φ t x` is `C²` on `ℝ²` (Mathlib `ContDiff ℝ 2`), with the equation written
  with `deriv`; every hypothesis of the first version follows from it.
Periodicity is `φ t (x + L) = φ t x` for all `t, x`; `ε` is any real in (ii) and `ε > 0` in (i).
The energy is defined with `deriv (φ t)`, i.e. without reference to the supplied `φx`.

**Not covered here.** Existence, uniqueness and regularity of solutions (they are assumed); the
gradient-flow structure as an identity of `L²` gradients (the first variation `δE/δφ`); fields that are
only `C²` on a strip or for `t ≥ 0`; higher dimensions, non-periodic or Neumann boundary conditions
and the whole line; stability of the tanh wave, travelling waves for asymmetric wells; the
sharp-interface limit (motion by mean curvature, MK-14) and `t^(1/2)` coarsening (MK-11).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Microstructure/AllenCahn.lean` under the same names.
-/

namespace Coelestis.Microstructure

open Real Filter Topology MeasureTheory Set Function

/-- The Allen–Cahn standing wave `φ(x) = tanh(x / (√2 ε))`. -/
noncomputable def allenCahnWave (ε x : ℝ) : ℝ := tanh (x / (√2 * ε))

/-- Ginzburg–Landau energy of one period of a field `φ(t, x)` at time `t`:
`E(t) = ∫₀^L (ε² (∂ₓφ)²/2 + (φ² − 1)²/4) dx`, with `∂ₓφ` the Mathlib derivative `deriv (φ t)`. -/
noncomputable def allenCahnEnergy (ε L : ℝ) (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (ε ^ 2 * deriv (φ t) x ^ 2 / 2 + (φ t x ^ 2 - 1) ^ 2 / 4)

/-! ### (i) The tanh standing wave -/

/-- MK-13.1: the standing wave solves the stationary Allen–Cahn equation `ε² φ″ = φ³ − φ`. -/
theorem allenCahnWave_ode {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ε ^ 2 * deriv (deriv (allenCahnWave ε)) x = allenCahnWave ε x ^ 3 - allenCahnWave ε x := by
  have h := PhaseTransformations.tanhProfile_isCahnHilliardInterface
    (κ := ε ^ 2 / 2) (W := 1 / 4) (by positivity) (by norm_num) x
  rw [← allenCahnWave_eq hε] at h
  have hd : deriv (PhaseTransformations.doubleWell (1 / 4)) (allenCahnWave ε x) =
      allenCahnWave ε x ^ 3 - allenCahnWave ε x := by
    have hh : HasDerivAt (fun c : ℝ => (1 / 4 : ℝ) * (c ^ 2 - 1) ^ 2)
        (1 / 4 * ((2 : ℕ) * (allenCahnWave ε x ^ 2 - 1) ^ (2 - 1) *
          ((2 : ℕ) * allenCahnWave ε x ^ (2 - 1)))) (allenCahnWave ε x) :=
      (((hasDerivAt_pow 2 (allenCahnWave ε x)).sub_const 1).fun_pow 2).const_mul (1 / 4 : ℝ)
    change deriv (fun c : ℝ => (1 / 4 : ℝ) * (c ^ 2 - 1) ^ 2) _ = _
    rw [hh.deriv]; push_cast; ring
  rw [hd] at h
  linarith

/-- MK-13.2: the wave tends to the phase `φ = 1` as `x → +∞`. -/
theorem tendsto_allenCahnWave_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (allenCahnWave ε) atTop (𝓝 1) := by
  rw [allenCahnWave_eq hε]
  exact PhaseTransformations.tendsto_tanhProfile_atTop
    (sqrt_pos.2 (div_pos (by positivity) (by norm_num)))

/-- MK-13.3: the wave tends to the phase `φ = −1` as `x → −∞`. -/
theorem tendsto_allenCahnWave_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (allenCahnWave ε) atBot (𝓝 (-1)) := by
  rw [allenCahnWave_eq hε]
  exact PhaseTransformations.tendsto_tanhProfile_atBot
    (sqrt_pos.2 (div_pos (by positivity) (by norm_num)))

/-! ### (ii) Energy dissipation -/

/-- A derivative of an `L`-periodic function is `L`-periodic. -/
private lemma periodic_of_hasDerivAt {L : ℝ} {f f' : ℝ → ℝ} (hPer : ∀ x, f (x + L) = f x)
    (hD : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) : f' (x + L) = f' x := by
  have h1 : HasDerivAt (f ∘ fun y => y + L) (f' (x + L) * 1) x :=
    (hD (x + L)).comp x ((hasDerivAt_id' x).add_const L)
  rw [mul_one] at h1
  have h2 : (f ∘ fun y => y + L) = f := funext hPer
  rw [h2] at h1
  exact h1.unique (hD x)

/-- MK-13.4: energy identity `dE/dt = −∫₀^L (∂ₜφ)² dx` for an `L`-periodic solution of the
Allen–Cahn equation `∂ₜφ = ε²∂ₓ²φ − (φ³ − φ)`, with the needed smoothness as explicit hypotheses. -/
theorem hasDerivAt_allenCahnEnergy {ε L : ℝ} {φ φt φx φxx φxt : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, φ t (x + L) = φ t x)
    (hDx : ∀ t x, HasDerivAt (φ t) (φx t x) x)
    (hDxx : ∀ t x, HasDerivAt (φx t) (φxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => φ s x) (φt t x) t)
    (hDxt : ∀ t x, HasDerivAt (fun s => φx s x) (φxt t x) t)
    (hMixed : ∀ t x, HasDerivAt (φt t) (φxt t x) x)
    (hCont : Continuous (uncurry φ)) (hContX : Continuous (uncurry φx))
    (hContXX : Continuous (uncurry φxx)) (hContT : Continuous (uncurry φt))
    (hContXT : Continuous (uncurry φxt))
    (hPDE : ∀ t x, φt t x = ε ^ 2 * φxx t x - (φ t x ^ 3 - φ t x)) (t₀ : ℝ) :
    HasDerivAt (allenCahnEnergy ε L φ) (-∫ x in (0 : ℝ)..L, φt t₀ x ^ 2) t₀ := by
  have c0 : Continuous fun p : ℝ × ℝ => φ p.1 p.2 := hCont
  have c1 : Continuous fun p : ℝ × ℝ => φx p.1 p.2 := hContX
  have c2 : Continuous fun p : ℝ × ℝ => φt p.1 p.2 := hContT
  have c3 : Continuous fun p : ℝ × ℝ => φxt p.1 p.2 := hContXT
  set F : ℝ → ℝ → ℝ := fun t x => ε ^ 2 * φx t x ^ 2 / 2 + (φ t x ^ 2 - 1) ^ 2 / 4 with hFdef
  set F' : ℝ → ℝ → ℝ := fun t x =>
    ε ^ 2 * φx t x * φxt t x + (φ t x ^ 2 - 1) * φ t x * φt t x with hF'def
  have hE : allenCahnEnergy ε L φ = fun t => ∫ x in (0 : ℝ)..L, F t x := by
    funext t
    unfold allenCahnEnergy
    congr 1; funext x
    rw [(hDx t x).deriv]
  have hFc : ∀ t, Continuous (F t) := fun t => by
    have a : Continuous (φx t) := c1.comp (Continuous.prodMk_right t)
    have b : Continuous (φ t) := c0.comp (Continuous.prodMk_right t)
    simp only [hFdef]; fun_prop
  have hF'c : Continuous (uncurry F') := by
    show Continuous fun p : ℝ × ℝ => ε ^ 2 * φx p.1 p.2 * φxt p.1 p.2 +
      (φ p.1 p.2 ^ 2 - 1) * φ p.1 p.2 * φt p.1 p.2
    fun_prop
  have hderiv : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t := by
    intro t x
    have h := (((hDxt t x).fun_pow 2).const_mul (ε ^ 2)).div_const 2 |>.add
      ((((hDt t x).fun_pow 2).sub_const 1).fun_pow 2 |>.div_const 4)
    refine h.congr_deriv ?_
    simp only [hF'def]; push_cast; ring
  obtain ⟨C, hC⟩ := (isCompact_closedBall t₀ 1 |>.prod (isCompact_uIcc (a := (0 : ℝ)) (b := L)))
    |>.exists_bound_of_continuousOn hF'c.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := L) (F := F) (F' := F') (x₀ := t₀) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => (hFc t).aestronglyMeasurable)
    ((hFc t₀).intervalIntegrable _ _)
    ((hF'c.comp (Continuous.prodMk_right t₀)).aestronglyMeasurable)
    (ae_of_all _ fun x hx t ht => hC (t, x) ⟨ht, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun x _ t _ => hderiv t x)
  rw [hE]
  refine key.2.congr_deriv ?_
  -- integration by parts in `x`
  have hcx : Continuous (φx t₀) := c1.comp (Continuous.prodMk_right t₀)
  have hcxx : Continuous (φxx t₀) := hContXX.comp (Continuous.prodMk_right t₀)
  have hct : Continuous (φt t₀) := c2.comp (Continuous.prodMk_right t₀)
  have hcxt : Continuous (φxt t₀) := c3.comp (Continuous.prodMk_right t₀)
  have hc0 : Continuous (φ t₀) := c0.comp (Continuous.prodMk_right t₀)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun x _ => hDxx t₀ x) (fun x _ => hMixed t₀ x)
    (hcxx.intervalIntegrable _ _) (hcxt.intervalIntegrable _ _)
  have hPx : φx t₀ L = φx t₀ 0 := by
    simpa using periodic_of_hasDerivAt (hPer t₀) (hDx t₀) 0
  have hPt : φt t₀ L = φt t₀ 0 := by
    have hP : ∀ x, φt t₀ (x + L) = φt t₀ x := fun x => by
      have h1 : HasDerivAt (fun s => φ s (x + L)) (φt t₀ (x + L)) t₀ := hDt t₀ (x + L)
      have h2 : (fun s => φ s (x + L)) = fun s => φ s x := funext fun s => hPer s x
      rw [h2] at h1
      exact h1.unique (hDt t₀ x)
    simpa using hP 0
  rw [hPx, hPt, sub_self, zero_sub] at hparts
  have hsplit : ∫ x in (0 : ℝ)..L, F' t₀ x =
      ε ^ 2 * (∫ x in (0 : ℝ)..L, φx t₀ x * φxt t₀ x) +
        ∫ x in (0 : ℝ)..L, (φ t₀ x ^ 2 - 1) * φ t₀ x * φt t₀ x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · congr 1; funext x; simp only [hF'def]; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hcomb : ∫ x in (0 : ℝ)..L, -(φt t₀ x ^ 2) =
      ε ^ 2 * (-∫ x in (0 : ℝ)..L, φxx t₀ x * φt t₀ x) +
        ∫ x in (0 : ℝ)..L, (φ t₀ x ^ 2 - 1) * φ t₀ x * φt t₀ x := by
    rw [mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext x
    rw [hPDE t₀ x]; ring
  rw [hsplit, hparts, ← hcomb, intervalIntegral.integral_neg]

/-- MK-13.5: the dissipation is non-negative, `−∫₀^L (∂ₜφ)² ≤ 0` for `L ≥ 0`, and hence `E` is
non-increasing in time. -/
theorem allenCahnEnergy_antitone {ε L : ℝ} {φ φt φx φxx φxt : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (hPer : ∀ t x, φ t (x + L) = φ t x)
    (hDx : ∀ t x, HasDerivAt (φ t) (φx t x) x)
    (hDxx : ∀ t x, HasDerivAt (φx t) (φxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => φ s x) (φt t x) t)
    (hDxt : ∀ t x, HasDerivAt (fun s => φx s x) (φxt t x) t)
    (hMixed : ∀ t x, HasDerivAt (φt t) (φxt t x) x)
    (hCont : Continuous (uncurry φ)) (hContX : Continuous (uncurry φx))
    (hContXX : Continuous (uncurry φxx)) (hContT : Continuous (uncurry φt))
    (hContXT : Continuous (uncurry φxt))
    (hPDE : ∀ t x, φt t x = ε ^ 2 * φxx t x - (φ t x ^ 3 - φ t x)) :
    (∀ t, -∫ x in (0 : ℝ)..L, φt t x ^ 2 ≤ 0) ∧ Antitone (allenCahnEnergy ε L φ) := by
  have hD := hasDerivAt_allenCahnEnergy hPer hDx hDxx hDt hDxt hMixed hCont hContX hContXX
    hContT hContXT hPDE
  have hnp : ∀ t, -∫ x in (0 : ℝ)..L, φt t x ^ 2 ≤ 0 := fun t =>
    neg_nonpos.2 (intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _)
  refine ⟨hnp, antitone_of_deriv_nonpos (fun t => (hD t).differentiableAt) fun t => ?_⟩
  rw [(hD t).deriv]
  exact hnp t

/-- MK-13.6: the energy identity for a `C²` field. If `(t, x) ↦ φ(t, x)` is `C²` on `ℝ²`,
`L`-periodic in `x`, and solves `∂ₜφ = ε²∂ₓ²φ − (φ³ − φ)` (Mathlib `deriv` in each variable), then
`dE/dt = −∫₀^L (∂ₜφ)² dx`. The smoothness hypotheses of MK-13.4, including the equality of mixed
partials, are derived from `C²` (Schwarz's theorem, `ContDiffAt.isSymmSndFDerivAt`). -/
theorem hasDerivAt_allenCahnEnergy_of_contDiff {ε L : ℝ} {φ : ℝ → ℝ → ℝ}
    (hC2 : ContDiff ℝ 2 (uncurry φ))
    (hPer : ∀ t x, φ t (x + L) = φ t x)
    (hPDE : ∀ t x, deriv (fun s => φ s x) t =
      ε ^ 2 * deriv (deriv (φ t)) x - (φ t x ^ 3 - φ t x)) (t₀ : ℝ) :
    HasDerivAt (allenCahnEnergy ε L φ) (-∫ x in (0 : ℝ)..L, deriv (fun s => φ s x) t₀ ^ 2) t₀ := by
  set f := uncurry φ with hf
  set Df := fderiv ℝ f with hDf
  set D2 := fderiv ℝ Df with hD2
  have hDfC : ContDiff ℝ 1 Df := hC2.fderiv_right (by norm_num)
  have hDfc : Continuous Df := hC2.continuous_fderiv (by norm_num)
  have hD2c : Continuous D2 := hDfC.continuous_fderiv (by norm_num)
  have hfd : ∀ p, HasFDerivAt f (Df p) p := fun p =>
    (hC2.differentiable (by norm_num) p).hasFDerivAt
  have hDfd : ∀ p, HasFDerivAt Df (D2 p) p := fun p =>
    (hDfC.differentiable (by norm_num) p).hasFDerivAt
  have hsymm : ∀ p v w, D2 p v w = D2 p w v := fun p =>
    (hC2.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  -- paths in the two coordinate directions
  have hpx : ∀ t x, HasDerivAt (fun y : ℝ => (t, y)) ((0 : ℝ), (1 : ℝ)) x := fun t x =>
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have hpt : ∀ t x, HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t := fun t x =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  set φx : ℝ → ℝ → ℝ := fun t x => Df (t, x) (0, 1) with hφx
  set φt : ℝ → ℝ → ℝ := fun t x => Df (t, x) (1, 0) with hφt
  set φxx : ℝ → ℝ → ℝ := fun t x => D2 (t, x) (0, 1) (0, 1) with hφxx
  set φxt : ℝ → ℝ → ℝ := fun t x => D2 (t, x) (1, 0) (0, 1) with hφxt
  have hDx : ∀ t x, HasDerivAt (φ t) (φx t x) x := fun t x =>
    (hfd (t, x)).comp_hasDerivAt x (hpx t x)
  have hDt : ∀ t x, HasDerivAt (fun s => φ s x) (φt t x) t := fun t x =>
    (hfd (t, x)).comp_hasDerivAt (l := f) (f := fun s : ℝ => (s, x)) t (hpt t x)
  have hclm : ∀ (v : ℝ × ℝ) (g : ℝ → ℝ × ℝ) (g' : ℝ × ℝ) (s : ℝ), HasDerivAt g g' s →
      HasDerivAt (fun y => Df (g y) v) (D2 (g s) g' v) s := fun v g g' s hg => by
    have h := ((hDfd (g s)).comp_hasDerivAt s hg).clm_apply (hasDerivAt_const s v)
    simpa using h
  have hDxx : ∀ t x, HasDerivAt (φx t) (φxx t x) x := fun t x => hclm _ _ _ _ (hpx t x)
  have hDxt : ∀ t x, HasDerivAt (fun s => φx s x) (φxt t x) t := fun t x =>
    hclm _ _ _ _ (hpt t x)
  have hMixed : ∀ t x, HasDerivAt (φt t) (φxt t x) x := fun t x => by
    have h := hclm ((1 : ℝ), (0 : ℝ)) _ _ _ (hpx t x)
    rwa [hsymm] at h
  have hCont : Continuous (uncurry φ) := hC2.continuous
  have hContX : Continuous (uncurry φx) := by
    show Continuous fun p : ℝ × ℝ => Df (p.1, p.2) (0, 1)
    simp only [Prod.mk.eta]; fun_prop
  have hContT : Continuous (uncurry φt) := by
    show Continuous fun p : ℝ × ℝ => Df (p.1, p.2) (1, 0)
    simp only [Prod.mk.eta]; fun_prop
  have hContXX : Continuous (uncurry φxx) := by
    show Continuous fun p : ℝ × ℝ => D2 (p.1, p.2) (0, 1) (0, 1)
    simp only [Prod.mk.eta]; fun_prop
  have hContXT : Continuous (uncurry φxt) := by
    show Continuous fun p : ℝ × ℝ => D2 (p.1, p.2) (1, 0) (0, 1)
    simp only [Prod.mk.eta]; fun_prop
  have hdt : ∀ t x, deriv (fun s => φ s x) t = φt t x := fun t x => (hDt t x).deriv
  have hPDE' : ∀ t x, φt t x = ε ^ 2 * φxx t x - (φ t x ^ 3 - φ t x) := fun t x => by
    have h := hPDE t x
    rwa [hdt, show deriv (φ t) = φx t from funext fun y => (hDx t y).deriv,
      (hDxx t x).deriv] at h
  simp only [hdt]
  exact hasDerivAt_allenCahnEnergy hPer hDx hDxx hDt hDxt hMixed hCont hContX hContXX hContT
    hContXT hPDE' t₀

/-- MK-13.7: a `C²`, `L`-periodic solution (`L ≥ 0`) of the Allen–Cahn equation has
non-increasing energy: `dE/dt = −∫₀^L (∂ₜφ)² ≤ 0`, so `E` is antitone in time. -/
theorem allenCahnEnergy_antitone_of_contDiff {ε L : ℝ} {φ : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (hC2 : ContDiff ℝ 2 (uncurry φ))
    (hPer : ∀ t x, φ t (x + L) = φ t x)
    (hPDE : ∀ t x, deriv (fun s => φ s x) t =
      ε ^ 2 * deriv (deriv (φ t)) x - (φ t x ^ 3 - φ t x)) :
    Antitone (allenCahnEnergy ε L φ) := by
  have hD := hasDerivAt_allenCahnEnergy_of_contDiff hC2 hPer hPDE
  refine antitone_of_deriv_nonpos (fun t => (hD t).differentiableAt) fun t => ?_
  rw [(hD t).deriv]
  exact neg_nonpos.2 (intervalIntegral.integral_nonneg hL fun x _ => sq_nonneg _)

end Coelestis.Microstructure
