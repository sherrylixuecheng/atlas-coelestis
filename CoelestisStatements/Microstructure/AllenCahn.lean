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
  sorry

/-- MK-13.2: the wave tends to the phase `φ = 1` as `x → +∞`. -/
theorem tendsto_allenCahnWave_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (allenCahnWave ε) atTop (𝓝 1) := by
  sorry

/-- MK-13.3: the wave tends to the phase `φ = −1` as `x → −∞`. -/
theorem tendsto_allenCahnWave_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (allenCahnWave ε) atBot (𝓝 (-1)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- MK-13.7: a `C²`, `L`-periodic solution (`L ≥ 0`) of the Allen–Cahn equation has
non-increasing energy: `dE/dt = −∫₀^L (∂ₜφ)² ≤ 0`, so `E` is antitone in time. -/
theorem allenCahnEnergy_antitone_of_contDiff {ε L : ℝ} {φ : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (hC2 : ContDiff ℝ 2 (uncurry φ))
    (hPer : ∀ t x, φ t (x + L) = φ t x)
    (hPDE : ∀ t x, deriv (fun s => φ s x) t =
      ε ^ 2 * deriv (deriv (φ t)) x - (φ t x ^ 3 - φ t x)) :
    Antitone (allenCahnEnergy ε L φ) := by
  sorry

end Coelestis.Microstructure
