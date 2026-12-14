import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# PT-12 · Cahn–Hilliard equation: mass conservation and free-energy decrease (statement)

**Theory.** (Cahn 1961; Cahn and Hilliard 1958.) A conserved composition field `c(t, x)` evolves by
the Cahn–Hilliard equation
`∂ₜc = M ∂ₓ²μ`, with chemical potential `μ = f′(c) − κ ∂ₓ²c`,
mobility `M`, bulk free-energy density `f` and gradient-energy coefficient `κ`. At the PDE level this
has the standard `H⁻¹` gradient-flow form for the free energy of one period
`F(t) = ∫₀^L (f(c) + κ (∂ₓc)²/2) dx`; this file formalizes two consequences for an `L`-periodic solution:

* **(i) Mass conservation.** `d/dt ∫₀^L c dx = 0` (PT-12.1, 12.2, 12.5, 12.6):
  `∫₀^L ∂ₜc = M ∫₀^L ∂ₓ²μ = M [∂ₓμ]₀^L = 0` because `∂ₓμ` is `L`-periodic.
* **(ii) Free-energy decrease.** `dF/dt = −M ∫₀^L (∂ₓμ)² dx ≤ 0` for `M ≥ 0` (PT-12.3, 12.4, 12.7,
  12.8). Checked by hand: differentiating under the integral,
  `dF/dt = ∫ (f′(c) ∂ₜc + κ ∂ₓc ∂ₓ∂ₜc)`; integrating the second term by parts over a period gives
  `−κ ∫ ∂ₓ²c ∂ₜc`, so `dF/dt = ∫ μ ∂ₜc = M ∫ μ ∂ₓ²μ = −M ∫ (∂ₓμ)²`, both boundary terms
  (`[∂ₓc ∂ₜc]₀^L` and `[μ ∂ₓμ]₀^L`) cancelling by periodicity. Both formulas of the task are correct
  as stated.

**Gradient-energy convention.** Here the gradient energy is `κ (∂ₓc)²/2`, so `μ = f′(c) − κ ∂ₓ²c`.
PT-13 (`SpinodalInstability`) writes it as `κ' |∇c|²`, so `μ = f′(c) − 2κ' ∂ₓ²c`: the two agree with
`κ = 2κ'`. Linearizing this file's equation about `c₀` gives `∂ₜu = M ∂ₓ²(f″(c₀) u − κ ∂ₓ²u)`,
which is PT-13's `IsLinearCahnHilliardSolution M f″ κ'` with `κ' = κ/2`; its growth rate
`−M k² (f″ + 2κ' k²)` reads `−M k² (f″ + κ k²)` in this file's `κ`.

**Setting.** One space dimension, real field `c : ℝ → ℝ → ℝ` written `c t x`, defined for all
`t, x ∈ ℝ`; `f : ℝ → ℝ`; `M, κ, L` real. Derivatives are Mathlib's (`deriv`, `HasDerivAt`);
`∫ x in (0)..L` is the interval integral. Periodicity is `c t (x + L) = c t x` for all `t, x`.
No sign of `κ` is needed for (i) or for the identity in (ii); `M ≥ 0` and `L ≥ 0` give the sign.
Two versions of each result:
* **Explicit hypotheses** (`hasDerivAt_cahnHilliardMass`, `cahnHilliardMass_const`,
  `hasDerivAt_cahnHilliardEnergy`, `cahnHilliardEnergy_antitone`): the partial derivatives are given
  as functions `ct = ∂ₜc`, `cx = ∂ₓc`, `cxx = ∂ₓ²c`, `cxt = ∂ₜ∂ₓc`, the chemical potential `μ` with
  `μx = ∂ₓμ`, `μxx = ∂ₓ²μ`, and `f′` as a function `df` with `f` having derivative `df`, through
  explicit `HasDerivAt` hypotheses; the equality of mixed partials `∂ₓ(∂ₜc) = ∂ₜ(∂ₓc)` (`hMixed`);
  joint continuity on `ℝ²` of `c, ct` (and of `cx, cxx, cxt` for (ii)), which justifies
  differentiating under the integral; continuity of `μx, μxx` on `ℝ²` and of `df`;
  `μ = df(c) − κ cxx` and the equation `ct = M μxx` pointwise.
* **Smooth version** (`…_of_contDiff`): the single regularity hypotheses that `(t, x) ↦ c t x` is
  `C⁴` on `ℝ²` (`ContDiff ℝ 4`) and `f` is `C³` (`ContDiff ℝ 3`), with `μ` given by
  `cahnHilliardPotential` (built from `deriv`) and the equation written with `deriv`. These are the
  orders the equation needs: `∂ₓ²μ` contains `∂ₓ⁴c` and `f‴(c) (∂ₓc)²`. Every hypothesis of the
  explicit version follows from them (mixed partials by Schwarz's theorem).
The free energy and the potential are defined with `deriv`, without reference to supplied partials.

**Not covered here.** Existence, uniqueness and regularity of solutions (they are assumed); the
`H⁻¹` gradient-flow structure as an identity of gradients (first variation `δF/δc` and the `H⁻¹`
inner product); fields smooth only for `t ≥ 0`; concentration-dependent mobility `M(c)`; higher
dimensions, Neumann or no-flux boundary conditions and the whole line; the linearization (PT-13, see
the convention above); coarsening rates (Kohn–Otto, MK-15).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/CahnHilliardEnergy.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Function

/-- Mass (amount of solute) in one period at time `t`: `∫₀^L c(t, x) dx`. -/
noncomputable def cahnHilliardMass (L : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, c t x

/-- Cahn–Hilliard free energy of one period at time `t`:
`F(t) = ∫₀^L (f(c) + κ (∂ₓc)²/2) dx`, with `∂ₓc` the Mathlib derivative `deriv (c t)`. -/
noncomputable def cahnHilliardEnergy (f : ℝ → ℝ) (κ L : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (f (c t x) + κ * deriv (c t) x ^ 2 / 2)

/-- Chemical potential `μ(t, x) = f′(c(t, x)) − κ ∂ₓ²c(t, x)`, with Mathlib derivatives. -/
noncomputable def cahnHilliardPotential (f : ℝ → ℝ) (κ : ℝ) (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv f (c t x) - κ * deriv (deriv (c t)) x

/-! ### Explicit-hypotheses version -/

/-- PT-12.1: mass conservation `d/dt ∫₀^L c dx = 0` for an `L`-periodic solution of
`∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with the needed smoothness as explicit hypotheses. -/
theorem hasDerivAt_cahnHilliardMass {M κ L : ℝ} {df : ℝ → ℝ}
    {c ct cx cxx μ μx μxx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hCont : Continuous (uncurry c)) (hContT : Continuous (uncurry ct))
    (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardMass L c) 0 t₀ := by
  sorry

/-- PT-12.2: under the hypotheses of PT-12.1 the mass in one period is the same at all times. -/
theorem cahnHilliardMass_const {M κ L : ℝ} {df : ℝ → ℝ}
    {c ct cx cxx μ μx μxx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hCont : Continuous (uncurry c)) (hContT : Continuous (uncurry ct))
    (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) (t s : ℝ) :
    cahnHilliardMass L c t = cahnHilliardMass L c s := by
  sorry

/-- PT-12.3: free-energy identity `dF/dt = −M ∫₀^L (∂ₓμ)² dx` for an `L`-periodic solution of
`∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with the needed smoothness as explicit hypotheses. -/
theorem hasDerivAt_cahnHilliardEnergy {M κ L : ℝ} {f df : ℝ → ℝ}
    {c ct cx cxx cxt μ μx μxx : ℝ → ℝ → ℝ}
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDxt : ∀ t x, HasDerivAt (fun s => cx s x) (cxt t x) t)
    (hMixed : ∀ t x, HasDerivAt (ct t) (cxt t x) x)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hDf : ∀ u, HasDerivAt f (df u) u) (hContDf : Continuous df)
    (hCont : Continuous (uncurry c)) (hContX : Continuous (uncurry cx))
    (hContXX : Continuous (uncurry cxx)) (hContT : Continuous (uncurry ct))
    (hContXT : Continuous (uncurry cxt))
    (hContμx : Continuous (uncurry μx)) (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardEnergy f κ L c) (-(M * ∫ x in (0 : ℝ)..L, μx t₀ x ^ 2)) t₀ := by
  sorry

/-- PT-12.4: under the hypotheses of PT-12.3 with `M ≥ 0` and `L ≥ 0`, the dissipation
`−M ∫₀^L (∂ₓμ)²` is `≤ 0` and the free energy is non-increasing in time. -/
theorem cahnHilliardEnergy_antitone {M κ L : ℝ} {f df : ℝ → ℝ}
    {c ct cx cxx cxt μ μx μxx : ℝ → ℝ → ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hDx : ∀ t x, HasDerivAt (c t) (cx t x) x)
    (hDxx : ∀ t x, HasDerivAt (cx t) (cxx t x) x)
    (hDt : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hDxt : ∀ t x, HasDerivAt (fun s => cx s x) (cxt t x) t)
    (hMixed : ∀ t x, HasDerivAt (ct t) (cxt t x) x)
    (hDμ : ∀ t x, HasDerivAt (μ t) (μx t x) x)
    (hDμx : ∀ t x, HasDerivAt (μx t) (μxx t x) x)
    (hDf : ∀ u, HasDerivAt f (df u) u) (hContDf : Continuous df)
    (hCont : Continuous (uncurry c)) (hContX : Continuous (uncurry cx))
    (hContXX : Continuous (uncurry cxx)) (hContT : Continuous (uncurry ct))
    (hContXT : Continuous (uncurry cxt))
    (hContμx : Continuous (uncurry μx)) (hContμxx : Continuous (uncurry μxx))
    (hμ : ∀ t x, μ t x = df (c t x) - κ * cxx t x)
    (hPDE : ∀ t x, ct t x = M * μxx t x) :
    (∀ t, -(M * ∫ x in (0 : ℝ)..L, μx t x ^ 2) ≤ 0) ∧ Antitone (cahnHilliardEnergy f κ L c) := by
  sorry

/-! ### Smooth version -/

/-- PT-12.5: mass conservation `d/dt ∫₀^L c dx = 0` for a `C⁴`, `L`-periodic solution of
`∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with `f` of class `C³`. -/
theorem hasDerivAt_cahnHilliardMass_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardMass L c) 0 t₀ := by
  sorry

/-- PT-12.6: a `C⁴`, `L`-periodic solution of the Cahn–Hilliard equation (`f` of class `C³`) has
the same mass in one period at all times. -/
theorem cahnHilliardMass_const_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) (t s : ℝ) :
    cahnHilliardMass L c t = cahnHilliardMass L c s := by
  sorry

/-- PT-12.7: free-energy identity `dF/dt = −M ∫₀^L (∂ₓμ)² dx` for a `C⁴`, `L`-periodic solution
of `∂ₜc = M ∂ₓ²μ`, `μ = f′(c) − κ ∂ₓ²c`, with `f` of class `C³`. -/
theorem hasDerivAt_cahnHilliardEnergy_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) (t₀ : ℝ) :
    HasDerivAt (cahnHilliardEnergy f κ L c)
      (-(M * ∫ x in (0 : ℝ)..L, deriv (cahnHilliardPotential f κ c t₀) x ^ 2)) t₀ := by
  sorry

/-- PT-12.8: a `C⁴`, `L`-periodic solution (`L ≥ 0`) of the Cahn–Hilliard equation with `M ≥ 0`
and `f` of class `C³` has non-increasing free energy. -/
theorem cahnHilliardEnergy_antitone_of_contDiff {M κ L : ℝ} {f : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hC4 : ContDiff ℝ 4 (uncurry c)) (hf3 : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + L) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      M * deriv (deriv (cahnHilliardPotential f κ c t)) x) :
    Antitone (cahnHilliardEnergy f κ L c) := by
  sorry

end Coelestis.PhaseTransformations
