import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OR-08 · Winstein–Holness kinetics (statement)

**Theory.** Two conformers `A ⇌ B` of one substrate interconvert, with conformational
equilibrium constant `K = [B]/[A]`. Each conformer reacts by first-order kinetics, `A → P_A`
with rate constant `k_A` and `B → P_B` with rate constant `k_B`. When interconversion is much
faster than reaction, the conformers stay at equilibrium, with mole fractions
`x_A = 1/(1 + K)` and `x_B = K/(1 + K)`, and the total substrate `[A] + [B]` disappears by a
single first-order law whose observed rate constant is the population-weighted mean
`k_obs = x_A k_A + x_B k_B = (k_A + K k_B)/(1 + K)` (Winstein and Holness, 1955).

**Setting.** As in OR-04 (`CoelestisStatements/Organic/CurtinHammett.lean`), concentrations
are real functions of time `A B : ℝ → ℝ`, defined on all of `ℝ` for convenience (only `t ≥ 0`
is meaningful), and `K > 0`. The rate constants `k_A`, `k_B` carry no sign hypothesis; nothing
below needs one. The dynamical assumptions are explicit hypotheses, with the same names and
forms as in OR-04:
* `hPre` (fast pre-equilibrium): `B t = K · A t` for all `t`;
* `hMass` (substrate depletion): interconversion conserves `[A] + [B]`, so the total changes
  only by reaction, `d([A] + [B])/dt = −(k_A [A] + k_B [B])`. This holds for the full system
  `A' = −k_A A − k_f A + k_b B`, `B' = −k_B B + k_f A − k_b B` whatever `k_f`, `k_b` are.

Results:
* `winsteinHolness_kobs`: `x_A k_A + x_B k_B = (k_A + K k_B)/(1 + K)`;
* `winsteinHolness_fractions`: under pre-equilibrium the mole fractions are `x_A`, `x_B` at
  every time where substrate is present;
* `winsteinHolness_rateLaw`: under pre-equilibrium the total substrate obeys the first-order law
  `d([A] + [B])/dt = −k_obs ([A] + [B])`;
* `winsteinHolness_decay`: hence `[A](t) + [B](t) = ([A](0) + [B](0)) e^{−k_obs t}`;
* `winsteinHolness_initialRate`: without the fast-equilibrium hypothesis, if the conformers are
  merely at equilibrium at `t = 0`, the initial rate of substrate loss is `k_obs ([A] + [B])` at
  `t = 0`.

**Not covered here.** The derivation of pre-equilibrium from finite `k_f`, `k_b` and the
fast-exchange limit; the general coupled kinetics, where the decay is biexponential and the
Winstein–Holness relation holds only initially; more than two conformers; product ratios
(that is the Curtin–Hammett principle, OR-04); Eyring forms of `k_A`, `k_B`, `K`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Organic/WinsteinHolness.lean` under the same names.
-/

namespace Coelestis.Organic

/-- Equilibrium mole fraction `x_A = 1/(1 + K)` of conformer `A`, with `K = [B]/[A]`. -/
noncomputable def conformerFractionA (K : ℝ) : ℝ := 1 / (1 + K)

/-- Equilibrium mole fraction `x_B = K/(1 + K)` of conformer `B`, with `K = [B]/[A]`. -/
noncomputable def conformerFractionB (K : ℝ) : ℝ := K / (1 + K)

/-- Winstein–Holness observed rate constant `k_obs = (k_A + K k_B)/(1 + K)`. -/
noncomputable def winsteinHolnessRate (K kA kB : ℝ) : ℝ := (kA + K * kB) / (1 + K)

/-- **Winstein–Holness equation.** The observed rate constant is the mole-fraction-weighted mean
of the conformer rate constants: `x_A k_A + x_B k_B = (k_A + K k_B)/(1 + K)`. -/
theorem winsteinHolness_kobs {K : ℝ} (hK : 0 < K) (kA kB : ℝ) :
    conformerFractionA K * kA + conformerFractionB K * kB = winsteinHolnessRate K kA kB := by
  sorry

/-- Under pre-equilibrium `B = K A`, the conformer mole fractions at any time where substrate is
present are the equilibrium fractions `x_A`, `x_B`. -/
theorem winsteinHolness_fractions {A B : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t) {t : ℝ} (hS : A t + B t ≠ 0) :
    A t / (A t + B t) = conformerFractionA K ∧ B t / (A t + B t) = conformerFractionB K := by
  sorry

/-- **Winstein–Holness rate law.** Under fast pre-equilibrium and depletion by first-order
reaction of each conformer, the total substrate `[A] + [B]` obeys a first-order rate law with
rate constant `k_obs = (k_A + K k_B)/(1 + K)`. -/
theorem winsteinHolness_rateLaw {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t) (t : ℝ) :
    HasDerivAt (fun s => A s + B s) (-(winsteinHolnessRate K kA kB * (A t + B t))) t := by
  sorry

/-- **Winstein–Holness kinetics, integrated form.** Under the same hypotheses the total substrate
decays exponentially with the observed rate constant:
`[A](t) + [B](t) = ([A](0) + [B](0)) exp(−k_obs t)`. -/
theorem winsteinHolness_decay {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t) (t : ℝ) :
    A t + B t = (A 0 + B 0) * Real.exp (-(winsteinHolnessRate K kA kB * t)) := by
  sorry

/-- **Initial-rate form.** Without fast equilibrium, if the conformers are at equilibrium only at
`t = 0` (`B 0 = K A 0`), the initial rate of substrate loss is `k_obs ([A](0) + [B](0))`. -/
theorem winsteinHolness_initialRate {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hEq0 : B 0 = K * A 0)
    (hMass0 : HasDerivAt (fun s => A s + B s) (-(kA * A 0 + kB * B 0)) 0) :
    HasDerivAt (fun s => A s + B s) (-(winsteinHolnessRate K kA kB * (A 0 + B 0))) 0 := by
  sorry

end Coelestis.Organic
