import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# OR-08 · Winstein–Holness kinetics (proof)

Proofs of the statements in `CoelestisStatements/Organic/WinsteinHolness.lean`, under the same
names. Catalogue id OR-08; the setting and hypothesis names follow OR-04
(`Coelestis/Organic/CurtinHammett.lean`).

**Proof sketch.** The weighted mean is field arithmetic with `1 + K ≠ 0`. Fractions: with
`B = K A`, `A + B = (1 + K) A`, so `A/(A + B) = 1/(1 + K)` (and `A ≠ 0`). Rate law: rewrite
`k_A A + k_B B` with `B = K A` as `k_obs (1 + K) A = k_obs (A + B)`. Integrated form:
`(A + B) e^{k_obs s}` has derivative `0` by the rate law, so it is constant. Initial rate: the
same rewriting at `t = 0` only.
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
  unfold conformerFractionA conformerFractionB winsteinHolnessRate
  have h1K : (1 + K) ≠ 0 := by positivity
  field_simp

/-- Under pre-equilibrium `B = K A`, the conformer mole fractions at any time where substrate is
present are the equilibrium fractions `x_A`, `x_B`. -/
theorem winsteinHolness_fractions {A B : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t) {t : ℝ} (hS : A t + B t ≠ 0) :
    A t / (A t + B t) = conformerFractionA K ∧ B t / (A t + B t) = conformerFractionB K := by
  have h1K : (1 + K) ≠ 0 := by positivity
  have hsum : A t + B t = (1 + K) * A t := by rw [hPre t]; ring
  have hA : A t ≠ 0 := by
    intro h0; apply hS; rw [hsum, h0, mul_zero]
  unfold conformerFractionA conformerFractionB
  rw [hsum, hPre t]
  constructor <;> field_simp

/-- **Winstein–Holness rate law.** Under fast pre-equilibrium and depletion by first-order
reaction of each conformer, the total substrate `[A] + [B]` obeys a first-order rate law with
rate constant `k_obs = (k_A + K k_B)/(1 + K)`. -/
theorem winsteinHolness_rateLaw {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t) (t : ℝ) :
    HasDerivAt (fun s => A s + B s) (-(winsteinHolnessRate K kA kB * (A t + B t))) t := by
  have h1K : (1 + K) ≠ 0 := by positivity
  convert hMass t using 1
  unfold winsteinHolnessRate
  rw [hPre t]
  field_simp

/-- **Winstein–Holness kinetics, integrated form.** Under the same hypotheses the total substrate
decays exponentially with the observed rate constant:
`[A](t) + [B](t) = ([A](0) + [B](0)) exp(−k_obs t)`. -/
theorem winsteinHolness_decay {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hPre : ∀ t, B t = K * A t)
    (hMass : ∀ t, HasDerivAt (fun s => A s + B s) (-(kA * A t + kB * B t)) t) (t : ℝ) :
    A t + B t = (A 0 + B 0) * Real.exp (-(winsteinHolnessRate K kA kB * t)) := by
  set c := winsteinHolnessRate K kA kB
  have hD : ∀ x, HasDerivAt (fun s => (A s + B s) * Real.exp (c * s)) 0 x := by
    intro x
    have he : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * x) * c) x := by
      simpa using ((hasDerivAt_id x).const_mul c).exp
    convert (winsteinHolness_rateLaw hK hPre hMass x).mul he using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).deriv) t 0
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add]
  simp

/-- **Initial-rate form.** Without fast equilibrium, if the conformers are at equilibrium only at
`t = 0` (`B 0 = K A 0`), the initial rate of substrate loss is `k_obs ([A](0) + [B](0))`. -/
theorem winsteinHolness_initialRate {A B : ℝ → ℝ} {K kA kB : ℝ} (hK : 0 < K)
    (hEq0 : B 0 = K * A 0)
    (hMass0 : HasDerivAt (fun s => A s + B s) (-(kA * A 0 + kB * B 0)) 0) :
    HasDerivAt (fun s => A s + B s) (-(winsteinHolnessRate K kA kB * (A 0 + B 0))) 0 := by
  have h1K : (1 + K) ≠ 0 := by positivity
  convert hMass0 using 1
  unfold winsteinHolnessRate
  rw [hEq0]
  field_simp

end Coelestis.Organic
