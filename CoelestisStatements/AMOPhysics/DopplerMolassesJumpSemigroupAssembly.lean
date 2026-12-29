import CoelestisStatements.AMOPhysics.DopplerMolassesWeakEquilibriumAssembly
import CRNT.Stochastic.MinimalSemigroupChapmanKolmogorov
import Mathlib.Tactic

/-!
# AM-14 · Mass-one transition function for the exact axial recoil jumps

Keep the positive Doppler-shifted weak-saturation rates of the six
independent beams. For a finite normalized nonnegative emission law,
each absorption/emission channel has an actual momentum increment
and its physical rate multiplied by the emission weight. Recoil
scale ε is accompanied by the same time acceleration ε⁻² as in the
generator limit.

The scattering formula gives the state-uniform escape bound
`3 Γ s / ε²`. The minimal jump transition function therefore has
mass-one rows and satisfies Chapman–Kolmogorov. Its backward equation
uses the actual scaled molasses generator. An active channel gives
positive transition probability to its target at every positive
time by its one-jump contribution. No trajectory law on path space,
stationary-law convergence, or stochastic diffusion limit is asserted.
Catalogue id: AM-14.
-/

set_option autoImplicit false

open Filter MeasureTheory

namespace Coelestis.AMOPhysics

/-- The new momentum from one actual absorption and emission event. -/
noncomputable def molassesScaledRecoilTarget (ℏ k ε p u : ℝ) (b : Fin 6) : ℝ :=
  p + ((ε * ℏ) * k * molassesBeamAxial b + (ε * ℏ) * k * u)

/-- The total rate of actual recoil events after time acceleration,
for normalized emission weights. -/
noncomputable def molassesScaledEscapeRate (Γ k s δ M ε p : ℝ) : ℝ :=
  ∑ b : Fin 6, molassesExactBeamRate Γ k s δ M ε p b / ε ^ 2

/-- The six exact beam rates have a state-uniform bound that remains
finite at each fixed positive recoil scale. -/
theorem molasses_scaled_escape_rate_bound (Γ k s δ M ε p : ℝ)
    (hLinewidth : 0 < Γ) (hIntensity : 0 < s) (hScale : 0 < ε) :
    0 ≤ molassesScaledEscapeRate Γ k s δ M ε p ∧
      molassesScaledEscapeRate Γ k s δ M ε p ≤ 3 * Γ * s / ε ^ 2 := by
  sorry

/-- The actual six-beam recoil model has a nonexplosive transition
function with the calculated backward generator. Each channel with
positive emission weight reaches its target with positive probability
at every positive time. -/
theorem molasses_exact_jump_semigroup {ι : Type} [Fintype ι]
    (ℏ Γ k s δ M ε : ℝ) (w u : ι → ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hMass : 0 < M) (hScale : 0 < ε) (hWeight : ∀ j, 0 ≤ w j) (hSum : ∑ j, w j = 1) :
    ∃ P : ℝ → ℝ → ℝ → ℝ,
      (∀ p q : ℝ, P 0 p q = if p = q then 1 else 0) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ p q : ℝ, 0 ≤ P t p q) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ p : ℝ, HasSum (P t p) 1) ∧
      (∀ t v : ℝ, 0 ≤ t → 0 ≤ v → ∀ p q : ℝ,
        HasSum (fun r => P t p r * P v r q) (P (t + v) p q)) ∧
      (∀ t : ℝ, 0 < t → ∀ p q : ℝ,
        HasDerivAt (fun v => P v p q)
          (molassesScaledGenerator ℏ Γ k s δ M w u (fun r => P t r q) ε p) t) ∧
      (∀ t : ℝ, 0 < t → ∀ (p : ℝ) (b : Fin 6) (j : ι), 0 < w j →
        0 < P t p (molassesScaledRecoilTarget ℏ k ε p (u j) b)) := by
  sorry

end Coelestis.AMOPhysics
