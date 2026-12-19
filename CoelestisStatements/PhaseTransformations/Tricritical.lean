import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PT-16 · Tricritical point of the sixth-order Landau expansion (statement)

**Theory.** For a scalar order parameter with the symmetry `η ↦ −η`, keep the sixth-order term of
the Landau expansion, `F(η) = a + bη² + cη⁴ + eη⁶`, `e > 0`. The sign of `c` decides the order of
the transition; `c = 0` (with `b = 0`) is the tricritical point.

*Second-order branch, `c ≥ 0`.* The only global minimizer is `η = 0` for `b ≥ 0`; for `b < 0` the
global minimizers are `±η₀` with `η₀² = (−c + √(c² − 3be))/(3e)`. The selection `η₀(b)` (which is
`0` for `b ≥ 0`) is a global minimizer for every `b`, continuous in `b`, vanishes exactly for
`b ≥ 0` and tends to `0` as `b → 0⁻`. For `c > 0`, `η₀² / (−b/(2c)) → 1`: the quartic exponent
`β = 1/2` of PT-07 near the transition.

*First-order branch, `c < 0`.* With `F − a = η²(b + cη² + eη⁴)`, the quadratic factor has the double
root `η² = −c/(2e)` exactly when `b = c²/(4e)`. At that `b` the global minimizers are exactly `0`
and `±√(−c/(2e))`, with equal free energy (coexistence). For `b > c²/(4e)` (any sign of `c`) only
`0`; for `b < c²/(4e)` the global minimizers are `±η₀ ≠ 0` with `η₀² > −c/(2e)`. Hence no
selection of global minimizers is continuous at `b = c²/(4e)`: the order parameter jumps.
A global minimizer exists for every `b`, `c`.

*Tricritical point, `c = 0`.* For `b ≤ 0`, `η₀ = (−b/(3e))^{1/4}`; with `b = b₀(T − T_c)`, `b₀ > 0`,
`η₀ = (b₀/(3e))^{1/4} (T_c − T)^{1/4}` for `T ≤ T_c`: tricritical exponent `β = 1/4`.

**Setting.** Real numbers, one real scalar order parameter, coefficients independent of `η`; `b` is
the control parameter (linearly `b₀(T − T_c)` in the temperature form), `c` and `e` fixed. All sign
conditions (`e > 0`, `b₀ > 0`, the sign of `c`, the position of `b`) are hypotheses of the theorems.
Global minimizers are expressed with Mathlib's `IsMinOn f Set.univ η`; `x^{1/4}` is `Real.rpow`.

**Not covered here.** Multicomponent order parameters; fluctuations (the tricritical point's upper
critical dimension 3 and logarithmic corrections); the line of first-order transitions as a function
of a second field that moves `c` through zero (only fixed `c` is treated); latent heat, specific
heat and the tricritical exponents other than `β`; metastability and spinodals of the
first-order branch; gradient terms; the temperature dependence of `b` on the first-order branch
(stated in terms of `b`).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/Tricritical.lean` under the same names.
Catalogue id PT-16.
-/

namespace Coelestis.PhaseTransformations


open Real Set Filter Topology

/-- Sixth-order Landau free energy `a + bη² + cη⁴ + eη⁶` of a scalar order parameter with the
symmetry `η ↦ −η`. -/
noncomputable def sexticLandauFreeEnergy (a b c e η : ℝ) : ℝ :=
  a + b * η ^ 2 + c * η ^ 4 + e * η ^ 6

/-- Candidate squared order parameter `x₀ = (−c + √(c² − 3be))/(3e)`: the larger root of
`b + 2cx + 3ex² = 0`, i.e. the stationarity condition `dF/d(η²) = 0`. -/
noncomputable def sexticOrderParameterSq (b c e : ℝ) : ℝ :=
  (-c + √(c ^ 2 - 3 * b * e)) / (3 * e)

/-- Candidate order parameter `η₀ = √x₀`; it is `0` whenever `x₀ ≤ 0`. -/
noncomputable def sexticOrderParameter (b c e : ℝ) : ℝ :=
  √(sexticOrderParameterSq b c e)

/-- **Disordered phase, `c ≥ 0`.** For `e > 0`, `b ≥ 0`, `c ≥ 0`, the only global minimizer of
`a + bη² + cη⁴ + eη⁶` is `η = 0`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_nonneg {a b c e η : ℝ} (he : 0 < e) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔ η = 0 := by
  sorry

/-- **Disordered phase, any `c`.** For `e > 0` and `b > c²/(4e)`, the only global minimizer is
`η = 0`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_gt {a b c e η : ℝ} (he : 0 < e)
    (hb : c ^ 2 / (4 * e) < b) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔ η = 0 := by
  sorry

/-- **Ordered phase.** For `e > 0`, and either `b < 0` or (`c < 0` and `b < c²/(4e)`), the global
minimizers of `a + bη² + cη⁴ + eη⁶` are exactly `η = ±η₀` with
`η₀² = x₀ = (−c + √(c² − 3be))/(3e) > 0`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_ordered {a b c e η : ℝ} (he : 0 < e)
    (hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e))) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ η ↔
      η = sexticOrderParameter b c e ∨ η = -sexticOrderParameter b c e := by
  sorry

/-- **Ordered phase, nonzero order parameter.** In the ordered region, `η₀ > 0` and
`η₀² = (−c + √(c² − 3be))/(3e)`. -/
theorem sexticOrderParameter_pos {b c e : ℝ} (he : 0 < e)
    (hord : b < 0 ∨ (c < 0 ∧ b < c ^ 2 / (4 * e))) :
    0 < sexticOrderParameter b c e ∧
      sexticOrderParameter b c e ^ 2 = (-c + √(c ^ 2 - 3 * b * e)) / (3 * e) := by
  sorry

/-! ### Second-order branch `c ≥ 0` -/

/-- **Equilibrium for `c ≥ 0`.** For `e > 0`, `c ≥ 0` and every `b`, `η₀(b)` is a global minimizer
(it is `0` for `b ≥ 0`). -/
theorem sexticOrderParameter_isMinOn {a c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) (b : ℝ) :
    IsMinOn (sexticLandauFreeEnergy a b c e) univ (sexticOrderParameter b c e) := by
  sorry

/-- **Order parameter vanishes exactly for `b ≥ 0` when `c ≥ 0`.** -/
theorem sexticOrderParameter_eq_zero_iff {b c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) :
    sexticOrderParameter b c e = 0 ↔ 0 ≤ b := by
  sorry

/-- `η₀(b)` is continuous in `b`. -/
theorem continuous_sexticOrderParameter (c e : ℝ) :
    Continuous fun b => sexticOrderParameter b c e := by
  sorry

/-- **Continuous transition for `c ≥ 0`.** `η₀(b) → 0` as `b → 0⁻`. -/
theorem tendsto_sexticOrderParameter_left {c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) :
    Tendsto (fun b => sexticOrderParameter b c e) (𝓝[<] 0) (𝓝 0) := by
  sorry

/-- **Mean-field exponent `β = 1/2` for `c > 0`.** `η₀(b)² / (−b/(2c)) → 1` as `b → 0⁻`: near the
transition the sixth-order term is negligible and the quartic result `η₀² ≈ −b/(2c)` of PT-07
holds asymptotically. -/
theorem tendsto_sexticOrderParameter_sq_div {c e : ℝ} (he : 0 < e) (hc : 0 < c) :
    Tendsto (fun b => sexticOrderParameter b c e ^ 2 / (-b / (2 * c))) (𝓝[<] 0) (𝓝 1) := by
  sorry

/-! ### First-order branch `c < 0` -/

/-- **Coexistence at `b = c²/(4e)`.** For `e > 0` and `c < 0`, the global minimizers are exactly
`η = 0` and `η = ±√(−c/(2e))`. -/
theorem sexticLandauFreeEnergy_isMinOn_iff_of_eq {a c e η : ℝ} (he : 0 < e) (hc : c < 0) :
    IsMinOn (sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e) univ η ↔
      η = 0 ∨ η = √(-c / (2 * e)) ∨ η = -√(-c / (2 * e)) := by
  sorry

/-- **Jump of the order parameter at coexistence.** For `e > 0`, `c < 0`, `b = c²/(4e)`: the
ordered state `η = √(−c/(2e))` is nonzero and has the same free energy as `η = 0`. -/
theorem sexticLandauFreeEnergy_coexistence {a c e : ℝ} (he : 0 < e) (hc : c < 0) :
    0 < √(-c / (2 * e)) ∧
      sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e (√(-c / (2 * e))) =
        sexticLandauFreeEnergy a (c ^ 2 / (4 * e)) c e 0 := by
  sorry

/-- **Ordered side of the first-order transition.** For `e > 0`, `c < 0` and `b < c²/(4e)`, every
global minimizer satisfies `η² > −c/(2e)`: the order parameter stays above a fixed positive bound
right up to the transition. -/
theorem sexticLandauFreeEnergy_isMinOn_sq_gt {a b c e η : ℝ} (he : 0 < e) (hc : c < 0)
    (hb : b < c ^ 2 / (4 * e)) (hmin : IsMinOn (sexticLandauFreeEnergy a b c e) univ η) :
    -c / (2 * e) < η ^ 2 := by
  sorry

/-- **First-order transition.** For `e > 0` and `c < 0`, no choice `η*(b)` of global minimizers
(one for each `b`) is continuous at `b = c²/(4e)`. -/
theorem not_continuousAt_sextic_minimizer {a c e : ℝ} (he : 0 < e) (hc : c < 0)
    (ηstar : ℝ → ℝ) (hmin : ∀ b, IsMinOn (sexticLandauFreeEnergy a b c e) univ (ηstar b)) :
    ¬ ContinuousAt ηstar (c ^ 2 / (4 * e)) := by
  sorry

/-- **Existence of equilibria.** For `e > 0` and any `b`, `c`, a global minimizer exists. -/
theorem exists_isMinOn_sexticLandauFreeEnergy (a b c : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ η, IsMinOn (sexticLandauFreeEnergy a b c e) univ η := by
  sorry

/-! ### Tricritical point `c = 0` -/

/-- **Tricritical order parameter.** For `e > 0`, `c = 0` and `b ≤ 0`,
`η₀ = (−b/(3e))^{1/4}`. -/
theorem sexticOrderParameter_tricritical {b e : ℝ} (he : 0 < e) (hb : b ≤ 0) :
    sexticOrderParameter b 0 e = (-b / (3 * e)) ^ (1 / 4 : ℝ) := by
  sorry

/-- **Tricritical exponent `β = 1/4`.** With `b = b₀(T − T_c)`, `b₀ > 0`, `c = 0`, `e > 0`, for
`T ≤ T_c` the equilibrium order parameter is `η₀ = (b₀/(3e))^{1/4} (T_c − T)^{1/4}`. -/
theorem sexticOrderParameter_tricritical_temp {b₀ Tc e T : ℝ} (he : 0 < e) (hb₀ : 0 < b₀)
    (hT : T ≤ Tc) :
    sexticOrderParameter (b₀ * (T - Tc)) 0 e =
      (b₀ / (3 * e)) ^ (1 / 4 : ℝ) * (Tc - T) ^ (1 / 4 : ℝ) := by
  sorry

end Coelestis.PhaseTransformations
