import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Theta

/-!
# CP-09 · Rushbrooke inequality `α + 2β + γ ≥ 2` (statement)

**Theory.** Near the critical temperature `T_c` of a magnet (or of a fluid, with `M` the density
difference and `H` the chemical-potential difference), the zero-field specific heat, the
spontaneous magnetization and the isothermal susceptibility follow power laws in the reduced
temperature `t = (T_c − T)/T_c → 0⁺` (approach from below):
`C_H ~ t^{−α}`, `M ~ t^β`, `χ_T ~ t^{−γ}`.
Thermodynamic stability (the Gibbs free energy `G(T, H)` is concave, so its Hessian is negative
semidefinite) together with the Maxwell relation `(∂S/∂H)_T = (∂M/∂T)_H` gives
`C_H ≥ T (∂M/∂T)_H² / χ_T` (equivalently `C_H − C_M = T (∂M/∂T)_H²/χ_T` with `C_M ≥ 0`).
Rushbrooke (1963) inserted the power laws, with `(∂M/∂T)_H ~ t^{β−1}`, and compared exponents as
`t → 0⁺`: `t^{−α} ≳ t^{2β−2+γ}` forces `α + 2β + γ ≥ 2`.

**Statements.**
* `stability_specificHeat_ge` (CP-09.1): at one state point, write the second derivatives of the
  Gibbs free energy per unit volume as `g_TT`, `g_TH`, `g_HH`, so that `C_H = −T g_TT`,
  `(∂M/∂T)_H = −g_TH` (by the Maxwell relation, `M = −∂G/∂H`) and `χ_T = −g_HH`. If the Hessian
  quadratic form is `≤ 0` (local thermodynamic stability), `T > 0` and `χ_T > 0`, then
  `C_H ≥ T (∂M/∂T)_H² / χ_T`.
* `rushbrooke_of_bound` (CP-09.2): functions `C`, `dMdT`, `χ` of the reduced temperature `t`
  (`T = T_c (1 − t)`), with `χ > 0` and `C ≥ T dMdT²/χ` for all small `t > 0`, and the power laws
  `C =Θ t^{−α}`, `dMdT =Θ t^{β−1}`, `χ =Θ t^{−γ}` as `t → 0⁺`. Then `α + 2β + γ ≥ 2`.
* `rushbrooke_inequality` (CP-09.3): the same conclusion with the bound replaced by the local
  stability hypothesis of CP-09.1 at every small `t > 0`, i.e. the full Rushbrooke chain.

**Setting and assumptions.** All quantities are real functions of `t` near `0⁺`, the filter being
`𝓝[>] 0`. A power law `f ~ t^a` is read as Mathlib's `f =Θ[𝓝[>] 0] (fun t ↦ t ^ a)` (real power):
`c₁ t^a ≤ |f t| ≤ c₂ t^a` for small `t > 0` with `0 < c₁ ≤ c₂`; logarithmic factors are not allowed.
As in Rushbrooke's paper and textbook derivations, the power law of the temperature derivative
`(∂M/∂T)_H ~ t^{β−1}` is an explicit hypothesis: it does not follow from `M ~ t^β` alone, so `M`
itself does not appear. `dMdT` may be the derivative with respect to `T` or to `t` (they differ by
the constant factor `−1/T_c`, which does not change the exponent). The Hessian coefficients
`g_TT`, `g_TH`, `g_HH` are given as numbers (or functions of `t`); that they are the second
partial derivatives of a concave `G`, and the Maxwell relation itself, are not formalized here
(see TH-02 and TH-06 for those thermodynamic facts).

**Not covered here.** The derivation of the Hessian condition from global concavity of `G`; the
approach from above `T_c` (where `M = 0`); the primed exponents `α'`, `γ'` versus `α`, `γ`
distinction beyond the fact that all exponents here describe `t → 0⁺` below `T_c`; logarithmic
singularities (e.g. the 2D Ising `α = 0` with `C ~ ln t`); the Griffiths and other exponent
inequalities; the scaling equality `α + 2β + γ = 2` (CP-10 derives it under Widom's hypothesis).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/CriticalPhenomena/RushbrookeInequality.lean` under the same names.
Catalogue id CP-09 (propositions CP-09.1 to CP-09.3).
-/

namespace Coelestis.CriticalPhenomena

open Filter Asymptotics Topology

/-- **Specific-heat bound from thermodynamic stability.** At a state point with temperature
`T > 0`, let `g_TT`, `g_TH`, `g_HH` be the second derivatives of the Gibbs free energy `G(T, H)`.
If the Hessian quadratic form is negative semidefinite (local stability), and the susceptibility
`χ_T = −g_HH` is positive, then the specific heat `C_H = −T g_TT` satisfies
`C_H ≥ T (∂M/∂T)_H² / χ_T`, where `(∂M/∂T)_H = −g_TH`. -/
theorem stability_specificHeat_ge {T gTT gTH gHH : ℝ} (hT : 0 < T)
    (hStab : ∀ u v : ℝ, gTT * u ^ 2 + 2 * gTH * u * v + gHH * v ^ 2 ≤ 0)
    (hChi : 0 < -gHH) :
    T * (-gTH) ^ 2 / (-gHH) ≤ -T * gTT := by
  sorry

/-- **Rushbrooke inequality from the specific-heat bound.** Let `t = (T_c − T)/T_c` with
`T_c > 0`. Suppose that for all small `t > 0` the susceptibility `χ(t)` is positive and the
specific heat obeys `C(t) ≥ T_c (1 − t) dMdT(t)² / χ(t)`, and that, as `t → 0⁺`,
`C ~ t^{−α}`, `dMdT ~ t^{β−1}` and `χ ~ t^{−γ}` (each as `=Θ`). Then `α + 2β + γ ≥ 2`. -/
theorem rushbrooke_of_bound {Tc α β γ : ℝ} {C dMdT χ : ℝ → ℝ} (hTc : 0 < Tc)
    (hChiPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < χ t)
    (hBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), Tc * (1 - t) * dMdT t ^ 2 / χ t ≤ C t)
    (hC : C =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-α))
    (hM : dMdT =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (β - 1))
    (hχ : χ =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-γ)) :
    2 ≤ α + 2 * β + γ := by
  sorry

/-- **Rushbrooke inequality (1963).** Let `t = (T_c − T)/T_c` with `T_c > 0`, and let
`g_TT(t)`, `g_TH(t)`, `g_HH(t)` be the second derivatives of the Gibbs free energy at temperature
`T = T_c (1 − t)` and zero field. Suppose that for all small `t > 0` the Hessian quadratic form is
negative semidefinite (thermodynamic stability) and `χ_T = −g_HH > 0`, and that, as `t → 0⁺`, the
specific heat `C_H = −T g_TT ~ t^{−α}`, `(∂M/∂T)_H = −g_TH ~ t^{β−1}` and `χ_T ~ t^{−γ}`.
Then `α + 2β + γ ≥ 2`. -/
theorem rushbrooke_inequality {Tc α β γ : ℝ} {gTT gTH gHH : ℝ → ℝ} (hTc : 0 < Tc)
    (hStab : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u v : ℝ,
      gTT t * u ^ 2 + 2 * gTH t * u * v + gHH t * v ^ 2 ≤ 0)
    (hChiPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < -gHH t)
    (hC : (fun t => -(Tc * (1 - t)) * gTT t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-α))
    (hM : (fun t => -gTH t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (β - 1))
    (hχ : (fun t => -gHH t) =Θ[𝓝[>] (0 : ℝ)] fun t => t ^ (-γ)) :
    2 ≤ α + 2 * β + γ := by
  sorry

/-- A `2 × 2` quadratic form with `a > 0` and `b² ≤ a c` is nonnegative, so its negative is a
stable (negative semidefinite) Gibbs Hessian. -/
lemma stable_of_det {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 ≤ a * c) (u v : ℝ) :
    (-a) * u ^ 2 + 2 * (-b) * u * v + (-c) * v ^ 2 ≤ 0 := by
  sorry

end Coelestis.CriticalPhenomena
