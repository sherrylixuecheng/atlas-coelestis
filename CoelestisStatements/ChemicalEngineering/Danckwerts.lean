import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# CE-07 · Axial dispersion with Danckwerts boundary conditions (statement)

**Theory.** A tubular reactor of length `L` with mean velocity `u`, axial dispersion coefficient `D`
and an irreversible first-order reaction of rate constant `k` has, in steady state, the
dispersion-model balance `D c″ − u c′ − k c = 0` on `0 ≤ x ≤ L`, with Danckwerts' boundary
conditions `u c_in = u c(0) − D c′(0)` (flux continuity at the inlet) and `c′(L) = 0` (no gradient at
the outlet). With `Pe = uL/D`, `Da = kL/u`, `q = √(1 + 4 Da/Pe)` and the characteristic roots
`λ± = u(1 ± q)/(2D)` of `Dλ² − uλ − k = 0`, the solution is
`c(x) = 2 c_in [(1 + q) e^{λ₊L + λ₋x} − (1 − q) e^{λ₋L + λ₊x}] / [(1 + q)² e^{λ₊L} − (1 − q)² e^{λ₋L}]`
and the outlet ratio is `c(L)/c_in = 4q e^{Pe/2} / ((1 + q)² e^{qPe/2} − (1 − q)² e^{−qPe/2})`
(Danckwerts 1953; Wehner and Wilhelm 1956). As `Pe → ∞` the ratio tends to `e^{−Da}`, the plug-flow
value. The closed form was derived here from the equation and boundary conditions; it agrees with
the catalogue/queue formula.

**Setting.** One space dimension, steady state, constant `D > 0`, `u > 0`, `L > 0`, first-order
kinetics with `k ≥ 0`, any real feed concentration `c_in`. Derivatives are Mathlib `deriv` of a
function `ℝ → ℝ`. CE-07.1 also states that the profile is differentiable with a differentiable
derivative, so the `deriv`s are genuine derivatives. Uniqueness (CE-07.7) is stated for functions
on `ℝ` that are differentiable with a differentiable derivative and satisfy the equation on
`[0, L]`; the conclusion is on `[0, L]` only. The plug-flow limit is stated both in `Pe` at fixed
`Da` (any real `Da`) and as `D → 0⁺` with `u, L, k` fixed.

**Not covered.** Transient (time-dependent) dispersion, residence-time distributions, non-linear
kinetics, radial dispersion, the closed–open or open–open boundary variants, the derivation of
the Danckwerts conditions themselves from a flux balance, and small-dispersion expansions of the
outlet ratio.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ChemicalEngineering/Danckwerts.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id CE-07
(propositions CE-07.1–CE-07.7).
-/

namespace Coelestis.ChemicalEngineering

set_option autoImplicit false

open Real Set Filter Topology

/-- Péclet number `Pe = uL/D` (velocity `u`, reactor length `L`, axial dispersion coefficient `D`). -/
noncomputable def peclet (u L D : ℝ) : ℝ := u * L / D

/-- Damköhler number `Da = kL/u` for a first-order rate constant `k`. -/
noncomputable def damkohler (k L u : ℝ) : ℝ := k * L / u

/-- `q = √(1 + 4 Da/Pe)`. -/
noncomputable def dispersionQ (Pe Da : ℝ) : ℝ := Real.sqrt (1 + 4 * Da / Pe)

/-- Danckwerts outlet ratio
`4q e^{Pe/2} / ((1 + q)² e^{qPe/2} − (1 − q)² e^{−qPe/2})`, `q = √(1 + 4 Da/Pe)`. -/
noncomputable def danckwertsRatio (Pe Da : ℝ) : ℝ :=
  4 * dispersionQ Pe Da * Real.exp (Pe / 2) /
    ((1 + dispersionQ Pe Da) ^ 2 * Real.exp (dispersionQ Pe Da * Pe / 2)
      - (1 - dispersionQ Pe Da) ^ 2 * Real.exp (-(dispersionQ Pe Da * Pe / 2)))

/-- `q` for the dimensional parameters: `q = √(1 + 4 Da/Pe)` with `Pe = uL/D`, `Da = kL/u`. -/
noncomputable def danckwertsQ (D u k L : ℝ) : ℝ := dispersionQ (peclet u L D) (damkohler k L u)

/-- Larger characteristic root `λ₊ = u(1 + q)/(2D)` of `Dλ² − uλ − k = 0`. -/
noncomputable def rootPlus (D u k L : ℝ) : ℝ := u * (1 + danckwertsQ D u k L) / (2 * D)

/-- Smaller characteristic root `λ₋ = u(1 − q)/(2D)` of `Dλ² − uλ − k = 0`. -/
noncomputable def rootMinus (D u k L : ℝ) : ℝ := u * (1 - danckwertsQ D u k L) / (2 * D)

/-- The two-exponential steady profile
`c(x) = 2 c_in [(1 + q) e^{λ₊L + λ₋x} − (1 − q) e^{λ₋L + λ₊x}] / [(1 + q)² e^{λ₊L} − (1 − q)² e^{λ₋L}]`. -/
noncomputable def danckwertsProfile (D u k L cin : ℝ) (x : ℝ) : ℝ :=
  2 * cin * ((1 + danckwertsQ D u k L) * Real.exp (rootPlus D u k L * L + rootMinus D u k L * x)
      - (1 - danckwertsQ D u k L) * Real.exp (rootMinus D u k L * L + rootPlus D u k L * x)) /
    ((1 + danckwertsQ D u k L) ^ 2 * Real.exp (rootPlus D u k L * L)
      - (1 - danckwertsQ D u k L) ^ 2 * Real.exp (rootMinus D u k L * L))

/-! ### Statements -/

/-- CE-07.1 (the profile solves the reactor equation). For `D, u, L > 0` and `k ≥ 0`, the
two-exponential profile is twice differentiable and satisfies `D c″ − u c′ − k c = 0` at every `x`
(in particular on `[0, L]`). -/
theorem danckwertsProfile_ode {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) :
    Differentiable ℝ (danckwertsProfile D u k L cin) ∧
      Differentiable ℝ (deriv (danckwertsProfile D u k L cin)) ∧
      ∀ x, D * deriv (deriv (danckwertsProfile D u k L cin)) x
        - u * deriv (danckwertsProfile D u k L cin) x - k * danckwertsProfile D u k L cin x = 0 := by
  sorry

/-- CE-07.2 (Danckwerts inlet condition). The profile satisfies
`u c_in = u c(0) − D c′(0)`: the convective feed equals the convective plus dispersive flux just
inside the inlet. -/
theorem danckwertsProfile_inlet {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) :
    u * cin = u * danckwertsProfile D u k L cin 0 - D * deriv (danckwertsProfile D u k L cin) 0 := by
  sorry

/-- CE-07.3 (Danckwerts outlet condition). The profile satisfies `c′(L) = 0`. -/
theorem danckwertsProfile_outlet {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) :
    deriv (danckwertsProfile D u k L cin) L = 0 := by
  sorry

/-- CE-07.4 (Danckwerts–Wehner–Wilhelm outlet ratio). For `c_in ≠ 0`,
`c(L)/c_in = 4q e^{Pe/2} / ((1 + q)² e^{qPe/2} − (1 − q)² e^{−qPe/2})` with `Pe = uL/D`,
`Da = kL/u` and `q = √(1 + 4 Da/Pe)`. -/
theorem danckwertsProfile_outlet_ratio {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L)
    (hk : 0 ≤ k) (hcin : cin ≠ 0) :
    danckwertsProfile D u k L cin L / cin = danckwertsRatio (peclet u L D) (damkohler k L u) := by
  sorry

/-- CE-07.5 (plug-flow limit). For fixed `Da`, the outlet ratio tends to `e^{−Da}`, the
first-order plug-flow conversion, as `Pe → ∞`. -/
theorem danckwertsRatio_tendsto_plugFlow (Da : ℝ) :
    Tendsto (fun Pe => danckwertsRatio Pe Da) atTop (𝓝 (Real.exp (-Da))) := by
  sorry

/-- CE-07.6 (plug-flow limit in the dispersion coefficient). With `u, L > 0` and `k` fixed, the outlet
ratio `danckwertsRatio (uL/D) (kL/u)` tends to `e^{−kL/u}` as `D → 0⁺`. -/
theorem danckwerts_tendsto_plugFlow_dispersion {u k L : ℝ} (hu : 0 < u) (hL : 0 < L) :
    Tendsto (fun D => danckwertsRatio (peclet u L D) (damkohler k L u)) (𝓝[>] 0)
      (𝓝 (Real.exp (-(k * L / u)))) := by
  sorry

/-- CE-07.7 (uniqueness). For `D, u, L > 0` and `k ≥ 0`, any `c` that is differentiable with a
differentiable derivative on `ℝ`, satisfies `D c″ − u c′ − k c = 0` on `[0, L]` and both Danckwerts
conditions, coincides with the two-exponential profile on `[0, L]`. -/
theorem danckwerts_unique {D u k L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hk : 0 ≤ k)
    {c : ℝ → ℝ} (hc : Differentiable ℝ c) (hc' : Differentiable ℝ (deriv c))
    (hode : ∀ x ∈ Icc 0 L, D * deriv (deriv c) x - u * deriv c x - k * c x = 0)
    (hin : u * cin = u * c 0 - D * deriv c 0) (hout : deriv c L = 0) :
    ∀ x ∈ Icc 0 L, c x = danckwertsProfile D u k L cin x := by
  sorry

end Coelestis.ChemicalEngineering
