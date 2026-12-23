import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# MR-34 · Depletion approximation of the abrupt p-n junction (statement)

**Theory.** In the depletion approximation an abrupt p-n junction at `x = 0` carries the space
charge `ρ = −q N_A` on `(−x_p, 0)` (ionized acceptors) and `ρ = +q N_D` on `(0, x_n)` (ionized
donors), and no charge or field outside `[−x_p, x_n]`. Integrating Poisson's equation
`dE/dx = ρ/ε` with zero field at both depletion edges gives a triangular field, charge neutrality
`N_A x_p = N_D x_n`, the peak field at the metallurgical junction, and, from the potential drop
`V_bi − V` across the layer, the depletion width
`W = x_p + x_n = √(2 ε (V_bi − V)(N_A + N_D) / (q N_A N_D))`. The charge per unit area on each
side is `Q = q N_A x_p = √(2 q ε N_A N_D (V_bi − V)/(N_A + N_D))`, and the small-signal depletion
capacitance per area `C = −dQ/dV = ε / W` scales as `(V_bi − V)^{−1/2}` (Shockley 1949; Sze and
Ng, *Physics of Semiconductor Devices*).

**Setting and assumptions** (all explicit hypotheses):
* One dimension, with the p side on `x < 0` and the n side on `x > 0`; uniform dopings
  `N_A, N_D > 0`, elementary charge `q > 0` and permittivity `ε > 0`, the same on both sides.
* Depletion edges `x_p, x_n > 0` are unknowns, fixed by the boundary conditions below.
* Full depletion: Poisson's equation with the piecewise-constant charge holds on the two open
  pieces, `E′ = −q N_A/ε` on `(−x_p, 0)` and `E′ = q N_D/ε` on `(0, x_n)`. The field `E` is
  continuous on `[−x_p, x_n]` (no surface charge at the junction).
* Neutral regions carry no field: `E(−x_p) = 0 = E(x_n)`.
* The electrostatic potential `ψ` is continuous on `[−x_p, x_n]` with `ψ′ = −E` on the two open
  pieces; its rise across the layer is `ψ(x_n) − ψ(−x_p) = V_bi − V` at applied bias `V`.
  The built-in potential `V_bi` is an input here; its value `(kT/q) ln(N_A N_D/n_i²)` is MR-14.1.

Version: abrupt junction, depletion approximation (sharp edges, no mobile carriers inside, none of
the Debye tails), stated as a boundary-value problem whose solution is derived, not assumed. The
capacitance is the derivative of the depletion charge with respect to bias.

Not covered: linearly graded junctions; the Debye-length correction to the depletion edges; the
full Poisson–Boltzmann solution; heterojunctions with different permittivities; forward bias
beyond `V < V_bi`; diffusion (storage) capacitance; breakdown fields.

Notation follows MR-14 (`q`, `NA`, `ND`). Catalogue id: not yet assigned (canon batch B,
direction 54); a natural parent is MR-14, whose note lists depletion electrostatics as not covered.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Depletion width `W = √(2 ε U (N_A + N_D) / (q N_A N_D))` for a potential drop `U = V_bi − V`. -/
noncomputable def depletionWidth (q NA ND ε U : ℝ) : ℝ :=
  Real.sqrt (2 * ε * U * (NA + ND) / (q * NA * ND))

/-- Peak depletion field magnitude `√(2 q N_A N_D U / (ε (N_A + N_D)))` for `U = V_bi − V`. -/
noncomputable def depletionMaxField (q NA ND ε U : ℝ) : ℝ :=
  Real.sqrt (2 * q * NA * ND * U / (ε * (NA + ND)))

/-- Depletion charge per unit area on each side, `Q = √(2 q ε N_A N_D U / (N_A + N_D))`. -/
noncomputable def depletionCharge (q NA ND ε U : ℝ) : ℝ :=
  Real.sqrt (2 * q * ε * NA * ND * U / (NA + ND))

/-- Depletion capacitance per unit area `C = ε / W`. -/
noncomputable def depletionCapacitance (q NA ND ε U : ℝ) : ℝ :=
  ε / depletionWidth q NA ND ε U

/-- **Field profile and neutrality.** Solving Poisson's equation with zero field at both edges
gives the triangular field and `N_A x_p = N_D x_n`. -/
theorem depletion_field_neutrality (q NA ND ε xp xn Vbi V : ℝ) (E ψ : ℝ → ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hxp : 0 < xp) (hxn : 0 < xn)
    (hECont : ContinuousOn E (Set.Icc (-xp) xn))
    (hPoissonP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt E (-(q * NA) / ε) x)
    (hPoissonN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt E (q * ND / ε) x)
    (hEdgeP : E (-xp) = 0) (hEdgeN : E xn = 0)
    (hψCont : ContinuousOn ψ (Set.Icc (-xp) xn))
    (hFieldP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt ψ (-E x) x)
    (hFieldN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt ψ (-E x) x)
    (hDrop : ψ xn - ψ (-xp) = Vbi - V) :
    NA * xp = ND * xn ∧
      (∀ x ∈ Set.Icc (-xp) 0, E x = -(q * NA) * (x + xp) / ε) ∧
      (∀ x ∈ Set.Icc 0 xn, E x = q * ND * (x - xn) / ε) := by
  sorry

/-- **Width, peak field and charge.** Under the same hypotheses the depletion width is
`W(V_bi − V)`, the field magnitude is largest at the junction with value
`√(2 q N_A N_D (V_bi − V)/(ε (N_A + N_D)))`, and the charge per area is `Q(V_bi − V)`. -/
theorem depletion_width_maxField (q NA ND ε xp xn Vbi V : ℝ) (E ψ : ℝ → ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hxp : 0 < xp) (hxn : 0 < xn)
    (hECont : ContinuousOn E (Set.Icc (-xp) xn))
    (hPoissonP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt E (-(q * NA) / ε) x)
    (hPoissonN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt E (q * ND / ε) x)
    (hEdgeP : E (-xp) = 0) (hEdgeN : E xn = 0)
    (hψCont : ContinuousOn ψ (Set.Icc (-xp) xn))
    (hFieldP : ∀ x ∈ Set.Ioo (-xp) 0, HasDerivAt ψ (-E x) x)
    (hFieldN : ∀ x ∈ Set.Ioo 0 xn, HasDerivAt ψ (-E x) x)
    (hDrop : ψ xn - ψ (-xp) = Vbi - V) :
    xp + xn = depletionWidth q NA ND ε (Vbi - V) ∧
      (∀ x ∈ Set.Icc (-xp) xn, |E x| ≤ |E 0|) ∧
      |E 0| = depletionMaxField q NA ND ε (Vbi - V) ∧
      q * NA * xp = depletionCharge q NA ND ε (Vbi - V) := by
  sorry

/-- **Depletion capacitance.** For `V < V_bi` the depletion charge decreases with bias at the
rate `C = ε / W`: `dQ/dV = −C`. -/
theorem depletionCharge_hasDerivAt (q NA ND ε Vbi V : ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hBias : V < Vbi) :
    HasDerivAt (fun v => depletionCharge q NA ND ε (Vbi - v))
      (-depletionCapacitance q NA ND ε (Vbi - V)) V := by
  sorry

/-- **Mott–Schottky law.** `1/C² = 2 (V_bi − V)(N_A + N_D)/(q ε N_A N_D)`, linear in the bias, so
`C ∝ (V_bi − V)^{−1/2}`. -/
theorem depletionCapacitance_inv_sq (q NA ND ε Vbi V : ℝ)
    (hq : 0 < q) (hNA : 0 < NA) (hND : 0 < ND) (hε : 0 < ε) (hBias : V < Vbi) :
    1 / depletionCapacitance q NA ND ε (Vbi - V) ^ 2 =
      2 * (Vbi - V) * (NA + ND) / (q * ε * NA * ND) := by
  sorry

end Coelestis.MaterialsResponse
