import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# NP-28 · Deuteron in a square well: bound-state condition (statement)

**Theory.** The deuteron as a proton-neutron pair with reduced mass `μ` in an attractive
three-dimensional finite square well `V(r) = −V₀` for `r ≤ R` and `V(r) = 0` for `r > R`.
For an s-wave (`l = 0`) bound state of energy `E` with `−V₀ < E < 0`, write `ψ(r) = u(r)/r`; the
radial equation is `u'' = (2μ/ħ²)(V(r) − E) u` with `u(0) = 0`. With
`K = √(2μ(V₀ + E))/ħ` and `κ = √(−2μE)/ħ` the solutions are `u = A sin(K r)` inside and
`u = B e^{−κ r}` outside, and matching `u` and `u'` at `r = R` gives `K cot(K R) = −κ`.
In the dimensionless variables `ξ = K R`, `η = κ R` the condition reads `ξ cos ξ + η sin ξ = 0`
on the circle `ξ² + η² = 2μV₀R²/ħ²`. This is the odd-parity condition of the one-dimensional
finite square well.

* A bound state exists iff `V₀ R² > π² ħ² / (8 μ)`.
* There is at most one bound state when `V₀ R² ≤ 9 π² ħ² / (8 μ)`, hence exactly one for
  `π² ħ² / (8 μ) < V₀ R² ≤ 9 π² ħ² / (8 μ)`.

**Setting and assumptions.** Real parameters `hbar > 0`, `μ > 0`, `V₀ > 0` and `R > 0`. The
bound-state predicate `IsSWaveBoundState hbar μ V₀ R E` is `−V₀ < E < 0` together with the matching
condition `K cot(K R) = −κ` (`Real.cot = cos / sin`). The ansatz
`swaveU A B K κ R r` (`A sin(K r)` for `r ≤ R`, `B e^{−κ r}` for `r > R`) and its piecewise
derivative `swaveDU` are explicit definitions. The theorems show that the matching condition is
exactly the condition that this ansatz, with `A ≠ 0`, is continuously differentiable across
`r = R`; that the ansatz satisfies `u(0) = 0`, the radial equation on both sides of `r = R`, and
`u(r) → 0` as `r → ∞`.

**Not covered here.** That every solution of the radial equation is of the ansatz form (uniqueness
for the linear ODE on each side), the exclusion of `E ≤ −V₀` and `E ≥ 0` from the spectrum
(they are excluded by definition), square integrability of `u` and normalization, the
self-adjoint Hamiltonian on `L²(ℝ³)`, higher partial waves, the tensor force and the D-state
admixture of the real deuteron, and numerical values of `V₀` or `R`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/DeuteronSquareWell.lean` under the same names.
-/

namespace Coelestis.NuclearPhysics

open Real Filter Topology

/-- Interior wave number `K = √(2μ(V₀ + E))/ħ` of the square well of depth `V₀`. -/
noncomputable def wellWaveNumber (hbar μ V₀ E : ℝ) : ℝ :=
  Real.sqrt (2 * μ * (V₀ + E)) / hbar

/-- Exterior decay constant `κ = √(−2μE)/ħ` of a state of energy `E`. -/
noncomputable def decayConstant (hbar μ E : ℝ) : ℝ :=
  Real.sqrt (-(2 * μ * E)) / hbar

/-- The square-well potential: `−V₀` for `r ≤ R`, `0` for `r > R`. -/
noncomputable def squareWellPotential (V₀ R r : ℝ) : ℝ :=
  if r ≤ R then -V₀ else 0

/-- The s-wave ansatz `u(r)`: `A sin(K r)` for `r ≤ R`, `B e^{−κ r}` for `r > R`. -/
noncomputable def swaveU (A B K κ R r : ℝ) : ℝ :=
  if r ≤ R then A * Real.sin (K * r) else B * Real.exp (-κ * r)

/-- The piecewise derivative of the ansatz: `A K cos(K r)` for `r ≤ R`, `−κ B e^{−κ r}` for
`r > R`. -/
noncomputable def swaveDU (A B K κ R r : ℝ) : ℝ :=
  if r ≤ R then A * K * Real.cos (K * r) else -κ * B * Real.exp (-κ * r)

/-- **s-wave bound state of the square well.** `E` lies in `(−V₀, 0)` and satisfies the matching
condition `K cot(K R) = −κ`. -/
def IsSWaveBoundState (hbar μ V₀ R E : ℝ) : Prop :=
  -V₀ < E ∧ E < 0 ∧
    wellWaveNumber hbar μ V₀ E * Real.cot (wellWaveNumber hbar μ V₀ E * R) =
      -decayConstant hbar μ E

/-- Formalization result · NP-28.7. -/
theorem squareWell_cot_eq_iff {K κ x : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    K * Real.cot x = -κ ↔ K * Real.cos x + κ * Real.sin x = 0 := by
  sorry

/-- Proof auxiliary · NP-28.8. -/
theorem wellWaveNumber_pos {hbar μ V₀ E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hE : -V₀ < E) :
    0 < wellWaveNumber hbar μ V₀ E := by
  sorry

/-- Proof auxiliary · NP-28.9. -/
theorem decayConstant_pos {hbar μ E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hE : E < 0) :
    0 < decayConstant hbar μ E := by
  sorry

/-- Proof auxiliary · NP-28.10. -/
theorem wellWaveNumber_sq {hbar μ V₀ E : ℝ} (hμ : 0 ≤ μ) (hE : -V₀ ≤ E) :
    wellWaveNumber hbar μ V₀ E ^ 2 = 2 * μ * (V₀ + E) / hbar ^ 2 := by
  sorry

/-- Proof auxiliary · NP-28.11. -/
theorem decayConstant_sq {hbar μ E : ℝ} (hμ : 0 ≤ μ) (hE : E ≤ 0) :
    decayConstant hbar μ E ^ 2 = -(2 * μ * E) / hbar ^ 2 := by
  sorry

/-- **Matching at the well edge.** For `K, κ > 0`, there is an ansatz with `A ≠ 0` whose value and
derivative agree at `r = R` iff `K cot(K R) = −κ`. -/
theorem swave_matching_iff {K κ R : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    (∃ A B : ℝ, A ≠ 0 ∧ A * Real.sin (K * R) = B * Real.exp (-κ * R) ∧
        A * K * Real.cos (K * R) = -κ * B * Real.exp (-κ * R)) ↔
      K * Real.cot (K * R) = -κ := by
  sorry

/-- **Bound states are matched ansätze.** For `hbar, μ > 0`, `IsSWaveBoundState` holds iff
`−V₀ < E < 0` and some ansatz with `A ≠ 0` and the wave numbers `K(E)`, `κ(E)` has matching value
and derivative at `r = R`. -/
theorem isSWaveBoundState_iff_ansatz {hbar μ V₀ R E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) :
    IsSWaveBoundState hbar μ V₀ R E ↔
      -V₀ < E ∧ E < 0 ∧
        ∃ A B : ℝ, A ≠ 0 ∧
          A * Real.sin (wellWaveNumber hbar μ V₀ E * R) =
            B * Real.exp (-decayConstant hbar μ E * R) ∧
          A * wellWaveNumber hbar μ V₀ E * Real.cos (wellWaveNumber hbar μ V₀ E * R) =
            -decayConstant hbar μ E * B * Real.exp (-decayConstant hbar μ E * R) := by
  sorry

/-- **Regularity at the origin.** The ansatz vanishes at `r = 0` when `R ≥ 0`. -/
theorem swaveU_zero {A B K κ R : ℝ} (hR : 0 ≤ R) : swaveU A B K κ R 0 = 0 := by
  sorry

/-- Proof auxiliary · NP-28.12. -/
theorem swave_inner_hasDerivAt (A K r : ℝ) :
    HasDerivAt (fun x => A * Real.sin (K * x)) (A * (Real.cos (K * r) * (K * 1))) r := by
  sorry

/-- Proof auxiliary · NP-28.13. -/
theorem swave_outer_hasDerivAt (B κ r : ℝ) :
    HasDerivAt (fun x => B * Real.exp (-κ * x)) (B * (Real.exp (-κ * r) * (-κ * 1))) r := by
  sorry

/-- Scientific result · NP-28.14. -/
theorem swaveU_hasDerivAt_edge {A B K κ R : ℝ}
    (hValue : A * Real.sin (K * R) = B * Real.exp (-κ * R))
    (hSlope : A * K * Real.cos (K * R) = -κ * B * Real.exp (-κ * R)) :
    HasDerivAt (swaveU A B K κ R) (swaveDU A B K κ R R) R := by
  sorry

/-- **The matched ansatz is differentiable everywhere** with derivative `swaveDU`, including at the
well edge `r = R`. -/
theorem swaveU_hasDerivAt {A B K κ R : ℝ}
    (hValue : A * Real.sin (K * R) = B * Real.exp (-κ * R))
    (hSlope : A * K * Real.cos (K * R) = -κ * B * Real.exp (-κ * R)) (r : ℝ) :
    HasDerivAt (swaveU A B K κ R) (swaveDU A B K κ R r) r := by
  sorry

/-- **Radial Schrödinger equation off the well edge.** If `K² = 2μ(V₀ + E)/ħ²` and
`κ² = −2μE/ħ²`, then for `r ≠ R` the derivative of `swaveDU` at `r` is
`(2μ/ħ²)(V(r) − E) u(r)`. -/
theorem swaveDU_hasDerivAt {A B K κ R hbar μ V₀ E r : ℝ} (hr : r ≠ R)
    (hKsq : K ^ 2 = 2 * μ * (V₀ + E) / hbar ^ 2) (hκsq : κ ^ 2 = -(2 * μ * E) / hbar ^ 2) :
    HasDerivAt (swaveDU A B K κ R)
      (2 * μ / hbar ^ 2 * (squareWellPotential V₀ R r - E) * swaveU A B K κ R r) r := by
  sorry

/-- **Decay at infinity.** For `κ > 0` the ansatz tends to `0` as `r → ∞`. -/
theorem swaveU_tendsto_zero {A B K κ R : ℝ} (hκ : 0 < κ) :
    Tendsto (swaveU A B K κ R) atTop (𝓝 0) := by
  sorry

/-- Formalization result · NP-28.15. -/
theorem squareWell_root_gt {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) : π / 2 < ξ := by
  sorry

/-- Formalization result · NP-28.16. -/
theorem squareWell_root_lt_pi {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hlt : ξ < 3 * π / 2)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) : ξ < π := by
  sorry

/-- Formalization result · NP-28.17. -/
theorem squareWell_root_eq_tan {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) (hlt : ξ < 3 * π / 2)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) :
    π / 2 < ξ ∧ ξ < π ∧ η = ξ * Real.tan (ξ - π / 2) := by
  sorry

/-- Proof auxiliary · NP-28.18. -/
theorem squareWell_root_not_lt {ξ₁ η₁ ξ₂ η₂ : ℝ} (hξ₁ : 0 < ξ₁) (hη₁ : 0 < η₁) (hξ₂ : 0 < ξ₂)
    (hη₂ : 0 < η₂) (hsum : ξ₁ ^ 2 + η₁ ^ 2 = ξ₂ ^ 2 + η₂ ^ 2) (hlt₁ : ξ₁ < 3 * π / 2)
    (hlt₂ : ξ₂ < 3 * π / 2) (h₁ : ξ₁ * Real.cos ξ₁ + η₁ * Real.sin ξ₁ = 0)
    (h₂ : ξ₂ * Real.cos ξ₂ + η₂ * Real.sin ξ₂ = 0) (hξ : ξ₁ < ξ₂) : False := by
  sorry

/-- Scientific result · NP-28.19. -/
theorem squareWell_root_unique {ξ₁ η₁ ξ₂ η₂ : ℝ} (hξ₁ : 0 < ξ₁) (hη₁ : 0 < η₁) (hξ₂ : 0 < ξ₂)
    (hη₂ : 0 < η₂) (hsum : ξ₁ ^ 2 + η₁ ^ 2 = ξ₂ ^ 2 + η₂ ^ 2)
    (hsmall : ξ₁ ^ 2 + η₁ ^ 2 ≤ (3 * π / 2) ^ 2)
    (h₁ : ξ₁ * Real.cos ξ₁ + η₁ * Real.sin ξ₁ = 0)
    (h₂ : ξ₂ * Real.cos ξ₂ + η₂ * Real.sin ξ₂ = 0) : ξ₁ = ξ₂ ∧ η₁ = η₂ := by
  sorry

/-- Scientific result · NP-28.20. -/
theorem squareWell_root_exists {s : ℝ} (hs : (π / 2) ^ 2 < s) :
    ∃ ξ η : ℝ, 0 < ξ ∧ 0 < η ∧ ξ ^ 2 + η ^ 2 = s ∧ ξ * Real.cos ξ + η * Real.sin ξ = 0 := by
  sorry

/-- Proof auxiliary · NP-28.21. -/
theorem squareWell_threshold_iff {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) :
    (π / 2) ^ 2 < 2 * μ * V₀ * R ^ 2 / hbar ^ 2 ↔ π ^ 2 * hbar ^ 2 / (8 * μ) < V₀ * R ^ 2 := by
  sorry

/-- Proof auxiliary · NP-28.22. -/
theorem squareWell_shallow_iff {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) :
    2 * μ * V₀ * R ^ 2 / hbar ^ 2 ≤ (3 * π / 2) ^ 2 ↔
      V₀ * R ^ 2 ≤ 9 * π ^ 2 * hbar ^ 2 / (8 * μ) := by
  sorry

/-- Scientific result · NP-28.23. -/
theorem squareWell_bound_root {hbar μ V₀ R E : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hR : 0 < R)
    (h : IsSWaveBoundState hbar μ V₀ R E) :
    0 < wellWaveNumber hbar μ V₀ E * R ∧ 0 < decayConstant hbar μ E * R ∧
      (wellWaveNumber hbar μ V₀ E * R) ^ 2 + (decayConstant hbar μ E * R) ^ 2 =
        2 * μ * V₀ * R ^ 2 / hbar ^ 2 ∧
      (wellWaveNumber hbar μ V₀ E * R) * Real.cos (wellWaveNumber hbar μ V₀ E * R) +
        (decayConstant hbar μ E * R) * Real.sin (wellWaveNumber hbar μ V₀ E * R) = 0 := by
  sorry

/-- Scientific result · NP-28.24. -/
theorem squareWell_root_bound {hbar μ V₀ R ξ η : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hR : 0 < R)
    (hξ : 0 < ξ) (hη : 0 < η) (hsum : ξ ^ 2 + η ^ 2 = 2 * μ * V₀ * R ^ 2 / hbar ^ 2)
    (hroot : ξ * Real.cos ξ + η * Real.sin ξ = 0) :
    IsSWaveBoundState hbar μ V₀ R (-((hbar * η / R) ^ 2 / (2 * μ))) := by
  sorry

/-- Proof auxiliary · NP-28.25. -/
theorem decayConstant_sq_mul {hbar μ E : ℝ} (hħ : 0 < hbar) (hμ : 0 ≤ μ) (hE : E ≤ 0) :
    decayConstant hbar μ E ^ 2 * hbar ^ 2 = -(2 * μ * E) := by
  sorry

/-- **Existence threshold.** An s-wave bound state exists iff `V₀ R² > π² ħ² / (8 μ)`. -/
theorem deuteron_bound_exists_iff {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hV : 0 < V₀)
    (hR : 0 < R) :
    (∃ E, IsSWaveBoundState hbar μ V₀ R E) ↔ π ^ 2 * hbar ^ 2 / (8 * μ) < V₀ * R ^ 2 := by
  sorry

/-- **At most one bound state below the second threshold.** If `V₀ R² ≤ 9 π² ħ² / (8 μ)`, any two
s-wave bound-state energies coincide. -/
theorem deuteron_bound_atMostOne {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ) (hV : 0 < V₀)
    (hR : 0 < R) (hShallow : V₀ * R ^ 2 ≤ 9 * π ^ 2 * hbar ^ 2 / (8 * μ)) {E₁ E₂ : ℝ}
    (h₁ : IsSWaveBoundState hbar μ V₀ R E₁) (h₂ : IsSWaveBoundState hbar μ V₀ R E₂) :
    E₁ = E₂ := by
  sorry

/-- **Exactly one bound state** for `π² ħ² / (8 μ) < V₀ R² ≤ 9 π² ħ² / (8 μ)`. -/
theorem deuteron_bound_existsUnique {hbar μ V₀ R : ℝ} (hħ : 0 < hbar) (hμ : 0 < μ)
    (hV : 0 < V₀) (hR : 0 < R) (hDeep : π ^ 2 * hbar ^ 2 / (8 * μ) < V₀ * R ^ 2)
    (hShallow : V₀ * R ^ 2 ≤ 9 * π ^ 2 * hbar ^ 2 / (8 * μ)) :
    ∃! E, IsSWaveBoundState hbar μ V₀ R E := by
  sorry

end Coelestis.NuclearPhysics
