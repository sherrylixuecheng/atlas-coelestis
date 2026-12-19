import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# CM-49 · Two-body reduction to a one-body central problem (statement)

**Theory.** Two point masses `m₁, m₂ > 0` at `r₁, r₂ ∈ ℝ³` interact through a force that depends
only on their separation: `m₁ r̈₁ = F(r₁ - r₂)` and `m₂ r̈₂ = -F(r₁ - r₂)` (Newton's third law, no
external force). With total mass `M = m₁ + m₂`, centre of mass `R = (m₁ r₁ + m₂ r₂) / M`, relative
coordinate `r = r₁ - r₂` and reduced mass `μ = m₁ m₂ / M`:
* the total momentum `m₁ ṙ₁ + m₂ ṙ₂` is conserved and the centre of mass has zero acceleration, so
  it moves uniformly, `R(t) = R(0) + t Ṙ(0)`;
* the relative coordinate obeys the one-body equation `μ r̈ = F(r)`;
* the kinetic energy and the angular momentum (about the origin) split exactly into a
  centre-of-mass part and a relative part:
  `m₁|v₁|²/2 + m₂|v₂|²/2 = M|V|²/2 + μ|v|²/2` and
  `r₁ × m₁v₁ + r₂ × m₂v₂ = R × MV + r × μv` (`V = Ṙ`, `v = ṙ`);
* for a central force `F(x) = f(x) x` the relative angular momentum `r × μ ṙ` is conserved, so
  the relative motion is a one-body central-force problem (CM-01 is the case
  `F(x) = -k x / |x|³`);
* conversely `r₁ = R + (m₂/M) r`, `r₂ = R - (m₁/M) r`, and any uniform motion of `R` together with
  any solution of `μ r̈ = F(r)` gives back a solution of the two-body equations.

**Setting.** Vectors of `ℝ³` are `Fin 3 → ℝ`, with Mathlib's dot product `⬝ᵥ` and cross product
`⨯₃`. A two-body motion (`IsTwoBodyMotion`) is given by positions `r₁, r₂` and velocities
`v₁, v₂ : ℝ → ℝ³` defined for all times, with `HasDerivAt` hypotheses: `ṙᵢ = vᵢ` and Newton's
second law in momentum form `d(m₁ v₁)/dt = F(r₁ - r₂)`, `d(m₂ v₂)/dt = -F(r₁ - r₂)`. The
interaction `F : ℝ³ → ℝ³` is an arbitrary function of the separation (no regularity is needed,
since it is only evaluated along the motion).

**Assumptions** (explicit hypotheses). `0 < m₁`, `0 < m₂` for the reduced equation, the central
conservation law and the converse; only `m₁ + m₂ ≠ 0` for the algebraic splittings and
reconstructions; none for the uniform motion of the centre of mass and momentum conservation.
Centrality is the hypothesis `∀ x, F x = f x • x`.

**Not covered.** Potential energy and conservation of total energy (they need `F = -∇U` with a
differentiable potential; the kinetic split here is the algebraic core, and `U(r₁ - r₂)` depends
on `r` alone); existence and uniqueness of solutions; external forces; more than two bodies;
the Lagrangian or Hamiltonian form of the reduction; relativistic two-body problems.

**Proof sketch.** Adding the two equations of motion gives `d(m₁v₁ + m₂v₂)/dt = F - F = 0`; the
centre-of-mass velocity is constant, so `R(t) - t Ṙ(0)` has zero derivative. Dividing the
equations by the masses and subtracting gives `r̈ = (1/m₁ + 1/m₂) F = F / μ`. The splittings are
componentwise polynomial identities in `1/M`, closed by `linear_combination` with
`M⁻¹ M = 1`. For the central law, `d(r × μ ṙ)/dt = ṙ × μṙ + r × f(r) r = 0`. For the converse,
`m₁ · (m₂/M) = m₂ · (m₁/M) = μ`, so `d(m₁ v₁)/dt = m₁ V̇ + d(μ v)/dt = F(r)`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ClassicalMechanics/TwoBodyReduction.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id CM-49 (proposed).
-/

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Reduced mass `μ = m₁ m₂ / (m₁ + m₂)`. -/
noncomputable def twoBodyReducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

/-- Mass-weighted mean `(m₁ x₁ + m₂ x₂) / (m₁ + m₂)`: the centre of mass for positions, the
centre-of-mass velocity for velocities. -/
noncomputable def twoBodyCentreOfMass (m₁ m₂ : ℝ) (x₁ x₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (m₁ + m₂)⁻¹ • (m₁ • x₁ + m₂ • x₂)

/-- Kinetic energy `m |v|² / 2`. -/
noncomputable def twoBodyKineticEnergy (m : ℝ) (v : Fin 3 → ℝ) : ℝ := m * (v ⬝ᵥ v) / 2

/-- Angular momentum `x × (m v)` about the origin. -/
def twoBodyAngularMomentum (m : ℝ) (x v : Fin 3 → ℝ) : Fin 3 → ℝ := x ⨯₃ (m • v)

/-- A motion of two bodies of masses `m₁, m₂` interacting through a force `F` of the separation:
`ṙ₁ = v₁`, `ṙ₂ = v₂`, `d(m₁ v₁)/dt = F(r₁ - r₂)` and `d(m₂ v₂)/dt = -F(r₁ - r₂)`. -/
structure IsTwoBodyMotion (m₁ m₂ : ℝ) (F : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ) : Prop where
  /-- The velocity of the first body is the derivative of its position. -/
  hasDerivAt_pos₁ : ∀ t, HasDerivAt r₁ (v₁ t) t
  /-- The velocity of the second body is the derivative of its position. -/
  hasDerivAt_pos₂ : ∀ t, HasDerivAt r₂ (v₂ t) t
  /-- Newton's second law for the first body: the force exerted by the second. -/
  hasDerivAt_mom₁ : ∀ t, HasDerivAt (fun s => m₁ • v₁ s) (F (r₁ t - r₂ t)) t
  /-- Newton's second law for the second body: the opposite force (third law). -/
  hasDerivAt_mom₂ : ∀ t, HasDerivAt (fun s => m₂ • v₂ s) (-F (r₁ t - r₂ t)) t

/-! ### Centre of mass -/

/-- The centre of mass moves with the centre-of-mass velocity. -/
theorem twoBody_hasDerivAt_centreOfMass {m₁ m₂ : ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ} (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    HasDerivAt (fun s => twoBodyCentreOfMass m₁ m₂ (r₁ s) (r₂ s))
      (twoBodyCentreOfMass m₁ m₂ (v₁ t) (v₂ t)) t := by
  sorry

/-- **The centre of mass is not accelerated:** the centre-of-mass velocity has derivative `0`. -/
theorem twoBody_centreOfMass_accel_zero {m₁ m₂ : ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ} (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    HasDerivAt (fun s => twoBodyCentreOfMass m₁ m₂ (v₁ s) (v₂ s)) 0 t := by
  sorry

/-- **Conservation of total momentum** `m₁ v₁ + m₂ v₂`. -/
theorem twoBody_totalMomentum_const {m₁ m₂ : ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ} (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    m₁ • v₁ t + m₂ • v₂ t = m₁ • v₁ 0 + m₂ • v₂ 0 := by
  sorry

/-- **The centre of mass moves uniformly:** `R(t) = R(0) + t V(0)`. -/
theorem twoBody_centreOfMass_uniform {m₁ m₂ : ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ} (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    twoBodyCentreOfMass m₁ m₂ (r₁ t) (r₂ t) =
      twoBodyCentreOfMass m₁ m₂ (r₁ 0) (r₂ 0) + t • twoBodyCentreOfMass m₁ m₂ (v₁ 0) (v₂ 0) := by
  sorry

/-! ### The relative motion -/

/-- The relative coordinate `r = r₁ - r₂` has velocity `v₁ - v₂`. -/
theorem twoBody_hasDerivAt_relative {m₁ m₂ : ℝ} {F : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ} (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    HasDerivAt (fun s => r₁ s - r₂ s) (v₁ t - v₂ t) t := by
  sorry

/-- **Reduced one-body equation** `μ r̈ = F(r)`: the derivative of `μ (v₁ - v₂)` is
`F(r₁ - r₂)`, with `μ = m₁ m₂ / (m₁ + m₂)`. -/
theorem twoBody_reducedMass_equation {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ}
    (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    HasDerivAt (fun s => twoBodyReducedMass m₁ m₂ • (v₁ s - v₂ s)) (F (r₁ t - r₂ t)) t := by
  sorry

/-- **Central forces: the relative angular momentum is conserved.** If `F(x) = f(x) x`, then
`r × μ ṙ` is constant along the motion. -/
theorem twoBody_relativeAngularMomentum_const {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ} (hCentral : ∀ x, F x = f x • x)
    {r₁ r₂ v₁ v₂ : ℝ → Fin 3 → ℝ} (h : IsTwoBodyMotion m₁ m₂ F r₁ r₂ v₁ v₂) (t : ℝ) :
    twoBodyAngularMomentum (twoBodyReducedMass m₁ m₂) (r₁ t - r₂ t) (v₁ t - v₂ t) =
      twoBodyAngularMomentum (twoBodyReducedMass m₁ m₂) (r₁ 0 - r₂ 0) (v₁ 0 - v₂ 0) := by
  sorry

/-! ### Splitting of kinetic energy and angular momentum -/

/-- **Kinetic energy splits** into the centre-of-mass part and the relative part:
`m₁|v₁|²/2 + m₂|v₂|²/2 = M|V|²/2 + μ|v₁ - v₂|²/2`. -/
theorem twoBody_kineticEnergy_split {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (v₁ v₂ : Fin 3 → ℝ) :
    twoBodyKineticEnergy m₁ v₁ + twoBodyKineticEnergy m₂ v₂ =
      twoBodyKineticEnergy (m₁ + m₂) (twoBodyCentreOfMass m₁ m₂ v₁ v₂) +
        twoBodyKineticEnergy (twoBodyReducedMass m₁ m₂) (v₁ - v₂) := by
  sorry

/-- **Angular momentum splits** into the centre-of-mass part and the relative part:
`r₁ × m₁v₁ + r₂ × m₂v₂ = R × MV + (r₁ - r₂) × μ(v₁ - v₂)`. -/
theorem twoBody_angularMomentum_split {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ v₁ v₂ : Fin 3 → ℝ) :
    twoBodyAngularMomentum m₁ x₁ v₁ + twoBodyAngularMomentum m₂ x₂ v₂ =
      twoBodyAngularMomentum (m₁ + m₂) (twoBodyCentreOfMass m₁ m₂ x₁ x₂)
          (twoBodyCentreOfMass m₁ m₂ v₁ v₂) +
        twoBodyAngularMomentum (twoBodyReducedMass m₁ m₂) (x₁ - x₂) (v₁ - v₂) := by
  sorry

/-! ### Reconstruction -/

/-- **Reconstruction of the first body:** `r₁ = R + (m₂ / M) (r₁ - r₂)`. -/
theorem twoBody_reconstruct_pos₁ {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ : Fin 3 → ℝ) :
    x₁ = twoBodyCentreOfMass m₁ m₂ x₁ x₂ + (m₂ / (m₁ + m₂)) • (x₁ - x₂) := by
  sorry

/-- **Reconstruction of the second body:** `r₂ = R - (m₁ / M) (r₁ - r₂)`. -/
theorem twoBody_reconstruct_pos₂ {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ : Fin 3 → ℝ) :
    x₂ = twoBodyCentreOfMass m₁ m₂ x₁ x₂ - (m₁ / (m₁ + m₂)) • (x₁ - x₂) := by
  sorry

/-- The bodies placed at `X + (m₂/M) x` and `X - (m₁/M) x` have centre of mass `X`. -/
theorem twoBody_centreOfMass_of_reduced {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (X x : Fin 3 → ℝ) :
    twoBodyCentreOfMass m₁ m₂ (X + (m₂ / (m₁ + m₂)) • x) (X - (m₁ / (m₁ + m₂)) • x) = X := by
  sorry

/-- The bodies placed at `X + (m₂/M) x` and `X - (m₁/M) x` have separation `x`. -/
theorem twoBody_relative_of_reduced {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (X x : Fin 3 → ℝ) :
    (X + (m₂ / (m₁ + m₂)) • x) - (X - (m₁ / (m₁ + m₂)) • x) = x := by
  sorry

/-- **Converse:** a uniformly moving centre of mass `R` (`Ṙ = V`, `V̇ = 0`) and a solution `r` of
the reduced equation `μ r̈ = F(r)` give a two-body motion `r₁ = R + (m₂/M) r`,
`r₂ = R - (m₁/M) r`. -/
theorem isTwoBodyMotion_of_reduced {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {R V r v : ℝ → Fin 3 → ℝ}
    (hR : ∀ t, HasDerivAt R (V t) t) (hV : ∀ t, HasDerivAt V 0 t)
    (hr : ∀ t, HasDerivAt r (v t) t)
    (hv : ∀ t, HasDerivAt (fun s => twoBodyReducedMass m₁ m₂ • v s) (F (r t)) t) :
    IsTwoBodyMotion m₁ m₂ F
      (fun t => R t + (m₂ / (m₁ + m₂)) • r t) (fun t => R t - (m₁ / (m₁ + m₂)) • r t)
      (fun t => V t + (m₂ / (m₁ + m₂)) • v t) (fun t => V t - (m₁ / (m₁ + m₂)) • v t) := by
  sorry

end Coelestis.ClassicalMechanics
