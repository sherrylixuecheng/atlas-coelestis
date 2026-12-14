import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# CM-03 · Lagrange's equilateral central configuration of the three-body problem (statement)

**Theory.** Three point masses attracting by Newtonian gravity form a *central configuration*
when every acceleration points to the centre of mass with one common factor:
`aᵢ = -λ (qᵢ - c)` for all `i`. Lagrange (1772) found that an equilateral triangle is a central
configuration for every choice of positive masses, with `λ = G M / s³`, where `M` is the total
mass and `s` the side length.

**Setting.** Positions `qᵢ` in Euclidean space `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`; `d = 2` is the
planar problem, `d = 3` the spatial one), masses `mᵢ`, gravitational constant `G`. The
Newtonian acceleration of body `i` is `aᵢ = Σ_{j ≠ i} G mⱼ (qⱼ - qᵢ) / ‖qⱼ - qᵢ‖³`, and the
centre of mass is `c = M⁻¹ Σ mᵢ qᵢ` with `M = Σ mᵢ`.

**Assumptions** (explicit hypotheses): every mass is positive and the three mutual distances are
all equal to one `s > 0`. The sign of `G` is not used. The hypothesis `s > 0` (no collision)
is physically required but not used by the algebra: Lean's `x / 0 = 0` would make the collision
case hold trivially.

**Not covered.** Euler's collinear central configurations (the condition on the mass ratios is a
quintic equation in the position of the middle body; it is not stated here), the uniqueness
statement that every non-collinear three-body central configuration is equilateral, and the
rotating or homographic solutions of the equations of motion that a central configuration
generates. The rotating Lagrange solution in the plane is in the vendored Physlib
(`PhyslibAlpha.ClassicalMechanics.OrbitalMechanics.LagrangeEquilateral`); this entry is the
static central-configuration identity for an arbitrary equilateral triangle in any dimension.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ClassicalMechanics/CentralConfigurations.lean` under the same names.
-/

namespace Coelestis.ClassicalMechanics

/-- Total mass of three bodies. -/
def totalMass (m : Fin 3 → ℝ) : ℝ := ∑ i, m i

/-- Centre of mass `M⁻¹ Σ mᵢ qᵢ` of three bodies. -/
noncomputable def centreOfMass {d : ℕ} (m : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (totalMass m)⁻¹ • ∑ i, m i • q i

/-- Newtonian gravitational acceleration of body `i`,
`Σ_{j ≠ i} G mⱼ (qⱼ - qᵢ) / ‖qⱼ - qᵢ‖³`. -/
noncomputable def newtonAcceleration {d : ℕ} (G : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) (i : Fin 3) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ Finset.univ.erase i, (G * m j / ‖q j - q i‖ ^ 3) • (q j - q i)

/-- A central configuration: one factor `λ` with `aᵢ = -λ (qᵢ - c)` for every body. -/
def IsCentralConfiguration {d : ℕ} (G : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ lam : ℝ, ∀ i, newtonAcceleration G m q i = -lam • (q i - centreOfMass m q)

/-- **Lagrange, equilateral triangle.** For positive masses at the vertices of an equilateral
triangle of side `s > 0`, each Newtonian acceleration is `-(G M / s³) (qᵢ - c)`. -/
theorem newtonAcceleration_of_equilateral {d : ℕ} (G s : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) (hm : ∀ i, 0 < m i) (_hs : 0 < s)
    (h01 : ‖q 0 - q 1‖ = s) (h12 : ‖q 1 - q 2‖ = s) (h20 : ‖q 2 - q 0‖ = s) (i : Fin 3) :
    newtonAcceleration G m q i = -(G * totalMass m / s ^ 3) • (q i - centreOfMass m q) := by
  sorry

/-- **Lagrange, equilateral triangle.** Three positive masses at the vertices of an equilateral
triangle of side `s > 0` form a central configuration. -/
theorem isCentralConfiguration_of_equilateral {d : ℕ} (G s : ℝ) (m : Fin 3 → ℝ)
    (q : Fin 3 → EuclideanSpace ℝ (Fin d)) (hm : ∀ i, 0 < m i) (hs : 0 < s)
    (h01 : ‖q 0 - q 1‖ = s) (h12 : ‖q 1 - q 2‖ = s) (h20 : ‖q 2 - q 0‖ = s) :
    IsCentralConfiguration G m q := by
  sorry

end Coelestis.ClassicalMechanics
