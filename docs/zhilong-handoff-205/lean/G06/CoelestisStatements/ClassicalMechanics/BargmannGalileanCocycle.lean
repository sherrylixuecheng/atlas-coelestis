import Physlib.SpaceAndTime.GalileanGroup.Basic
import Mathlib.Tactic

/-!
# The Bargmann two-cocycle on the full Galilean group (CM-21)

Theory. Mass as the obstruction to lifting Galilean symmetry: in quantum mechanics and in the
extended classical phase space, boosts and translations commute only up to a central term
proportional to the mass.

Setting. `GalileanGroup d` of physlib: orthogonal part `R`, boost `v`, space translation `a`,
time translation `b`, with the active composition law. The cochain is
`ξ_m(g, h) = m (⟪v_g, R_g a_h⟫ + ½ ‖v_g‖² b_h)`.

Main results. `ξ_m` satisfies the two-cocycle identity on the whole group, rotations and time
translations included, in every dimension. For `d ≥ 1` it is a coboundary of some (arbitrary,
not necessarily continuous) function exactly when `m = 0`, so different masses give inequivalent
extensions.

Proof sketch. Expand with invariance of the inner product under `R`. A coboundary is symmetric on
commuting pairs; a pure boost and a pure translation commute while `ξ_m` differs by `m ⟪v, a⟫`.

Not covered: general symplectic manifolds with an equivariant moment map, classification of all
central extensions, continuity and Lie-group structure, unitary ray representations.

Catalogue id: CM-21. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Bargmann cochain of mass `m` on the Galilean group. -/
noncomputable def bargmannCochain {d : ℕ} (m : ℝ) (g h : GalileanGroup d) : ℝ :=
  m * (inner ℝ g.velocity (g.rotation • h.spaceTranslation) +
    1 / 2 * ‖g.velocity‖ ^ 2 * h.timeTranslation.val)

/-- **Two-cocycle identity on the full Galilean group.** -/
theorem bargmannCochain_cocycle {d : ℕ} (m : ℝ) (g h l : GalileanGroup d) :
    bargmannCochain m g h + bargmannCochain m (g * h) l =
      bargmannCochain m h l + bargmannCochain m g (h * l) := by
  sorry

/-- **Nontriviality.** In dimension at least one the mass-`m` cocycle is a coboundary exactly for
`m = 0`. -/
theorem bargmannCochain_coboundary_iff {d : ℕ} (hd : 0 < d) (m : ℝ) :
    (∃ β : GalileanGroup d → ℝ, ∀ g h, bargmannCochain m g h = β g + β h - β (g * h)) ↔
      m = 0 := by
  sorry

/-- Cocycles of different masses are not cohomologous. -/
theorem bargmannCochain_mass_injective {d : ℕ} (hd : 0 < d) (m m' : ℝ)
    (hEquivalent : ∃ β : GalileanGroup d → ℝ, ∀ g h,
      bargmannCochain m g h - bargmannCochain m' g h = β g + β h - β (g * h)) : m = m' := by
  sorry

end Coelestis.ClassicalMechanics
