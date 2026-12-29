import Physlib.SpaceAndTime.GalileanGroup.Basic
import Physlib.SpaceAndTime.Space.EuclideanGroup.AffineGroup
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

Catalogue id: CM-21. Proof by GPT-6.2 Sol medium.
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
  have hInner (R : Matrix.orthogonalGroup (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (R • x) (R • y) = inner ℝ x y :=
    (EuclideanGroup.orthogonalToLinearIsometryEquiv R).inner_map_map x y
  have hNorm (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
      ‖R • x‖ = ‖x‖ := (EuclideanGroup.orthogonalToLinearIsometryEquiv R).norm_map x
  simp only [bargmannCochain, GalileanGroup.mul_rotation, GalileanGroup.mul_velocity,
    GalileanGroup.mul_spaceTranslation, GalileanGroup.mul_timeTranslation, Time.add_val,
    mul_smul, smul_add, GalileanGroup.orthogonal_smul_smul, inner_add_left, inner_add_right,
    norm_add_sq_real, hInner, hNorm, real_inner_smul_right]
  rw [real_inner_comm g.velocity (g.rotation • h.velocity)]
  ring

/-- **Nontriviality.** In dimension at least one the mass-`m` cocycle is a coboundary exactly for
`m = 0`. -/
theorem bargmannCochain_coboundary_iff {d : ℕ} (hd : 0 < d) (m : ℝ) :
    (∃ β : GalileanGroup d → ℝ, ∀ g h, bargmannCochain m g h = β g + β h - β (g * h)) ↔
      m = 0 := by
  constructor
  · rintro ⟨β, hβ⟩
    let i : Fin d := ⟨0, hd⟩
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    let g : GalileanGroup d := ⟨1, e, 0, 0⟩
    let h : GalileanGroup d := ⟨1, 0, e, 0⟩
    have hComm : g * h = h * g := by
      apply GalileanGroup.ext <;> simp [g, h]
    have hPair := hβ g h
    have hReverse := hβ h g
    rw [hComm] at hPair
    have hE : inner ℝ e e = 1 := by simp [e]
    simp only [bargmannCochain, g, h, one_smul, Time.zero_val, mul_zero, add_zero,
      inner_zero_left, inner_zero_right, hE, mul_one] at hPair hReverse
    linarith
  · rintro rfl
    exact ⟨fun _ => 0, fun _ _ => by simp [bargmannCochain]⟩

/-- Cocycles of different masses are not cohomologous. -/
theorem bargmannCochain_mass_injective {d : ℕ} (hd : 0 < d) (m m' : ℝ)
    (hEquivalent : ∃ β : GalileanGroup d → ℝ, ∀ g h,
      bargmannCochain m g h - bargmannCochain m' g h = β g + β h - β (g * h)) : m = m' := by
  obtain ⟨β, hβ⟩ := hEquivalent
  have h : ∃ β : GalileanGroup d → ℝ, ∀ g h,
      bargmannCochain (m - m') g h = β g + β h - β (g * h) := by
    refine ⟨β, fun g h => ?_⟩
    rw [← hβ]
    unfold bargmannCochain
    ring
  exact sub_eq_zero.mp ((bargmannCochain_coboundary_iff hd (m - m')).mp h)

end Coelestis.ClassicalMechanics
