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

private lemma orthogonal_inner {d : ℕ} (R : Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : inner ℝ (R • x) (R • y) = inner ℝ x y := by
  have hOrth : R.1ᵀ * R.1 = 1 := Matrix.mem_orthogonalGroup_iff'.mp R.2
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  change (R.1 *ᵥ WithLp.ofLp y) ⬝ᵥ (R.1 *ᵥ WithLp.ofLp x) = _
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hOrth,
    Matrix.vecMul_one]

/-- **Two-cocycle identity on the full Galilean group.** -/
theorem bargmannCochain_cocycle {d : ℕ} (m : ℝ) (g h l : GalileanGroup d) :
    bargmannCochain m g h + bargmannCochain m (g * h) l =
      bargmannCochain m h l + bargmannCochain m g (h * l) := by
  have hNorm : ‖g.rotation • h.velocity‖ ^ 2 = ‖h.velocity‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, orthogonal_inner]
  have hPair : inner ℝ (g.rotation • h.velocity)
      (g.rotation • (h.rotation • l.spaceTranslation)) =
      inner ℝ h.velocity (h.rotation • l.spaceTranslation) := orthogonal_inner _ _ _
  simp only [bargmannCochain, GalileanGroup.mul_velocity, GalileanGroup.mul_rotation,
    GalileanGroup.mul_spaceTranslation, GalileanGroup.mul_timeTranslation, Time.add_val,
    mul_smul, smul_add, GalileanGroup.orthogonal_smul_smul, inner_add_left, inner_add_right,
    real_inner_smul_right, norm_add_sq_real]
  rw [hNorm, hPair, real_inner_comm (g.rotation • h.velocity) g.velocity]
  ring

/-- **Nontriviality.** In dimension at least one the mass-`m` cocycle is a coboundary exactly for
`m = 0`. -/
theorem bargmannCochain_coboundary_iff {d : ℕ} (hd : 0 < d) (m : ℝ) :
    (∃ β : GalileanGroup d → ℝ, ∀ g h, bargmannCochain m g h = β g + β h - β (g * h)) ↔
      m = 0 := by
  constructor
  · rintro ⟨β, hβ⟩
    let w : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have hw : inner ℝ w w = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq]
      simp [w]
    let boost : GalileanGroup d := ⟨1, w, 0, 0⟩
    let shift : GalileanGroup d := ⟨1, 0, w, 0⟩
    have hCommute : boost * shift = shift * boost := by
      refine GalileanGroup.ext ?_ ?_ ?_ ?_
      · rfl
      · simp [boost, shift]
      · simp [boost, shift]
      · simp [boost, shift]
    have h1 := hβ boost shift
    have h2 := hβ shift boost
    rw [hCommute] at h1
    have hBoost : bargmannCochain m boost shift = m := by
      simp [bargmannCochain, boost, shift, hw]
    have hShift : bargmannCochain m shift boost = 0 := by
      simp [bargmannCochain, boost, shift]
    rw [hBoost] at h1
    rw [hShift] at h2
    linarith
  · rintro rfl
    exact ⟨fun _ => 0, fun g h => by simp [bargmannCochain]⟩

/-- Cocycles of different masses are not cohomologous. -/
theorem bargmannCochain_mass_injective {d : ℕ} (hd : 0 < d) (m m' : ℝ)
    (hEquivalent : ∃ β : GalileanGroup d → ℝ, ∀ g h,
      bargmannCochain m g h - bargmannCochain m' g h = β g + β h - β (g * h)) : m = m' := by
  obtain ⟨β, hβ⟩ := hEquivalent
  have hDiff : m - m' = 0 := (bargmannCochain_coboundary_iff hd (m - m')).mp
    ⟨β, fun g h => by
      rw [← hβ g h]
      unfold bargmannCochain
      ring⟩
  linarith

end Coelestis.ClassicalMechanics
