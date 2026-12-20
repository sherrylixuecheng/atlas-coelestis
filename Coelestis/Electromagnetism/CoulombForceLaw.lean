import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Coulomb's force law between two point charges (EL-02)

Theory: a point charge `q₂` at `r₂` produces the Coulomb field
`E(x) = q₂/(4π ε₀) (x - r₂)/‖x - r₂‖³`; the force on a point charge `q₁` at `r₁` is
`F₁₂ = q₁ E(r₁) = q₁ q₂/(4π ε₀) (r₁ - r₂)/‖r₁ - r₂‖³`.

Setting and assumptions: static point charges in three-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 3)`, SI form with vacuum permittivity `ε₀`. Explicit hypotheses:
`0 < ε₀` and distinct positions `r₁ ≠ r₂` where a norm or a sign is computed.

Results: the force is central, `F₁₂ = (q₁ q₂/(4π ε₀ ‖r₁ - r₂‖³)) (r₁ - r₂)`; it obeys Newton's
third law `F₁₂ = -F₂₁`; its magnitude is the inverse-square law
`‖F₁₂‖ = |q₁ q₂|/(4π ε₀ ‖r₁ - r₂‖²)`; and its component along `r₁ - r₂` is
`q₁ q₂/(4π ε₀ ‖r₁ - r₂‖)`, positive (repulsive) exactly for like charges.

Proof sketch: scalar-multiplication algebra, `‖r₂ - r₁‖ = ‖r₁ - r₂‖`, `‖c v‖ = |c| ‖v‖` and
`⟪v, v⟫ = ‖v‖²`.

Not covered: the integral Gauss flux theorem (the flux through a sphere centred on the charge is
Atlas EL-48), off-centre or non-spherical surfaces, superposition of many charges, media with
`ε ≠ ε₀`, and the experimental content of Coulomb's law.

Catalogue parent: EL-02. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open scoped RealInnerProductSpace

/-- Coulomb field at `x` of a point charge `q` at `r0`, in vacuum permittivity `ε0`. -/
noncomputable def pointChargeField (q ε0 : ℝ) (r0 x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (q / (4 * Real.pi * ε0 * ‖x - r0‖ ^ 3)) • (x - r0)

/-- Coulomb force on a charge `q1` at `r1` exerted by a charge `q2` at `r2`. -/
noncomputable def coulombForce (q1 q2 ε0 : ℝ) (r1 r2 : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  q1 • pointChargeField q2 ε0 r2 r1

/-- The Coulomb force is central: it points along `r1 - r2` with coefficient
`q1 q2 / (4π ε0 ‖r1 - r2‖³)`. -/
theorem coulombForce_central (q1 q2 ε0 : ℝ) (r1 r2 : EuclideanSpace ℝ (Fin 3)) :
    coulombForce q1 q2 ε0 r1 r2 =
      (q1 * q2 / (4 * Real.pi * ε0 * ‖r1 - r2‖ ^ 3)) • (r1 - r2) := by
  simp only [coulombForce, pointChargeField]
  rw [smul_smul]
  congr 1
  ring

/-- Newton's third law for the Coulomb force: `F₁₂ = -F₂₁`. -/
theorem coulombForce_antisymm (q1 q2 ε0 : ℝ) (r1 r2 : EuclideanSpace ℝ (Fin 3)) :
    coulombForce q1 q2 ε0 r1 r2 = -coulombForce q2 q1 ε0 r2 r1 := by
  have hNorm : ‖r2 - r1‖ = ‖r1 - r2‖ := norm_sub_rev r2 r1
  have hVec : r2 - r1 = -(r1 - r2) := (neg_sub r1 r2).symm
  rw [coulombForce_central, coulombForce_central, hNorm, hVec, smul_neg, neg_neg]
  congr 1
  ring

/-- Inverse-square law: `‖F₁₂‖ = |q1 q2| / (4π ε0 ‖r1 - r2‖²)` for distinct positions. -/
theorem coulombForce_norm (q1 q2 ε0 : ℝ) (r1 r2 : EuclideanSpace ℝ (Fin 3)) (hε0 : 0 < ε0)
    (hDistinct : r1 ≠ r2) :
    ‖coulombForce q1 q2 ε0 r1 r2‖ = |q1 * q2| / (4 * Real.pi * ε0 * ‖r1 - r2‖ ^ 2) := by
  have hDist : 0 < ‖r1 - r2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDistinct)
  have hDen : 0 < 4 * Real.pi * ε0 * ‖r1 - r2‖ ^ 3 :=
    mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hε0) (pow_pos hDist 3)
  rw [coulombForce_central, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hDen]
  field_simp [hDist.ne', hε0.ne', Real.pi_ne_zero] <;> ring

/-- Component of the force along `r1 - r2`: `q1 q2 / (4π ε0 ‖r1 - r2‖)`, so like charges
repel and unlike charges attract. -/
theorem coulombForce_radial_component (q1 q2 ε0 : ℝ) (r1 r2 : EuclideanSpace ℝ (Fin 3))
    (hε0 : 0 < ε0) (hDistinct : r1 ≠ r2) :
    ⟪coulombForce q1 q2 ε0 r1 r2, r1 - r2⟫ = q1 * q2 / (4 * Real.pi * ε0 * ‖r1 - r2‖) := by
  have hDist : 0 < ‖r1 - r2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDistinct)
  rw [coulombForce_central, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hDist.ne', hε0.ne', Real.pi_ne_zero] <;> ring

/-- Like charges repel: for `q1 q2 > 0` the force has a positive component along `r1 - r2`. -/
theorem coulombForce_like_charges_repel (q1 q2 ε0 : ℝ) (r1 r2 : EuclideanSpace ℝ (Fin 3))
    (hε0 : 0 < ε0) (hDistinct : r1 ≠ r2) (hLike : 0 < q1 * q2) :
    0 < ⟪coulombForce q1 q2 ε0 r1 r2, r1 - r2⟫ := by
  have hDist : 0 < ‖r1 - r2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDistinct)
  rw [coulombForce_radial_component q1 q2 ε0 r1 r2 hε0 hDistinct]
  exact div_pos hLike (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hε0) hDist)

end Coelestis.Electromagnetism
