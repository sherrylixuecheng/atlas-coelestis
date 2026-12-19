import Coelestis.SoftMatter.FrankFrameBoundary

/-!
# PS-15 · Orthogonal jet symmetries imply the Frank density

For a unit director aligned with the third coordinate axis, a tangent
gradient is a real three-by-three matrix with zero third row. A homogeneous
quadratic density invariant under orthogonal changes of transverse axes
has the Frank splay, twist and bend form plus the transverse minor. The
proof implements the quarter turn, reflection and eighth turn directly as
orthogonal matrix conjugations and derives their actions on the gradient
coordinates. Integration of the minor is handled by the saddle-splay
boundary identity elsewhere in this direction.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Matrix

/-- Evaluate a quadratic form in the splay, twist, shear and bend coordinates of a jet. -/
noncomputable def frankAlignedDensity
    (q : FrankQuadraticCoefficients) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frankQuadratic q (A 0 0 + A 1 1) (A 1 0 - A 0 1) (A 0 0 - A 1 1)
    (A 0 1 + A 1 0) (A 0 2) (A 1 2)

/-- Invariance under the transverse orthogonal group, acting on the gradient by conjugation. -/
def FrankAlignedOrthogonalInvariant (q : FrankQuadraticCoefficients) : Prop :=
  ∀ (R A : Matrix (Fin 3) (Fin 3) ℝ), R * Rᵀ = 1 →
    R *ᵥ (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 →
    (∀ j, A 2 j = 0) →
    frankAlignedDensity q (R * A * Rᵀ) = frankAlignedDensity q A

/-- Cartesian matrix of a tangent jet with the director in the third coordinate direction. -/
def frankJet (a b c d e f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, b, e; c, d, f; 0, 0, 0]

private def frankTransverseRotation (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![u, -v, 0; v, u, 0; 0, 0, 1]

private theorem frank_orthogonal_rotation
    (u v : ℝ) (hCircle : u ^ 2 + v ^ 2 = 1) :
    frankTransverseRotation u v * (frankTransverseRotation u v)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frankTransverseRotation, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> nlinarith only [hCircle]

private theorem frank_rotation_preserves_axis (u v : ℝ) :
    frankTransverseRotation u v *ᵥ (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 := by
  funext i
  fin_cases i <;>
    norm_num [frankTransverseRotation, Matrix.mulVec, dotProduct_single_one,
      Pi.single_apply]

private theorem frank_density_rotation (q : FrankQuadraticCoefficients)
    (u v s t x y e f : ℝ) (hCircle : u ^ 2 + v ^ 2 = 1)
    (hInvariant : FrankAlignedOrthogonalInvariant q) :
    frankQuadratic q s t ((u ^ 2 - v ^ 2) * x - 2 * u * v * y)
      (2 * u * v * x + (u ^ 2 - v ^ 2) * y) (u * e - v * f) (v * e + u * f) =
      frankQuadratic q s t x y e f := by
  have h := hInvariant (frankTransverseRotation u v)
    (frankJet ((s + x) / 2) ((y - t) / 2) ((y + t) / 2) ((s - x) / 2) e f)
    (frank_orthogonal_rotation u v hCircle) (frank_rotation_preserves_axis u v)
    (by intro j; fin_cases j <;> rfl)
  norm_num [frankAlignedDensity, frankTransverseRotation, frankJet, Matrix.mul_apply,
    Fin.sum_univ_three] at h
  have hs : (u ^ 2 + v ^ 2) * s = s := by rw [hCircle, one_mul]
  have ht : (u ^ 2 + v ^ 2) * t = t := by rw [hCircle, one_mul]
  convert h using 2 <;> first | ring1 | nlinarith only [hs, ht]

private theorem frank_density_reflection (q : FrankQuadraticCoefficients)
    (s t x y e f : ℝ) (hInvariant : FrankAlignedOrthogonalInvariant q) :
    frankQuadratic q s (-t) x (-y) e (-f) = frankQuadratic q s t x y e f := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
  have hR : R * Rᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hAxis : R *ᵥ (Pi.single 2 1 : Fin 3 → ℝ) = Pi.single 2 1 := by
    funext i
    fin_cases i <;> norm_num [R, Matrix.mulVec, dotProduct_single_one, Pi.single_apply]
  have h := hInvariant R
    (frankJet ((s + x) / 2) ((y - t) / 2) ((y + t) / 2) ((s - x) / 2) e f)
    hR hAxis (by intro j; fin_cases j <;> rfl)
  norm_num [frankAlignedDensity, R, frankJet, Matrix.mul_apply, Fin.sum_univ_three] at h
  convert h using 2 <;> ring

private theorem frank_quadratic_symmetries (q : FrankQuadraticCoefficients)
    (hInvariant : FrankAlignedOrthogonalInvariant q) :
    (∀ s t x y e f, frankQuadratic q s t (-x) (-y) (-f) e =
      frankQuadratic q s t x y e f) ∧
    (∀ s t x y e f, frankQuadratic q s (-t) x (-y) e (-f) =
      frankQuadratic q s t x y e f) ∧
    (∀ s t x y, frankQuadratic q s t (-y) x 0 0 =
      frankQuadratic q s t x y 0 0) := by
  have hQuarter (s t x y e f : ℝ) :=
    frank_density_rotation q 0 1 s t x y e f (by norm_num) hInvariant
  have hEighth (s t x y : ℝ) :
      frankQuadratic q s t (-y) x 0 0 = frankQuadratic q s t x y 0 0 := by
    let w := Real.sqrt (1 / 2 : ℝ)
    have hSquare : w ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hCircle : w ^ 2 + w ^ 2 = 1 := by linarith only [hSquare]
    have hDouble : 2 * w * w = 1 := by nlinarith only [hSquare]
    simpa [hDouble] using frank_density_rotation q w w s t x y 0 0 hCircle hInvariant
  exact ⟨by simpa using hQuarter,
    fun s t x y e f => frank_density_reflection q s t x y e f hInvariant, hEighth⟩

/-- Classification of an orthogonally invariant tangent-jet density in an aligned frame. -/
theorem frank_aligned_orthogonal_classification (q : FrankQuadraticCoefficients)
    (hInvariant : FrankAlignedOrthogonalInvariant q) (a b c d e f : ℝ) :
    frankAlignedDensity q (frankJet a b c d e f) =
      (q.ss + q.xx) * (a + d) ^ 2 + (q.tt + q.xx) * (c - b) ^ 2 +
        q.ee * (e ^ 2 + f ^ 2) - 4 * q.xx * (a * d - b * c) := by
  obtain ⟨hQuarter, hMirror, hEighth⟩ := frank_quadratic_symmetries q hInvariant
  simpa [frankAlignedDensity, frankJet] using
    frank_quadratic_reduction q hQuarter hMirror hEighth a b c d e f

/-- The classified density has the intrinsic Frank form in any orthonormal director frame. -/
theorem frank_orthogonal_classification_in_frame
    (R A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hOrthogonal : R * Rᵀ = 1)
    (hDirector : R *ᵥ Pi.single 2 1 = n) (hTangent : n ᵥ* A = 0)
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q) :
    frankAlignedDensity q (Rᵀ * A * R) =
      (q.ss + q.xx) * A.trace ^ 2 + (q.tt + q.xx) * frankTwistSq n A +
        q.ee * frankBendSq n A - 2 * q.xx * frankSaddleDensity A := by
  obtain ⟨hQuarter, hMirror, hEighth⟩ := frank_quadratic_symmetries q hInvariant
  exact frank_director_frame_reduction R A n hOrthogonal hDirector hTangent
    q hQuarter hMirror hEighth

end Coelestis.SoftMatter
