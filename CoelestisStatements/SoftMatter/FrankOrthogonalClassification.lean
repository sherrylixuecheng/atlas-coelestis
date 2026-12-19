import CoelestisStatements.SoftMatter.FrankFrameBoundary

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

/-- Classification of an orthogonally invariant tangent-jet density in an aligned frame. -/
theorem frank_aligned_orthogonal_classification (q : FrankQuadraticCoefficients)
    (hInvariant : FrankAlignedOrthogonalInvariant q) (a b c d e f : ℝ) :
    frankAlignedDensity q (frankJet a b c d e f) =
      (q.ss + q.xx) * (a + d) ^ 2 + (q.tt + q.xx) * (c - b) ^ 2 +
        q.ee * (e ^ 2 + f ^ 2) - 4 * q.xx * (a * d - b * c) := by
  sorry

/-- The classified density has the intrinsic Frank form in any orthonormal director frame. -/
theorem frank_orthogonal_classification_in_frame
    (R A : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (hOrthogonal : R * Rᵀ = 1)
    (hDirector : R *ᵥ Pi.single 2 1 = n) (hTangent : n ᵥ* A = 0)
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q) :
    frankAlignedDensity q (Rᵀ * A * R) =
      (q.ss + q.xx) * A.trace ^ 2 + (q.tt + q.xx) * frankTwistSq n A +
        q.ee * frankBendSq n A - 2 * q.xx * frankSaddleDensity A := by
  sorry

end Coelestis.SoftMatter
