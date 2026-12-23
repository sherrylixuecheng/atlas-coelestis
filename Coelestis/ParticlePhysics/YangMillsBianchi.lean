import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing

/-!
# PP-32 · Yang–Mills Bianchi identity for second-order jets

For an associative algebra, regard A, D and S as connection values, first
derivatives and second derivatives. Assume equality of the two mixed
derivative orders, and expand the covariant curvature derivative using the
Leibniz rule. The three cyclic terms cancel by the commutator Jacobi identity.
The theorem can be applied to smooth connection germs and does not require
a choice of gauge or a field equation.
-/

namespace Coelestis.ParticlePhysics

/-- Curvature components of a connection with first derivatives D. -/
def ymJetCurvature {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (i j : Fin 3) : R :=
  D i j - D j i + (A i * A j - A j * A i)

/-- Covariant component ∇ᵢFⱼₖ, expanded by the product rule. -/
def ymJetCovariantCurvature {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (S : Fin 3 → Fin 3 → Fin 3 → R) (i j k : Fin 3) : R :=
  S i j k - S i k j + (D i j * A k - A k * D i j) + (A j * D i k - D i k * A j) +
    (A i * ymJetCurvature A D j k - ymJetCurvature A D j k * A i)

/-- The cyclic covariant derivative of curvature vanishes for commuting mixed jets. -/
theorem ym_jet_bianchi {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (S : Fin 3 → Fin 3 → Fin 3 → R) (hMixed : ∀ i j k, S i j k = S j i k) :
    ymJetCovariantCurvature A D S 0 1 2 + ymJetCovariantCurvature A D S 1 2 0 +
    ymJetCovariantCurvature A D S 2 0 1 = 0 := by
  unfold ymJetCovariantCurvature ymJetCurvature
  rw [hMixed 1 0 2, hMixed 2 1 0, hMixed 2 0 1]
  noncomm_ring

end Coelestis.ParticlePhysics
