import Mathlib

/-!
# PP-10 · Local flux in a finite chiral heat regulator

For an odd Dirac matrix, the local insertion of the squared Dirac operator
against the regulated grading is a commutator diagonal. It is the divergence
of an antisymmetric edge flux, so sums over a region receive only crossing
edges. This gives a finite-cutoff localization identity for arbitrary matrix
couplings. The continuum chiral anomaly requires a separate ultraviolet limit.
-/

set_option autoImplicit false
open NormedSpace
open scoped Matrix.Norms.Operator BigOperators

namespace Coelestis.ParticlePhysics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A commutator's diagonal sums over a region only through the boundary. -/
theorem chiral_commutator_region_flux (X Y : Matrix ι ι ℂ) (s : Finset ι) :
    (∑ i ∈ s, (X * Y - Y * X) i i) =
      ∑ i ∈ s, ∑ j ∈ sᶜ, (X i j * Y j i - X j i * Y i j) := by
  sorry

/-- The local regulated chiral insertion is half the divergence of a finite
matrix current built from the Dirac matrix and its heat regulator. -/
theorem chiral_heat_region_flux (Γ D : Matrix ι ι ℂ)
    (hGrade : Γ * D = -(D * Γ)) (t : ℝ) (s : Finset ι) :
    let H := exp ((-t) • D ^ 2)
    let X := Γ * D * H
    2 * (∑ i ∈ s, (Γ * D ^ 2 * H) i i) =
      ∑ i ∈ s, ∑ j ∈ sᶜ, (X i j * D j i - X j i * D i j) := by
  sorry

end Coelestis.ParticlePhysics
