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
  classical
  let flux : ι → ι → ℂ := fun i j => X i j * Y j i - X j i * Y i j
  have hInside : (∑ i ∈ s, ∑ j ∈ s, flux i j) = 0 := by
    simp only [flux, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Finset.sum_comm
  have hAll : ∀ i, (X * Y - Y * X) i i = ∑ j, flux i j := by
    intro i
    simp only [Matrix.sub_apply, Matrix.mul_apply, flux, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hAll]
  have hSplit (i : ι) : (∑ j, flux i j) =
      (∑ j ∈ s, flux i j) + ∑ j ∈ sᶜ, flux i j :=
    (Finset.sum_add_sum_compl s (flux i)).symm
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib, hInside, zero_add]

/-- The local regulated chiral insertion is half the divergence of a finite
matrix current built from the Dirac matrix and its heat regulator. -/
theorem chiral_heat_region_flux (Γ D : Matrix ι ι ℂ)
    (hGrade : Γ * D = -(D * Γ)) (t : ℝ) (s : Finset ι) :
    let H := exp ((-t) • D ^ 2)
    let X := Γ * D * H
    2 * (∑ i ∈ s, (Γ * D ^ 2 * H) i i) =
      ∑ i ∈ s, ∑ j ∈ sᶜ, (X i j * D j i - X j i * D i j) := by
  dsimp only
  let H := exp ((-t) • D ^ 2)
  change 2 * (∑ i ∈ s, (Γ * D ^ 2 * H) i i) =
    ∑ i ∈ s, ∑ j ∈ sᶜ, ((Γ * D * H) i j * D j i - (Γ * D * H) j i * D i j)
  have hComm : Commute D H :=
    (((Commute.refl D).pow_right 2).smul_right (-t)).exp_right
  have hPos : Γ * D * H * D = Γ * D ^ 2 * H := by
    simpa only [mul_assoc, pow_two] using
      congrArg (fun z => Γ * (D * z)) hComm.eq.symm
  have hNeg : D * (Γ * D * H) = -(Γ * D ^ 2 * H) := by
    have h : D * Γ = -(Γ * D) := by rw [hGrade, neg_neg]
    rw [← mul_assoc D (Γ * D) H, ← mul_assoc D Γ D, h]
    simp [neg_mul, pow_two, mul_assoc]
  rw [← chiral_commutator_region_flux (Γ * D * H) D s, hPos, hNeg]
  simp only [sub_neg_eq_add, Matrix.add_apply, Finset.sum_add_distrib, two_mul]

end Coelestis.ParticlePhysics
