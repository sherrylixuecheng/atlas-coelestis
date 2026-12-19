import Mathlib

/-!
# Affine Gaussian-strand simple shear (PS-25)

The shear maps the strand coordinates (x,y,z) to (x+γy,y,z), preserving volume.
Only the change of the squared x-coordinate contributes to the affine Gaussian
energy. A supplied reference ensemble has zero weighted xy moment and weighted
y-square moment b²/3. The resulting free-energy density change is νθγ²/2,
where ν is strand density and θ=kBT. No phantom-junction correction is derived.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.SoftMatter

/-- The affine strand free-energy density change under simple shear. -/
noncomputable def affineRubberShearEnergy {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (ν θ b2 γ : ℝ) : ℝ :=
  (3 * ν * θ / (2 * b2)) * ∑ i, w i * ((x i + γ * y i) ^ 2 - x i ^ 2)

/-- The affine modulus is νθ for the specified reference second moments. -/
theorem affineRubberShearEnergy_eq {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (ν θ b2 γ : ℝ) (hb : 0 < b2)
    (hCross : ∑ i, w i * x i * y i = 0)
    (hSecond : ∑ i, w i * y i ^ 2 = b2 / 3) :
    affineRubberShearEnergy w x y ν θ b2 γ = (ν * θ / 2) * γ ^ 2 := by
  have hExpand :
      (∑ i, w i * ((x i + γ * y i) ^ 2 - x i ^ 2)) =
        (2 * γ) * (∑ i, w i * x i * y i) + γ ^ 2 * (∑ i, w i * y i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [affineRubberShearEnergy, hExpand, hCross, hSecond]
  field_simp [hb.ne'] <;> ring

end Coelestis.SoftMatter
