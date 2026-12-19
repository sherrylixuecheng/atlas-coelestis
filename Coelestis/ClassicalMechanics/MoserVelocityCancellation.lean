import Coelestis.ClassicalMechanics.MoserRadialPrimitive

/-!
# CM-25 · The Moser velocity equation and coordinate cancellation

For a nondegenerate alternating matrix Ω representing a closed two-form,
solve the contraction equation ι_X Ω = −α by matrix inversion. When
dα is the variation of Ω, differentiate the contraction equation along
coordinate lines and use closedness to obtain the cancellation of the
variation and Lie derivative. The result supplies the pointwise
transport equation for the Moser construction. Regularity of the
inverted velocity and existence of its local flow remain separate.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter
open scoped Matrix Topology

/-- A row vector obtained by solving the contraction equation at a point. -/
noncomputable def moserVelocity {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) : Fin n → ℝ :=
  (-α) ᵥ* Ω⁻¹

/-- Nonsingularity makes the inverse velocity solve the prescribed contraction. -/
theorem moser_velocity_contraction {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → ℝ) (hΩ : IsUnit Ω.det) :
    moserVelocity Ω α ᵥ* Ω = -α := by
  rw [moserVelocity, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hΩ, Matrix.vecMul_one]

/-- Closedness turns the differentiated contraction equation into Moser transport. -/
theorem moser_velocity_coordinate_cancellation {n : ℕ}
    (Ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (α : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) (D : Fin n → Fin n → Fin n → ℝ)
    (A variation : Matrix (Fin n) (Fin n) ℝ)
    (hAlt : ∀ k j, Ω x k j = -Ω x j k)
    (hClosed : ∀ k i j, D k j i - D k i j = D i j k)
    (hInv : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ),
      IsUnit (Ω (fun l => x l + s * moserCoordinateVector i l)).det)
    (hSpatial : ∀ i k j, HasDerivAt
      (fun s => Ω (fun l => x l + s * moserCoordinateVector i l) k j) (D k j i) 0)
    (hVelocity : ∀ i k, HasDerivAt
      (fun s => moserVelocity (Ω (fun l => x l + s * moserCoordinateVector i l))
        (α (fun l => x l + s * moserCoordinateVector i l)) k) (A k i) 0)
    (hVariation : ∀ i j,
      deriv (fun s => α (fun l => x l + s * moserCoordinateVector i l) j) 0 -
        deriv (fun s => α (fun l => x l + s * moserCoordinateVector j l) i) 0 =
        variation i j) :
    variation + Matrix.of (fun i j => ∑ k, moserVelocity (Ω x) (α x) k * D i j k) +
      Aᵀ * Ω x + Ω x * A = 0 := by
  let X := moserVelocity (Ω x) (α x)
  have hDeriv (i j : Fin n) :
      deriv (fun s => α (fun l => x l + s * moserCoordinateVector i l) j) 0 =
        -(∑ k, (A k i * Ω x k j + X k * D k j i)) := by
    let path (s : ℝ) (l : Fin n) := x l + s * moserCoordinateVector i l
    have hProd (k : Fin n) : HasDerivAt
        (fun s => moserVelocity (Ω (path s)) (α (path s)) k * Ω (path s) k j)
        (A k i * Ω x k j + X k * D k j i) 0 := by
      simpa only [path, X, zero_mul, add_zero] using (hVelocity i k).fun_mul (hSpatial i k j)
    have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hProd k)
    have hContract : (fun s => α (path s) j) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => -(∑ k, moserVelocity (Ω (path s)) (α (path s)) k * Ω (path s) k j)) := by
      filter_upwards [hInv i] with s hs
      have hAt :
          (∑ k, moserVelocity (Ω (path s)) (α (path s)) k * Ω (path s) k j) =
            -α (path s) j := by
        simpa [Matrix.vecMul, dotProduct] using
          congrFun (moser_velocity_contraction (Ω (path s)) (α (path s)) hs) j
      rw [hAt, neg_neg]
    exact (hSum.neg.congr_of_eventuallyEq hContract).deriv
  ext i j
  have hVariation' := hVariation i j
  rw [hDeriv i j, hDeriv j i] at hVariation'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  change variation i j + (∑ k, X k * D i j k) +
    (∑ k, A k i * Ω x k j) + (∑ k, Ω x i k * A k j) = 0
  rw [← hVariation', Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hClosedSum :
      (∑ k, X k * D k j i) - (∑ k, X k * D k i j) = ∑ k, X k * D i j k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_sub, hClosed]
  have hAltSum : (∑ k, Ω x i k * A k j) = -(∑ k, A k j * Ω x k i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hAlt i k]
    ring
  rw [hAltSum]
  linarith

end Coelestis.ClassicalMechanics
