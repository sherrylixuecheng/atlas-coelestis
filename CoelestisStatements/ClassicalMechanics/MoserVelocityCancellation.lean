import CoelestisStatements.ClassicalMechanics.MoserRadialPrimitive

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
  sorry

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
  sorry

end Coelestis.ClassicalMechanics
