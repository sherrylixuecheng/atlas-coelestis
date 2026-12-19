import Mathlib

/-!
# CM-25 · A primitive for a closed two-form on Euclidean space

The radial homotopy of ℝⁿ gives αⱼ(x) = ∫₀¹ t Σᵢ xᵢ ωᵢⱼ(tx) dt.
Differentiate under the compact parameter integral. Alternation and
closedness combine the antisymmetric derivative of α into the derivative
of t²ωₖⱼ(tx), so dα = ω. The data are a C¹ two-form in coordinates,
expressed by its continuous partials and the line differentiation rule.
This constructs the primitive used in Moser's argument. The local
time-dependent flow and the resulting manifold Darboux chart are separate.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Filter Set MeasureTheory
open scoped Topology

/-- A coordinate vector in ℝⁿ. -/
def moserCoordinateVector {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  fun i => if i = k then 1 else 0

/-- Integration of contraction with the radial vector along dilations. -/
noncomputable def moserRadialPrimitive {n : ℕ}
    (ω : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * ∑ i, x i * ω (fun k => t * x k) i j

/-- Exterior differentiation of the radial primitive recovers the closed form. -/
theorem moser_radial_primitive_exterior {n : ℕ}
    (ω : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (D : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (hc : ∀ i j, Continuous (fun p => ω p i j))
    (hDc : ∀ i j k, Continuous (fun p => D p i j k))
    (hω : ∀ (x v : Fin n → ℝ) (i j : Fin n) (a : ℝ),
      HasDerivAt (fun s : ℝ => ω (fun k => x k + s * v k) i j)
        (∑ k, v k * D (fun l => x l + a * v l) i j k) a)
    (hAlt : ∀ p i j, ω p i j = -ω p j i)
    (hClosed : ∀ p i j k, D p i j k - D p i k j = D p k j i)
    (x : Fin n → ℝ) (k j : Fin n) :
    deriv (fun s : ℝ => moserRadialPrimitive ω (fun i => x i + s * moserCoordinateVector k i) j) 0 -
      deriv (fun s : ℝ => moserRadialPrimitive ω (fun i => x i + s * moserCoordinateVector j i) k) 0 =
      ω x k j := by
  sorry

end Coelestis.ClassicalMechanics
