import Mathlib

/-!
# PL-12 · Coulomb-gauge inverse curl for trigonometric modes

A nonzero wavevector k and real cosine and sine amplitudes a and b
represent a divergence-free mode when both amplitudes are transverse.
Curl has coefficient pair (k × b, −k × a). Applying the same operation
and dividing by k ⋅ k constructs a transverse vector potential. The
construction acts independently on each mode of a finite Fourier polynomial.
The mean mode is excluded. Boundary problems and infinite-series
convergence require separate analysis.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix

/-- Curl symbol on the real cosine-sine coefficient pair. -/
def woltjerModeCurl (k : Fin 3 → ℝ) (B : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (k ⨯₃ B.2, -(k ⨯₃ B.1))

/-- Coulomb-gauge potential symbol on a nonzero mode. -/
noncomputable def woltjerModePotential (k : Fin 3 → ℝ) (B : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  ((k ⬝ᵥ k)⁻¹ • (k ⨯₃ B.2), -((k ⬝ᵥ k)⁻¹ • (k ⨯₃ B.1)))

/-- Modewise inverse curl exists and obeys Coulomb gauge. -/
theorem woltjer_mode_coulomb_inverse (k a b : Fin 3 → ℝ)
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ a = 0) (hb : k ⬝ᵥ b = 0) :
    woltjerModeCurl k (woltjerModePotential k (a, b)) = (a, b) ∧
      k ⬝ᵥ (woltjerModePotential k (a, b)).1 = 0 ∧
      k ⬝ᵥ (woltjerModePotential k (a, b)).2 = 0 := by
  sorry

end Coelestis.Plasma
