import CoelestisStatements.Plasma.WoltjerPeriodicModeInverse

/-!
# PL-12 · Periodic vector potential of a transverse Fourier polynomial

On the flat unit three-torus, a finite real Fourier expansion with nonzero
integer frequencies and transverse cosine and sine coefficients has a
periodic Coulomb-gauge potential. Coordinate derivatives of the synthesized
field identify its divergence and curl with finite sums of their symbols.
The construction excludes the constant mode. Infinite Fourier series and
boundary conditions on bounded physical domains remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix
open scoped BigOperators

/-- Finite real Fourier synthesis, with wavevectors measured in radians. -/
noncomputable def woltjerSynthesis {ι : Type*} [Fintype ι]
    (k : ι → Fin 3 → ℝ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ n, ((B n).1 i * Real.cos (k n ⬝ᵥ x) + (B n).2 i * Real.sin (k n ⬝ᵥ x))

/-- Partial derivative obtained by moving along the corresponding coordinate line. -/
noncomputable def woltjerPartial (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (j i : Fin 3) : ℝ :=
  deriv (fun t : ℝ => A (x + Pi.single j t) i) 0

/-- Curl of a vector field in the flat Cartesian chart of the torus. -/
noncomputable def woltjerCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![woltjerPartial A x 1 2 - woltjerPartial A x 2 1,
    woltjerPartial A x 2 0 - woltjerPartial A x 0 2,
    woltjerPartial A x 0 1 - woltjerPartial A x 1 0]

/-- Divergence in the flat Cartesian chart. -/
noncomputable def woltjerDivergence (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, woltjerPartial A x j j

/-- Convert integer lattice frequencies to the wavevectors of the unit torus. -/
noncomputable def woltjerWaveVector (m : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  (m j : ℝ) * (2 * Real.pi)

/-- The explicit Fourier-polynomial potential is periodic, has curl B and is divergence-free. -/
theorem woltjer_torus_polynomial_potential {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hNonzero : ∀ n, woltjerWaveVector (m n) ⬝ᵥ woltjerWaveVector (m n) ≠ 0)
    (hCos : ∀ n, woltjerWaveVector (m n) ⬝ᵥ (B n).1 = 0)
    (hSin : ∀ n, woltjerWaveVector (m n) ⬝ᵥ (B n).2 = 0) :
    let k := fun n => woltjerWaveVector (m n)
    let A := woltjerSynthesis k (fun n => woltjerModePotential (k n) (B n))
    (∀ x j, A (x + Pi.single j 1) = A x) ∧
      (∀ x, woltjerCurl A x = woltjerSynthesis k B x) ∧
      (∀ x, woltjerDivergence A x = 0) := by
  sorry

end Coelestis.Plasma
