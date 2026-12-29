import CoelestisStatements.Plasma.WoltjerTorusParseval

/-!
# Fixed-helicity minima among finite real unit-torus Fourier polynomials (PL-94)

The first lattice frequency supports both signed curl eigenmodes. Scaling
the amplitude realizes each signed helicity level and attains the universal
squared-field lower bound for finite transverse Fourier polynomials with
distinct nonzero frequencies and at most one representative per opposite
pair. The unit cube uses the periodic inverse-curl potential. Infinite
Fourier completeness and bounded-domain boundary conditions require
separate analysis.
-/

set_option autoImplicit false
open Matrix

namespace Coelestis.Plasma

/-- At any prescribed signed helicity, a first-frequency transverse field
attains squared-field integral (2π |H|) and is a signed curl eigenfield. -/
theorem woltjer_torus_first_mode_prescribed_helicity (H : ℝ) :
    let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
    let k := fun j => woltjerWaveVector (m j)
    ∃ B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ),
      let F := woltjerSynthesis k B
      let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
      (∀ j, k j ⬝ᵥ (B j).1 = 0 ∧ k j ⬝ᵥ (B j).2 = 0) ∧
      torusIntegral (fun x => A x ⬝ᵥ F x) = H ∧
      torusIntegral (fun x => F x ⬝ᵥ F x) = (2 * Real.pi) * |H| ∧
      ∀ x, woltjerCurl F x = (if H < 0 then -(2 * Real.pi) else 2 * Real.pi) • F x := by
  sorry

/-- Every admissible finite transverse competitor at helicity H has
squared-field integral at least (2π |H|). -/
theorem woltjer_torus_polynomial_fixed_helicity_minimum {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (ha : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).1 = 0)
    (hb : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).2 = 0)
    (H : ℝ) :
    let k := fun j => woltjerWaveVector (m j)
    let F := woltjerSynthesis k B
    let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
    torusIntegral (fun x => A x ⬝ᵥ F x) = H →
      (2 * Real.pi) * |H| ≤ torusIntegral (fun x => F x ⬝ᵥ F x) := by
  sorry

end Coelestis.Plasma
