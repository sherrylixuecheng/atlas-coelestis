import CoelestisStatements.Plasma.WoltjerHelicalModes
import CoelestisStatements.Plasma.WoltjerPeriodicHelicity

/-!
# Parseval and magnetic helicity for real Fourier polynomials (PL-92)

Real sine and cosine modes are indexed by distinct nonzero integer
frequencies with at most one member of each ±frequency pair. The basic
periodic integral annihilates all nonconstant trigonometric characters.
Product-to-sum identities then give the factor 1/2 for the real
coefficient pairing on a unit period cell. Inserting the Coulomb-gauge
potential transfers the finite modal helicity bound to the spatial
integral of the synthesized fields. Infinite Fourier completeness and
nonperiodic domains require separate analysis.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped BigOperators

namespace Coelestis.Plasma

/-- Bilinear Parseval identity for finite real Fourier polynomials
having no zero frequency, repetitions, or opposite frequencies. -/
theorem woltjer_torus_polynomial_parseval {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (B D : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    let k := fun j => woltjerWaveVector (m j)
    torusIntegral (fun x => woltjerSynthesis k B x ⬝ᵥ woltjerSynthesis k D x) =
      (∑ j, woltjerModeInner (B j) (D j)) / 2 := by
  sorry

/-- The absolute unit-cell magnetic helicity of a transverse finite
Fourier polynomial is bounded by its integrated squared field divided by 2π. -/
theorem woltjer_torus_polynomial_helicity_bound {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (ha : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).1 = 0)
    (hb : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).2 = 0) :
    let k := fun j => woltjerWaveVector (m j)
    let Afield := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
    let Bfield := woltjerSynthesis k B
    |torusIntegral (fun x => Afield x ⬝ᵥ Bfield x)| ≤
      torusIntegral (fun x => Bfield x ⬝ᵥ Bfield x) / (2 * Real.pi) := by
  sorry

end Coelestis.Plasma
