import CoelestisStatements.GeneralRelativity.QuadrupoleRadiation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# GR-09 · Compact-source stress and quadrupole moments

Use flat Cartesian coordinates with light speed one, smooth energy density,
momentum density and symmetric spatial stress, and one compact spatial set
outside which the source vanishes at all times. The two local stress-energy
continuity equations imply that the first energy quadrupole derivative is
the symmetric first momentum moment and that the second is twice the spatial
stress integral. Compact support controls the spatial integration by parts
and both differentiated integrals.

This identifies the TT projection of the leading, common-retarded-time stress
source with the second-derivative quadrupole expression. The approximation
that replaces the full retarded kernel by that leading source expression,
and the wave energy flux law, remain inputs to the wave-zone model.
See David Tong, *General Relativity*, §5.3.1, (5.245)–(5.246).
Catalogue id: GR-09.
-/

set_option autoImplicit false

open MeasureTheory Matrix
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Cartesian partial derivative in the `k`-th spatial direction. -/
noncomputable def quadrupoleSpatialDerivative (k : Fin 3) (f : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

/-- The actual second spatial moment of flat-coordinate energy density. -/
noncomputable def quadrupoleEnergyMoment (ρ : ℝ → (Fin 3 → ℝ) → ℝ)
    (i j : Fin 3) (t : ℝ) : ℝ :=
  ∫ x, (x i * x j) * ρ t x

/-- The conservation-law derivatives of the compact-source energy quadrupole. -/
theorem quadrupole_stress_moment_derivatives
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (J : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (S : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (hρ : ContDiff ℝ ∞ (Function.uncurry ρ))
    (hJ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (J i)))
    (hS : ∀ i j, ContDiff ℝ ∞ (Function.uncurry (S i j)))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hρK : ∀ t x, x ∉ K → ρ t x = 0)
    (hJK : ∀ i t x, x ∉ K → J i t x = 0)
    (hSK : ∀ i j t x, x ∉ K → S i j t x = 0)
    (hSymm : ∀ i j t x, S i j t x = S j i t x)
    (hEnergy : ∀ t x, deriv (fun s => ρ s x) t +
      ∑ k, quadrupoleSpatialDerivative k (J k t) x = 0)
    (hMomentum : ∀ i t x, deriv (fun s => J i s x) t +
      ∑ k, quadrupoleSpatialDerivative k (S k i t) x = 0)
    (i j : Fin 3) (t : ℝ) :
    HasDerivAt (quadrupoleEnergyMoment ρ i j)
      (∫ x, x j * J i t x + x i * J j t x) t ∧
    HasDerivAt (deriv (quadrupoleEnergyMoment ρ i j))
      (2 * ∫ x, S i j t x) t := by
  sorry

/-- The leading TT stress-source expression at one retarded time equals the
TT projection of the actual energy-quadrupole second derivative. In the
physical interpretation `r > 0` is the observation radius. -/
theorem quadrupole_tt_stress_eq_moment
    (ρ : ℝ → (Fin 3 → ℝ) → ℝ) (J : Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (S : Fin 3 → Fin 3 → ℝ → (Fin 3 → ℝ) → ℝ)
    (hρ : ContDiff ℝ ∞ (Function.uncurry ρ))
    (hJ : ∀ i, ContDiff ℝ ∞ (Function.uncurry (J i)))
    (hS : ∀ i j, ContDiff ℝ ∞ (Function.uncurry (S i j)))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hρK : ∀ t x, x ∉ K → ρ t x = 0)
    (hJK : ∀ i t x, x ∉ K → J i t x = 0)
    (hSK : ∀ i j t x, x ∉ K → S i j t x = 0)
    (hSymm : ∀ i j t x, S i j t x = S j i t x)
    (hEnergy : ∀ t x, deriv (fun s => ρ s x) t +
      ∑ k, quadrupoleSpatialDerivative k (J k t) x = 0)
    (hMomentum : ∀ i t x, deriv (fun s => J i s x) t +
      ∑ k, quadrupoleSpatialDerivative k (S k i t) x = 0)
    (G r t : ℝ) (n : QuadrupoleDirection) :
    (4 * G / r) • quadrupoleTT n (fun i j => ∫ x, S i j (t - r) x) =
      (2 * G / r) • quadrupoleTT n
        (fun i j => deriv (deriv (quadrupoleEnergyMoment ρ i j)) (t - r)) := by
  sorry

end Coelestis.GeneralRelativity
