import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Kirkwood multipole solvation in a spherical cavity (IM-08)

Use units with `4π ε₀ = 1`. The cavity radius is `a > 0`, with vacuum inside and a homogeneous
linear dielectric of relative permittivity `ε > 0` outside. Work in the separated spherical
multipole ansatz. At each degree `l`, the source and exterior radial factors are multiples of
`(r/a)^(-l-1)`, while the regular interior response is a multiple of `(r/a)^l`. Coefficients
of these factors are amplitudes at the interface. The normal direction for both derivatives is
increasing `r`. Continuity of potential and normal displacement uniquely determines the
response and exterior amplitudes for each mode.

For a finite set of real multipole modes, the source amplitude at the interface is
`Mᵢ/a^(lᵢ+1)`. Use moment normalization in which the linear-response charging energy is
half the pairing of `Mᵢ` with the coefficient of the unscaled regular mode `r^lᵢ`.
Differentiate the radial powers at the interface, eliminate the exterior amplitude from
the two matching equations, then substitute the resulting response in the pairing.

Scope: the separated radial profiles and normalized real moments are supplied. The construction
of the spherical-harmonic expansion from a Coulomb source, completeness of the ansatz, uniqueness
for the full transmission PDE and convergence of the infinite energy series are outside scope.
-/

open scoped BigOperators

namespace Coelestis.Intermolecular

/-- Interior radial mode: the decaying source term plus the regular reaction term. -/
noncomputable def kirkwoodInteriorRadial (l : ℕ) (a source response r : ℝ) : ℝ :=
  source * (r / a) ^ (-(l : ℤ) - 1) + response * (r / a) ^ (l : ℤ)

/-- Exterior radial mode: the decaying radial factor times its boundary amplitude. -/
noncomputable def kirkwoodExteriorRadial (l : ℕ) (a exterior r : ℝ) : ℝ :=
  exterior * (r / a) ^ (-(l : ℤ) - 1)

/-- Screening factor for a multipole of degree `l`. -/
noncomputable def kirkwoodScreening (l : ℕ) (ε : ℝ) : ℝ :=
  ((l : ℝ) + 1) * (ε - 1) / (((l : ℝ) + 1) * ε + l)

/-- The two dielectric interface conditions for a separated multipole mode. -/
def KirkwoodMatches (l : ℕ) (a ε source response exterior : ℝ) : Prop :=
  kirkwoodInteriorRadial l a source response a = kirkwoodExteriorRadial l a exterior a ∧
    deriv (kirkwoodInteriorRadial l a source response) a =
      ε * deriv (kirkwoodExteriorRadial l a exterior) a

private theorem kirkwood_radial_derivative (k : ℤ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun r : ℝ => (r / a) ^ k) ((k : ℝ) / a) a := by
  have hratio : a / a ≠ 0 := by simp [ha]
  have hpower := hasDerivAt_zpow k (a / a) (Or.inl hratio)
  have hlinear := (hasDerivAt_id a).div_const a
  have hcomp := hpower.scomp a (h := fun r : ℝ => r / a) hlinear
  simpa [Function.comp_def, div_self ha, div_eq_mul_inv, smul_eq_mul, mul_comm] using hcomp

/-- At a spherical dielectric interface, matching holds if and only if both boundary
amplitudes take their Kirkwood values. -/
theorem kirkwood_matching_iff (l : ℕ) (source response exterior : ℝ) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    KirkwoodMatches l a ε source response exterior ↔
      response = -(kirkwoodScreening l ε * source) ∧
      exterior = source + response := by
  have hneg := kirkwood_radial_derivative (-(l : ℤ) - 1) ha.ne'
  have hpos := kirkwood_radial_derivative (l : ℤ) ha.ne'
  have hinner := (hneg.const_mul source).add (hpos.const_mul response)
  have houter := hneg.const_mul exterior
  unfold KirkwoodMatches
  rw [show deriv (kirkwoodInteriorRadial l a source response) a = _ from hinner.deriv,
    show deriv (kirkwoodExteriorRadial l a exterior) a = _ from houter.deriv]
  simp only [kirkwoodInteriorRadial, kirkwoodExteriorRadial, div_self ha.ne', one_zpow,
    mul_one, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
  have hden : 0 < ((l : ℝ) + 1) * ε + l := by positivity
  constructor
  · rintro ⟨hcont, hflux⟩
    refine ⟨?_, hcont.symm⟩
    rw [← hcont] at hflux
    field_simp [ha.ne'] at hflux
    rw [kirkwoodScreening, ← neg_mul, ← neg_div, div_mul_eq_mul_div, eq_div_iff hden.ne']
    linear_combination hflux
  · rintro ⟨hresponse, hexterior⟩
    refine ⟨hexterior.symm, ?_⟩
    rw [hexterior, hresponse, kirkwoodScreening]
    field_simp [ha.ne', hden.ne']
    ring

/-- The half-pairing of real moments with the regular reaction coefficients is the finite
Kirkwood solvation energy. The index set can include several modes of the same degree. -/
theorem kirkwood_energy_eq {ι : Type*} (modes : Finset ι) (degree : ι → ℕ)
    (moment response exterior : ι → ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hmatch : ∀ i ∈ modes,
      KirkwoodMatches (degree i) a ε (moment i / a ^ (degree i + 1))
        (response i) (exterior i)) :
    (1 / 2 : ℝ) * ∑ i ∈ modes, moment i * (response i / a ^ degree i) =
      -(1 / 2 : ℝ) * ∑ i ∈ modes, kirkwoodScreening (degree i) ε *
        moment i ^ 2 / a ^ (2 * degree i + 1) := by
  rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [((kirkwood_matching_iff _ _ _ _ ha hε).mp (hmatch i hi)).1]
  rw [show 2 * degree i + 1 = (degree i + 1) + degree i by omega, pow_add]
  ring

end Coelestis.Intermolecular
