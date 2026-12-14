import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axial multipole expansion of the electrostatic interaction energy (IM-01)

Two finite point-charge distributions lie on the same oriented line, with origins at
coordinates 0 and `R`. Their local offsets are `x` and `y`, respectively. Assume
`R > 0` and `|x i - y j| < R` for all pairs, as holds when the two support radii sum
to less than `R`. The pair distances are therefore `R + y j - x i > 0`. The
Coulomb prefactor is set to one.

Expanding each pair's reciprocal distance as a geometric series and applying the
binomial theorem at each order factors the coefficient into products of moments
about the two origins. The second-moment coefficient includes both charge–quadrupole
terms and the axial dipole–dipole term. The general three-dimensional angular
expansion and continuum charge densities are outside this finite axial setting.
-/

namespace Coelestis.Intermolecular

open Finset

/-- The rank-`n` axial moment of a finite point-charge distribution. -/
noncomputable def axialMoment {ι : Type*} [Fintype ι] (q x : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, q i * x i ^ n

/-- The coefficient of `R ^ (-(n + 1))` in the axial interaction energy. The
second distribution's offsets are negated because pair distances are `R + y - x`. -/
noncomputable def axialMultipoleCoeff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (qA x : ι → ℝ) (qB y : κ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (n.choose k : ℝ) * axialMoment qA x k * axialMoment qB (fun j ↦ -y j) (n - k)

/-- Coulomb interaction energy of the two finite distributions, with unit prefactor. -/
noncomputable def axialCoulombEnergy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (qA x : ι → ℝ) (qB y : κ → ℝ) (R : ℝ) : ℝ :=
  ∑ i, ∑ j, qA i * qB j / |R + y j - x i|

/-- The inverse-distance expansion converges to the Coulomb interaction energy. -/
theorem axialCoulombEnergy_hasSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (qA x : ι → ℝ) (qB y : κ → ℝ) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i j, |x i - y j| < R) :
    HasSum (fun n : ℕ ↦ axialMultipoleCoeff qA x qB y n / R ^ (n + 1))
      (axialCoulombEnergy qA x qB y R) := by
  sorry

/-- At order `R⁻³`, the dipole–dipole coefficient is `-2 pA pB`, accompanied by
the two charge–quadrupole coefficients. -/
theorem axialMultipoleCoeff_two {ι κ : Type*} [Fintype ι] [Fintype κ]
    (qA x : ι → ℝ) (qB y : κ → ℝ) :
    axialMultipoleCoeff qA x qB y 2 =
      axialMoment qA x 2 * axialMoment qB y 0
      - 2 * axialMoment qA x 1 * axialMoment qB y 1
      + axialMoment qA x 0 * axialMoment qB y 2 := by
  sorry

end Coelestis.Intermolecular
