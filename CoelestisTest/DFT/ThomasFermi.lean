import Coelestis.DFT.ThomasFermi

/-!
# Checks for atomic Thomas–Fermi scaling (DF-01)

The empty atom is admissible with zero energy, and the three scaling theorems are applied
to it with dilation factor `a = 2`. A dilation by two multiplies the density at the origin
by 64 and the admissible mass by 8.

Gap: the witness density is zero; no nonzero admissible density (with integrable Coulomb
attraction and repulsion) is constructed here. For the ground-energy scaling, nonemptiness
is discharged by the empty atom, while `BddBelow` of the energy values stays a hypothesis.
-/

namespace CoelestisTest.DFT

open Coelestis.DFT MeasureTheory

private theorem zero_admissible : tfAdmissible 0 (fun _ => 0) := by
  have hRepulsion : tfRepulsionIntegrand (fun _ => 0) = fun _ => 0 := by
    funext xy
    simp [tfRepulsionIntegrand]
  simp [tfAdmissible, hRepulsion, Real.zero_rpow (show (5 / 3 : ℝ) ≠ 0 by norm_num)]

/-- Known answer: the empty atom has zero energy at every nuclear charge. -/
example (Z : ℝ) : tfAtomicEnergy Z (fun _ => 0) = 0 := by
  simp [tfAtomicEnergy, tfRepulsionIntegrand, Real.zero_rpow
    (show (5 / 3 : ℝ) ≠ 0 by norm_num)]

/-- Known answer: the dilation by two multiplies the value at the origin by `2⁶ = 64`. -/
example (ρ : TFSpace → ℝ) :
    tfScaleDensity 2 ρ 0 = 64 * ρ 0 := by
  norm_num [tfScaleDensity]

/-- Known answer: the Coulomb kernel at the singular point takes the value `0⁻¹ = 0`. -/
example : tfCoulomb 0 = 0 := by
  simp [tfCoulomb]

/-- `tfAdmissible_scale` on the empty atom with `a = 2`. -/
example : tfAdmissible (2 ^ 3 * 0) (tfScaleDensity 2 (fun _ => 0)) :=
  tfAdmissible_scale (by norm_num) zero_admissible

/-- `tfAdmissible_scale` for an arbitrary admissible density, `a = 2`. -/
example {N : ℝ} {ρ : TFSpace → ℝ} (hρ : tfAdmissible N ρ) :
    tfAdmissible (8 * N) (tfScaleDensity 2 ρ) := by
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    tfAdmissible_scale (show (0 : ℝ) < 2 by norm_num) hρ

/-- `tfAtomicEnergy_scale` on the empty atom with `a = 2`. -/
example (Z : ℝ) :
    tfAtomicEnergy (2 ^ 3 * Z) (tfScaleDensity 2 (fun _ => 0)) =
      2 ^ 7 * tfAtomicEnergy Z (fun _ => 0) :=
  tfAtomicEnergy_scale (by norm_num) zero_admissible

/-- `tfAtomicGroundEnergy_scale` at `N = 0`, `a = 2`: nonemptiness from the empty atom;
the lower bound stays abstract. -/
example (Z : ℝ) (hBounded : BddBelow (tfAtomicEnergyValues Z 0)) :
    tfAtomicGroundEnergy (2 ^ 3 * Z) (2 ^ 3 * 0) = 2 ^ 7 * tfAtomicGroundEnergy Z 0 :=
  tfAtomicGroundEnergy_scale (by norm_num) ⟨_, _, zero_admissible, rfl⟩ hBounded

end CoelestisTest.DFT
