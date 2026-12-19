import Mathlib

/-!
# Ideal-MHD force energy of a uniform plane-wave mode (PL-10)

In a uniform static background with magnetic field B and nonnegative
adiabatic pressure modulus P, take a real displacement amplitude ξ in a
Fourier mode k. The perturbed magnetic amplitude is
b = (B·k) ξ − (k·ξ) B. Using the magnetic and pressure forces of the
uniform linearization, the mass-independent stiffness energy is
|b|²/μ + P(k·ξ)². For a transverse wave the magnetic part is precisely
(B·k)²|ξ|²/μ. Inhomogeneous equilibrium, boundary terms and force
operators on function spaces are outside this plane-wave result.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix
open scoped BigOperators Matrix

/-- Magnetic perturbation amplitude obtained from the linearized induction law. -/
noncomputable def uniformMHDModeMagnetic (B k ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  dotProduct B k • ξ - dotProduct k ξ • B

/-- Stiffness symbol: the negative of the plane-wave magnetic and pressure forces. -/
noncomputable def uniformMHDModeStiffness (μ P : ℝ) (B k ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  μ⁻¹ • ((k ⨯₃ uniformMHDModeMagnetic B k ξ) ⨯₃ B) + (P * dotProduct k ξ) • k

/-- The uniform-MHD Fourier stiffness has a positive-square energy decomposition. -/
theorem uniform_mhd_mode_energy (μ P : ℝ) (B k ξ : Fin 3 → ℝ) :
    dotProduct ξ (uniformMHDModeStiffness μ P B k ξ) =
      μ⁻¹ * dotProduct (uniformMHDModeMagnetic B k ξ) (uniformMHDModeMagnetic B k ξ) +
        P * dotProduct k ξ ^ 2 := by
  simp only [uniformMHDModeStiffness, uniformMHDModeMagnetic, dotProduct,
    cross_apply, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- A positive permeability and nonnegative pressure modulus give nonnegative mode energy. -/
theorem uniform_mhd_mode_nonnegative (μ P : ℝ) (hμ : 0 < μ) (hP : 0 ≤ P)
    (B k ξ : Fin 3 → ℝ) : 0 ≤ dotProduct ξ (uniformMHDModeStiffness μ P B k ξ) := by
  rw [uniform_mhd_mode_energy]
  apply add_nonneg _ (mul_nonneg hP (sq_nonneg _))
  apply mul_nonneg (inv_nonneg.mpr hμ.le)
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)

/-- The transverse stiffness is exactly the squared field-parallel wavenumber over permeability. -/
theorem uniform_mhd_transverse_mode_energy (μ P : ℝ) (B k ξ : Fin 3 → ℝ)
    (hTransverse : dotProduct k ξ = 0) :
    dotProduct ξ (uniformMHDModeStiffness μ P B k ξ) =
      (dotProduct B k ^ 2 / μ) * dotProduct ξ ξ := by
  rw [uniform_mhd_mode_energy]
  simp only [uniformMHDModeMagnetic, hTransverse, zero_smul, sub_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero]
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end Coelestis.Plasma
