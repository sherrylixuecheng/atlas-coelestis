import Coelestis.Plasma.UniformMHDForceEnergy

/-!
# PL-10 · Alfvén and magnetosonic blocks of the uniform force operator

Align the third coordinate with the wavevector and place the equilibrium
magnetic field in the first–third plane. The second component decouples
as the shear Alfvén mode. The remaining compressive block includes the
adiabatic pressure modulus and gives the slow/fast magnetosonic dispersion
polynomial. The spectral parameter is mass density times squared frequency.
This uses a uniform, static equilibrium and a single spatial Fourier mode.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Matrix
open scoped BigOperators Matrix

/-- In wavevector-aligned coordinates, the force symbol splits into a
scalar shear block and a symmetric two-component compressive block. -/
theorem mhd_magnetosonic_stiffness_block (μ P Bperp Bparallel k x y z : ℝ) :
    uniformMHDModeStiffness μ P ![Bperp, 0, Bparallel] ![0, 0, k] ![x, y, z] =
      ![k ^ 2 * ((Bparallel ^ 2 / μ) * x - (Bperp * Bparallel / μ) * z),
        k ^ 2 * (Bparallel ^ 2 / μ) * y,
        k ^ 2 * (-(Bperp * Bparallel / μ) * x + (P + Bperp ^ 2 / μ) * z)] := by
  funext i
  fin_cases i <;>
    simp [uniformMHDModeStiffness, uniformMHDModeMagnetic, dotProduct,
      cross_apply, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv] <;>
    ring

/-- Exact characteristic polynomial of the compressive block. Its linear
coefficient includes magnetic pressure and gas pressure, while the constant
term depends on the field component parallel to propagation. -/
theorem mhd_magnetosonic_characteristic (μ P Bperp Bparallel k s : ℝ) :
    (s - k ^ 2 * (Bparallel ^ 2 / μ)) * (s - k ^ 2 * (P + Bperp ^ 2 / μ)) -
        (k ^ 2 * (Bperp * Bparallel / μ)) ^ 2 =
      s ^ 2 - k ^ 2 * (P + (Bperp ^ 2 + Bparallel ^ 2) / μ) * s +
        k ^ 4 * P * (Bparallel ^ 2 / μ) := by
  simp only [div_eq_mul_inv, add_mul]
  ring

/-- A nonzero in-plane eigenmode of the original force symbol satisfies
the compressive dispersion equation, including degenerate propagation. -/
theorem mhd_magnetosonic_mode_dispersion (μ P Bperp Bparallel k s x z : ℝ)
    (hMode : uniformMHDModeStiffness μ P ![Bperp, 0, Bparallel] ![0, 0, k] ![x, 0, z] =
      s • (![x, 0, z] : Fin 3 → ℝ)) (hNonzero : x ≠ 0 ∨ z ≠ 0) :
    s ^ 2 - k ^ 2 * (P + (Bperp ^ 2 + Bparallel ^ 2) / μ) * s +
      k ^ 4 * P * (Bparallel ^ 2 / μ) = 0 := by
  rw [mhd_magnetosonic_stiffness_block] at hMode
  let a := k ^ 2 * (Bparallel ^ 2 / μ)
  let b := k ^ 2 * (Bperp * Bparallel / μ)
  let d := k ^ 2 * (P + Bperp ^ 2 / μ)
  have hx : (s - a) * x + b * z = 0 := by
    have h := congrFun hMode (0 : Fin 3)
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h
    dsimp [a, b]
    linear_combination -h
  have hz : b * x + (s - d) * z = 0 := by
    have h := congrFun hMode (2 : Fin 3)
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, smul_eq_mul] at h
    dsimp [b, d]
    linear_combination -h
  rw [← mhd_magnetosonic_characteristic]
  change (s - a) * (s - d) - b ^ 2 = 0
  rcases hNonzero with h | h
  · have hdet : ((s - a) * (s - d) - b ^ 2) * x = 0 := by
      linear_combination (s - d) * hx - b * hz
    exact (mul_eq_zero.mp hdet).resolve_right h
  · have hdet : ((s - a) * (s - d) - b ^ 2) * z = 0 := by
      linear_combination (s - a) * hz - b * hx
    exact (mul_eq_zero.mp hdet).resolve_right h

end Coelestis.Plasma
