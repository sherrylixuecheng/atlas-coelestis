import Coelestis.CondensedMatter.AndersonSingleSiteResolvent

/-! # CD-07 · Unperturbed cell and an invertible single-site shift -/

set_option autoImplicit false
open Coelestis.CondensedMatter Matrix
open scoped Matrix

example :
    ((1 + Matrix.single 0 0 2 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
      1 / 3 := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hA : IsUnit A.det := by simp [A]
  have hB : IsUnit (A + Matrix.single 0 0 (2 : ℂ)).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_one]
    norm_num [A]
  have hDiag : A⁻¹ 0 0 ≠ 0 := by simp [A]
  change ((A + Matrix.single 0 0 2)⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = _
  rw [anderson_single_site_resolvent_diagonal A 0 2 hA hB hDiag]
  rw [show A⁻¹ 0 0 = 1 by simp [A], one_div]
  norm_num
