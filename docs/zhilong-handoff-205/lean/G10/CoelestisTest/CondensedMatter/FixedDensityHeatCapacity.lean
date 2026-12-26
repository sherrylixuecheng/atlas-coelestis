import Coelestis.CondensedMatter.FixedDensityHeatCapacity

/-!
# Tests for the fixed-density heat capacity (CD-02)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

open Stoodfast.Physics.FermiDirac Stoodfast.Physics.StatMech.FermiGas

/-- At fixed positive density the degeneracy parameter falls when the gas is heated. -/
example {T slope : ℝ} {η : ℝ → ℝ} (hT : 0 < T) (hSlope : HasDerivAt η slope T)
    (hFixed : HasDerivAt (fun t => density 1 1 t (η t)) 0 T) : slope < 0 := by
  have h := fixed_density_degeneracy_slope one_ne_zero one_pos hT hSlope hFixed
  have hPlus : 0 < fermi (1 / 2) (η T) := fermi_pos _ _ (by norm_num)
  have hMinus : 0 < fermi (-1 / 2) (η T) := fermi_pos _ _ (by norm_num)
  by_contra hSign
  have := mul_nonneg (mul_pos hT hMinus).le (not_lt.mp hSign)
  linarith

/-- A constant degeneracy parameter is incompatible with fixed density. -/
example {T c : ℝ} (hT : 0 < T) : ¬ HasDerivAt (fun t => density 1 1 t c) 0 T := by
  intro hFixed
  have h := fixed_density_degeneracy_slope (η := fun _ => c) one_ne_zero one_pos hT
    (hasDerivAt_const T c) hFixed
  have hPlus : 0 < fermi (1 / 2) c := fermi_pos _ _ (by norm_num)
  simp only [mul_zero, add_zero] at h
  linarith

end Coelestis.CondensedMatter.Test
