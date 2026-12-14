import Coelestis.Correlation.SpinAdaptation

/-! Known-answer and non-vacuity checks for two-electron spin adaptation (CR-12). -/

namespace CoelestisTest.Correlation

open Coelestis.Correlation QM.Spin

-- Distinct orbitals in a two-orbital basis satisfy the assumptions of the CSF result.
example : LinearIndependent ℝ (openShellAmplitude (0 : Fin 2) 1 ∘ twoSpin) :=
  (openShell_csf_basis 0 1 (by decide : (0 : Fin 2) ≠ 1)).1

-- In the singlet, flipping spin at fixed ordered orbitals flips the amplitude.
example :
    openShellAmplitude (0 : Fin 2) 1 (twoSpin 3) ![0, 1] ![true, false] = 1 ∧
    openShellAmplitude (0 : Fin 2) 1 (twoSpin 3) ![0, 1] ![false, true] = -1 := by
  constructor <;> norm_num [openShellAmplitude, twoSpin, ket2_apply]

-- In the M_S = 0 triplet, the spin amplitudes are equal. Exchanging the spatial labels
-- and keeping the spin labels fixed flips the sign, so the full state is antisymmetric.
example :
    openShellAmplitude (0 : Fin 2) 1 (twoSpin 1) ![0, 1] ![true, false] = 1 ∧
    openShellAmplitude (0 : Fin 2) 1 (twoSpin 1) ![1, 0] ![true, false] = -1 := by
  constructor <;> norm_num [openShellAmplitude, twoSpin, swap2, ket2_apply]

end CoelestisTest.Correlation
