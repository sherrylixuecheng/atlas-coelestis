import Coelestis.Correlation.SpinComponentMP2

/-! A nonzero two-electron witness and known-answer checks of the two spin components (CR-19). -/

set_option autoImplicit false

namespace Coelestis.Correlation

private def twoElectronIntegral (_ _ _ _ : Unit) : ℝ := 2
private def twoElectronGap (_ _ _ _ : Unit) : ℝ := 4

example : mp2SameSpin twoElectronIntegral twoElectronGap = 0 ∧
    scsMP2SpinOrbitals twoElectronIntegral twoElectronGap (6 / 5) (1 / 3) =
      (6 / 5) * scsMP2SpinOrbitals twoElectronIntegral twoElectronGap 1 1 :=
  scsMP2_two_electrons twoElectronIntegral twoElectronGap
    (by intros; norm_num [twoElectronGap]) (by intros; rfl) (by intros; rfl)

example : mp2OppositeSpin twoElectronIntegral twoElectronGap = -1 := by
  norm_num [mp2OppositeSpin, twoElectronIntegral, twoElectronGap]

example : scsMP2SpinOrbitals twoElectronIntegral twoElectronGap (6 / 5) (1 / 3) =
    -(6 / 5) := by
  norm_num [scsMP2SpinOrbitals, mp2SpinIntegral, Fin.sum_univ_two, twoElectronIntegral,
    twoElectronGap]

example : mp2SpinIntegral 3 1 0 0 0 0 = 2 ∧
    mp2SpinIntegral 3 1 0 1 0 1 = 3 ∧
    mp2SpinIntegral 3 1 0 1 1 0 = -1 := by
  norm_num [mp2SpinIntegral]

end Coelestis.Correlation
