import Coelestis.CondensedMatter.SSHDimerZak

open Coelestis.CondensedMatter

open Matrix

example : sshIntercellHamiltonian 0 = !![0, 1; 1, 0] := by
  simp [sshIntercellHamiltonian]

example : Complex.exp (((∫ k in 0..(2 * Real.pi),
    Coelestis.ExcitedStates.berryLatitudeConnection (-(Real.sqrt (1 / 2))) k) : ℝ) *
    Complex.I) = -1 :=
  ssh_intercell_zak_holonomy
