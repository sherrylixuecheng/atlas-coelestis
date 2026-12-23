import Coelestis.Plasma.IdealMHDLocalConservation

/-! PL-06 · Constant transverse fields give a nonzero magnetic energy flux. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Matrix Coelestis.ContinuumMechanics

example : idealMHDEnergy 2 3 ![1, 0, 0] ![0, 2, 0] = 6 := by
  norm_num [idealMHDEnergy, dotProduct, Fin.sum_univ_three]

example : idealMHDEnergyFlux 2 1 3 ![1, 0, 0] ![0, 2, 0] 0 = 9 := by
  norm_num [idealMHDEnergyFlux, idealMHDEnergy, dotProduct, Fin.sum_univ_three]

example : idealMHDEnergyFlux 2 1 3 ![1, 0, 0] ![2, 0, 0] 0 = 5 := by
  norm_num [idealMHDEnergyFlux, idealMHDEnergy, dotProduct, Fin.sum_univ_three]

/-- Non-vacuity of the energy product rule with `ρ(x) = x`, `e = 0`, `u(x) = (x, x, x)` and
`B = (1, 1, 1)`. The energy `3x³/2 + 3/2` has slope `9/2` at `x = 1`, and the theorem's
variation reproduces it. -/
example :
    HasDerivAt (fun x : ℝ => idealMHDEnergy x 0 (fun _ => x) (fun _ => 1)) (9 / 2) 1 :=
  (ideal_mhd_energy_derivative (fun x => x) (fun _ => 0) (fun x _ => x) (fun _ _ => 1)
    1 1 0 (fun _ => 1) (fun _ => 0) (hasDerivAt_id' _) (hasDerivAt_const _ _)
    (fun _ => hasDerivAt_id' _) (fun _ => hasDerivAt_const _ _)).congr_deriv
    (by norm_num [idealMHDEnergyVariation, dotProduct, Fin.sum_univ_three])

/-! PL-54: the headline conservation law at a state with flow `u = (1, 2, 0)`, field
`B = (0, 1, 1)`, a shear velocity gradient, a current-carrying field gradient (`∂ₓB_y = 1`) and
non-zero density, pressure and energy gradients. The time derivatives are those prescribed by
the mass, internal-energy, momentum and induction equations, so every hypothesis holds. -/

private def mhdA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
private def mhdC : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
private def mhdU : Fin 3 → ℝ := ![1, 2, 0]
private def mhdB : Fin 3 → ℝ := ![0, 1, 1]
private def mhdGρ : Fin 3 → ℝ := ![1, 0, 0]
private def mhdGp : Fin 3 → ℝ := ![0, 1, 0]
private def mhdGe : Fin 3 → ℝ := ![0, 0, 1]

example :=
  ideal_mhd_local_momentum_energy 2 1 3 (-(mhdU ⬝ᵥ mhdGρ + 2 * mhdA.trace))
    (-(mhdU ⬝ᵥ mhdGe + (3 + 1) * mhdA.trace)) mhdU mhdB
    (fun i => ((cartesianCurl mhdC ⨯₃ mhdB) i - mhdGp i) / 2 - (mhdA *ᵥ mhdU) i)
    (cartesianCurl (inductionCrossGradient mhdU mhdB mhdA mhdC)) mhdGρ mhdGp mhdGe mhdA mhdC
    (by ring) (by ring) (by simp [mhdC, Matrix.trace, Fin.sum_univ_three])
    (fun i => by ring) rfl

end CoelestisTest.Plasma
