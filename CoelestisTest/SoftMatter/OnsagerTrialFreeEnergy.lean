import Coelestis.SoftMatter.OnsagerTrialFreeEnergy

/-! # PS-13 · Onsager trial free energy on concrete rods

Witness (W): rods of length `L = 2` and diameter `D = 1/2` (so `π L² D = 2π`) at concentration
`c = 6`, for which `c π L² D = 12π > 32`; `onsager_trial_free_energy_lt` applies.

Known answers (K): the trial density `1 + P₂(x)` equals `2` along the director (`x = 1`) and
`1/2` in the equatorial plane (`x = 0`); the pair excluded volume of the trial for `L = D = 1`
is `π/2 - π/80 = 39π/80`, i.e. the isotropic value `π L² D / 2` lowered by `π L² D / 80`.
-/

set_option autoImplicit false

open Coelestis.SoftMatter

-- Known answer: the trial density along the director and in the equatorial plane.
example : onsagerQuadrupoleTrial 1 = 2 ∧ onsagerQuadrupoleTrial 0 = 1 / 2 := by
  constructor <;> norm_num [onsagerQuadrupoleTrial, onsagerTrialQuadrupole]

-- Known answer: the trial pair excluded volume at `L = D = 1`.
example : onsagerQuadrupolePairVolume 1 1 = 39 * Real.pi / 80 := by
  rw [onsagerQuadrupolePairVolume, onsager_trial_pair_excluded_volume]
  ring

-- Witness: `c = 6`, `L = 2`, `D = 1/2` lie above the explicit threshold.
example :
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * Real.log (onsagerQuadrupoleTrial x) / 2) +
      6 / 2 * onsagerQuadrupolePairVolume 2 (1 / 2) <
        6 / 2 * (Real.pi * 2 ^ 2 * (1 / 2) / 2) :=
  onsager_trial_free_energy_lt 6 2 (1 / 2) (by nlinarith [Real.pi_gt_three])
