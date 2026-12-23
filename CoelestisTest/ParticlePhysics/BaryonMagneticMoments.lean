import Coelestis.ParticlePhysics.BaryonMagneticMoments

/-!
# Tests for quark-model baryon magnetic moments

Known answers for the explicit proton vector and the moment operator, and a joint witness for the
hypotheses of the `−3/2` ratio: the quark charges `μ_u = 2/3`, `μ_d = −1/3` (units `e/(2m)`)
satisfy `μ_u = −2 μ_d` and `μ_d ≠ 0`, and give `μ_p = 1`, `μ_n = −2/3`.

Catalogue id: PP-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics.QuarkModel

/-- Known answer: `u↑ u↑ d↓` (the `d` and the `↓` on quark 2) has amplitude `√2/3`. -/
example : proton (protonConfig 2 2) = Real.sqrt 2 / 3 := by
  rw [proton_protonConfig, protonCoeff, if_pos (rfl : (2 : Fin 3) = 2)]

/-- Known answer: `d↑` on quark 0 with `↓` on quark 1 has amplitude `−1/(3√2)`. -/
example : proton (protonConfig 0 1) = -1 / (3 * Real.sqrt 2) := by
  rw [proton_protonConfig, protonCoeff, if_neg (by decide : (0 : Fin 3) ≠ 1)]

/-- Known answer: `uuu` with all spins up is not in the proton. -/
example : proton (fun _ => (QuarkFlavour.u, QuarkSpin.up)) = 0 := by
  unfold proton
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg fun hEq => ?_
  have hFl := congrArg (fun c : Config => (c i).1) hEq
  simp [protonConfig] at hFl

/-- Independent arithmetic of the normalisation: `3·(√2/3)² + 6·(1/(3√2))² = 1`. -/
example : 3 * (Real.sqrt 2 / 3) ^ 2 + 6 * (-1 / (3 * Real.sqrt 2)) ^ 2 = 1 := by
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- Normalisation of the proton vector. -/
example : overlap proton proton = 1 := overlap_proton_self

/-- Known answer of the moment operator: on `u↑ u↑ d↓` with `μ_u = 1`, `μ_d = 0` it is `2`. -/
example : momentValue 1 0 (protonConfig 0 0) = 2 := by
  norm_num [momentValue, protonConfig, flavourMoment, spinSign, Fin.sum_univ_three]

/-- `μ_p = 1` for the quark charges `(μ_u, μ_d) = (2/3, −1/3)`. -/
example : overlap proton (magneticMoment (2 / 3) (-1 / 3) proton) = 1 := by
  rw [proton_moment]
  norm_num

/-- `μ_n = −2/3` for the quark charges `(μ_u, μ_d) = (2/3, −1/3)`. -/
example : overlap neutron (magneticMoment (2 / 3) (-1 / 3) neutron) = -2 / 3 := by
  rw [neutron_moment]
  norm_num

/-- Joint witness for the ratio hypotheses, giving `μ_p / μ_n = −3/2`. -/
example : overlap proton (magneticMoment (2 / 3) (-1 / 3) proton) /
    overlap neutron (magneticMoment (2 / 3) (-1 / 3) neutron) = -3 / 2 :=
  proton_neutron_ratio (2 / 3) (-1 / 3) (by norm_num) (by norm_num)

/-- The exchange of quarks 0 and 1 fixes the proton vector. -/
example : permute (Equiv.swap 0 1) proton = proton := permute_proton _

end Coelestis.ParticlePhysics.QuarkModel
