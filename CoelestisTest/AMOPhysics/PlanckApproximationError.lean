import Coelestis.AMOPhysics.PlanckApproximationError

set_option autoImplicit false

namespace Coelestis.AMOPhysics

-- Choosing ν = k_B T / (2h) gives a strictly positive frequency and x = 1/2.
example (B : BlackBody) (kB : BoltzmannConstant) (hT : 0 < (B.T : ℝ)) :
    ∃ ν : Frequency, 0 < ν.val ∧
      Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)) = 1 / 2 := by
  have hp : 0 < (kB : ℝ) * (B.T : ℝ) / (2 * Constants.h) :=
    div_pos (mul_pos kB.val_pos hT) (mul_pos (by norm_num) Constants.h_pos)
  let ν : Frequency := ⟨⟨_, hp.le⟩⟩
  refine ⟨ν, NNReal.coe_pos.mp hp, ?_⟩
  change Constants.h * ((kB : ℝ) * (B.T : ℝ) / (2 * Constants.h)) /
    ((kB : ℝ) * (B.T : ℝ)) = 1 / 2
  field_simp [Constants.h_pos.ne', kB.val_pos.ne', hT.ne']

-- At x = log 2, the Wien approximation gives exactly half the Planck radiance.
example (B : BlackBody) (c : SpeedOfLight) (kB : BoltzmannConstant) (ν : Frequency)
    (hν : 0 < ν.val) (hT : 0 < (B.T : ℝ))
    (hx : Constants.h * (ν.val : ℝ) / ((kB : ℝ) * (B.T : ℝ)) = Real.log 2) :
    (2 * Constants.h * (ν.val : ℝ) ^ 3 / (c : ℝ) ^ 2 * (1 / 2)) /
      B.spectralRadiance c kB ν = 1 / 2 := by
  have h := planck_wien_relative_error B c kB ν hν hT
  dsimp only at h
  rw [hx, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))] at h
  simp only [one_div]
  linarith

end Coelestis.AMOPhysics
