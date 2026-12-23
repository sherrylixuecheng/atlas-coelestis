import Coelestis.AMOPhysics.PlanckApproximationError

/-! AM-35 · Tests for `planck_rayleigh_jeans_relative_error` and `planck_wien_relative_error`.

Witness: unit speed of light, unit Boltzmann constant, a black body at `T = 1`, and the
frequency `ν = 1/(2h)`, so the dimensionless frequency is `x = hν/(k_B T) = 1/2`. Every
hypothesis is discharged. Known answers: the Rayleigh–Jeans excess lies in `[0, 1/2]`
and the Wien shortfall is exactly `exp(−1/2)`; at `x = log 2` it is one half. -/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

private noncomputable def c₀ : SpeedOfLight := ⟨1, one_pos⟩
private noncomputable def kB₀ : BoltzmannConstant := ⟨1, one_pos⟩
private noncomputable def B₀ : BlackBody := ⟨⟨1⟩⟩

private lemma inv2h_pos : (0 : ℝ) < 1 / (2 * (Constants.h : ℝ)) :=
  one_div_pos.mpr (mul_pos two_pos Constants.h_pos)

/-- The frequency with `hν = 1/2` in these units. -/
private noncomputable def ν₀ : Frequency := ⟨⟨1 / (2 * (Constants.h : ℝ)), inv2h_pos.le⟩⟩

private lemma hν₀ : 0 < ν₀.val := NNReal.coe_pos.mp inv2h_pos

private lemma hT₀ : 0 < (B₀.T : ℝ) := by
  change (0 : ℝ) < NNReal.toReal 1
  norm_num

private lemma x_half :
    Constants.h * (ν₀.val : ℝ) / ((kB₀ : ℝ) * (B₀.T : ℝ)) = 1 / 2 := by
  change (Constants.h : ℝ) * (1 / (2 * (Constants.h : ℝ))) / (1 * NNReal.toReal 1) = 1 / 2
  have hh := Constants.h_pos.ne'
  rw [NNReal.coe_one]
  field_simp <;> ring

-- Every hypothesis of the Rayleigh–Jeans bound discharged at `x = 1/2`.
example : 0 ≤ 1 - B₀.spectralRadiance c₀ kB₀ ν₀ / B₀.rayleighJeans c₀ kB₀ ν₀ ∧
    1 - B₀.spectralRadiance c₀ kB₀ ν₀ / B₀.rayleighJeans c₀ kB₀ ν₀ ≤ 1 / 2 := by
  have h := planck_rayleigh_jeans_relative_error B₀ c₀ kB₀ ν₀ hν₀ hT₀
    (by rw [x_half]; norm_num)
  rwa [x_half] at h

-- Known answer: the Wien shortfall at `x = 1/2` is `exp(−1/2)`.
example : 1 - 2 * Constants.h * (ν₀.val : ℝ) ^ 3 / (c₀ : ℝ) ^ 2 * Real.exp (-(1 / 2)) /
      B₀.spectralRadiance c₀ kB₀ ν₀ = Real.exp (-(1 / 2)) := by
  have h := planck_wien_relative_error B₀ c₀ kB₀ ν₀ hν₀ hT₀
  dsimp only at h
  rwa [x_half] at h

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
