import Coelestis.ParticlePhysics.MuonDecaySpinTrace

/-!
# Tests for PP-17 · Spin trace of the V−A muon-decay amplitude

* Known answers: `γ⁵ = diag(−1, −1, 1, 1)` in the chiral representation; the trace formula at
  explicit momenta.
* Witness: a muon at rest with `m = 2` decaying into massless `ν̄_e = (1/2, 0, 0, 1/2)`,
  `e = (5/9, 4/9, 0, 1/3)`, `ν_μ = (17/18, −4/9, 0, −5/6)` satisfies conservation, the mass-shell
  conditions and `E_ν̄ = m y/2` with `y = 1/2`; the rest-frame theorem gives the spin average
  `16 G² m⁴ y(1−y) = 64 G²`.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics.MuonDecaySpinTraceTest

open Matrix Complex Coelestis.ParticlePhysics

example : chiralGamma5 = !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiralGamma5, chiralGamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
    simp [Complex.I_sq]

example : lorentzDot4 ![1, 0, 0, 1] ![1, 0, 0, -1] = 2 := by norm_num [lorentzDot4]

/-- Known answer of the trace at explicit momenta: `128 G² · 1 · 2 = 256 G²`. -/
example (G : ℝ) :
    muonSpinSummedSquare G 1 ![1, 0, 0, 0] ![1, 0, 0, -1] ![1, 0, 0, 1] ![1, 0, 0, 0] =
      ((256 * G ^ 2 : ℝ) : ℂ) := by
  rw [muon_spin_sum_trace]
  norm_num [lorentzDot4]
  ring

theorem witness_conservation (μ : Fin 4) :
    (![2, 0, 0, 0] : Fin 4 → ℝ) μ = (![5 / 9, 4 / 9, 0, 1 / 3] : Fin 4 → ℝ) μ +
      (![17 / 18, -4 / 9, 0, -5 / 6] : Fin 4 → ℝ) μ + (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) μ := by
  fin_cases μ <;> norm_num

example (G : ℝ) :
    (1 / 2 : ℂ) * muonSpinSummedSquare G 2 ![2, 0, 0, 0] ![17 / 18, -4 / 9, 0, -5 / 6]
      ![5 / 9, 4 / 9, 0, 1 / 3] ![1 / 2, 0, 0, 1 / 2] =
      ((16 * G ^ 2 * 2 ^ 4 * (1 / 2 * (1 - 1 / 2)) : ℝ) : ℂ) :=
  muon_rest_frame_spin_average G 2 (1 / 2) _ _ _ _ rfl witness_conservation
    (by norm_num [lorentzDot4]) (by norm_num [lorentzDot4]) (by norm_num [lorentzDot4])
    (by norm_num)

example (G : ℝ) :
    1 / (2 * 2) * ((1 / 2 : ℂ) * muonSpinSummedSquare G 2 ![2, 0, 0, 0]
      ![17 / 18, -4 / 9, 0, -5 / 6] ![5 / 9, 4 / 9, 0, 1 / 3] ![1 / 2, 0, 0, 1 / 2]).re *
        (2 ^ 2 / (128 * Real.pi ^ 3)) = muonDalitzDensity G 2 (1 / 2) :=
  muon_dalitz_density_from_trace G 2 (1 / 2) _ _ _ _ rfl witness_conservation
    (by norm_num [lorentzDot4]) (by norm_num [lorentzDot4]) (by norm_num [lorentzDot4])
    (by norm_num)

end Coelestis.ParticlePhysics.MuonDecaySpinTraceTest
