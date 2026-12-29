import Coelestis.MaterialsResponse.SpinWaveBrillouinBlochLimit

/-!
# MR-09 · Edge of the first spin-wave Brillouin zone

With unit J, S, a and T, the first Cartesian zone face at (π, 0, 0) is
included and has magnon energy 4, giving Bose occupation 1 / (exp 4 − 1).
The same parameters give an integrable Brillouin-zone occupation.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.MaterialsResponse

local notation "K₃" => EuclideanSpace ℝ (Fin 3)

example :
    ∃ k : K₃, k ∈ spinWaveBrillouinZone 1 ∧
      spinWaveBoseOccupation 1 1 1 1 k = 1 / (Real.exp 4 - 1) := by
  let k : K₃ := EuclideanSpace.single 0 Real.pi
  refine ⟨k, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      simp [k, abs_of_pos Real.pi_pos]
    · simpa [k, PiLp.single_apply, hi, Ne.symm hi] using Real.pi_pos.le
  · have he : magnonEnergy 1 1 1 k = 4 := by
      rw [magnonEnergy_eq]
      norm_num [k, Fin.sum_univ_succ, PiLp.single_apply, Real.cos_pi]
    rw [spinWaveBoseOccupation, he, div_one]

example : IntegrableOn (spinWaveBoseOccupation 1 1 1 1) (spinWaveBrillouinZone 1) :=
  spin_wave_brillouin_occupation_integrable 1 1 1 1 one_pos one_pos one_pos one_pos

end Coelestis.MaterialsResponse
