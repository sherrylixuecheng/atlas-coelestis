import Coelestis.SolidElectronic.WannierStarkInfiniteRecurrence

open Coelestis.SolidElectronic

example : ∃ ψ' : ℂ,
    HasSum (fun n : ℤ => (0 : ℂ) * starkPhase 0 1 1 n (blochPeriod 1 1) * starkState 1 1 n 0) ψ' ∧
    ψ' = 0 := by
  obtain ⟨ψ', hSum, hValue, _⟩ := stark_hasSum_add_bloch_period 0 1 1 1 0 (fun _ => 0) 0 0
    (by norm_num) (by norm_num) (by simp)
  exact ⟨ψ', by simpa using hSum, by simpa using hValue⟩
