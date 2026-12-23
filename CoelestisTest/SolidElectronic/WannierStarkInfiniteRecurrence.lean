import Coelestis.SolidElectronic.WannierStarkInfiniteRecurrence

open Coelestis.SolidElectronic

example : ∃ ψ' : ℂ,
    HasSum (fun n : ℤ => (0 : ℂ) * starkPhase 0 1 1 n (blochPeriod 1 1) * starkState 1 1 n 0) ψ' ∧
    ψ' = 0 := by
  obtain ⟨ψ', hSum, hValue, _⟩ := stark_hasSum_add_bloch_period 0 1 1 1 0 (fun _ => 0) 0 0
    (by norm_num) (by norm_num) (by simp)
  exact ⟨ψ', by simpa using hSum, by simpa using hValue⟩

/-- Non-zero witness: a single occupied rung `c = δ₀` at zero hopping, with a non-zero reference
energy `E₀ = 1`. The ladder sum at site `0` is the phase of level `0`, of modulus one, and after one
Bloch period it picks up the common factor `exp(−i E₀ T/ħ)`. -/
example : ∃ ψ' : ℂ,
    HasSum (fun n : ℤ => (Pi.single 0 1 : ℤ → ℂ) n * starkPhase 1 1 1 n (0 + blochPeriod 1 1) *
      starkState 0 1 n 0) ψ' ∧
    ψ' = starkPhase 1 1 1 0 (blochPeriod 1 1) * 1 ∧ ‖ψ'‖ = 1 := by
  have hSum : HasSum (fun n : ℤ => (Pi.single 0 1 : ℤ → ℂ) n * starkPhase 1 1 1 n 0 *
      starkState 0 1 n 0) 1 := by
    convert hasSum_single (f := fun n : ℤ => (Pi.single 0 1 : ℤ → ℂ) n * starkPhase 1 1 1 n 0 *
      starkState 0 1 n 0) 0 (fun n hn => by simp [Pi.single_apply, hn]) using 1
    simp [starkPhase, starkState_zero_hopping]
  obtain ⟨ψ', hSum', hValue, hNorm⟩ := stark_hasSum_add_bloch_period 1 0 1 1 0 _ 0 1
    one_ne_zero one_ne_zero hSum
  exact ⟨ψ', hSum', hValue, by simpa using hNorm⟩
