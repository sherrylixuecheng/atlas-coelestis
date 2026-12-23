import Coelestis.Spectroscopy.KuboModulationLimits

/-! SP-13 · Checks at unit modulation and along both scaling regimes. -/

open Filter Set
open scoped Topology
set_option autoImplicit false
namespace Coelestis.Spectroscopy

example (t : ℝ) : kuboSlowPhase 1 t = kuboFastPhase 1 t := by
  simp only [kuboSlowPhase, kuboFastPhase, one_pow, one_mul, div_one]
  ring

example (b : ℝ) : kuboFastPhase b 0 = 0 := by simp [kuboFastPhase]

example : Tendsto (fun n : ℕ => kuboResponse (kuboFastPhase (1 / ((n : ℝ) + 1))) 0)
    atTop (𝓝 1) := by
  have hb (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp)⟩
  simpa using kubo_fast_lorentzian hb tendsto_one_div_add_atTop_nhds_zero_nat 0

example : Tendsto (fun n : ℕ => kuboResponse (kuboSlowPhase ((n : ℝ) + 1)) 0)
    atTop (𝓝 (kuboResponse (fun t => t ^ 2 / 2) 0)) := by
  exact kubo_slow_gaussian (a := fun n => (n : ℝ) + 1) (fun n => by simp)
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop) 0

/-- Fast-modulation (motional-narrowing) limit away from line centre: at `ω = 2` the response
tends to the Lorentzian value `1 / (1 + 2 i)`. -/
example : Tendsto (fun n : ℕ => kuboResponse (kuboFastPhase (1 / ((n : ℝ) + 1))) 2)
    atTop (𝓝 (1 / (1 + 2 * Complex.I))) := by
  have hb (n : ℕ) : 1 / ((n : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr (by simp)⟩
  simpa using kubo_fast_lorentzian hb tendsto_one_div_add_atTop_nhds_zero_nat 2

/-- Slow-modulation limit at `ω = 2` along correlation times `a_n = 2 (n + 1)`. -/
example : Tendsto (fun n : ℕ => kuboResponse (kuboSlowPhase (2 * ((n : ℝ) + 1))) 2)
    atTop (𝓝 (kuboResponse (fun t => t ^ 2 / 2) 2)) :=
  kubo_slow_gaussian (a := fun n => 2 * ((n : ℝ) + 1))
    (fun n => by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    (Tendsto.const_mul_atTop two_pos
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)) 2

end Coelestis.Spectroscopy
