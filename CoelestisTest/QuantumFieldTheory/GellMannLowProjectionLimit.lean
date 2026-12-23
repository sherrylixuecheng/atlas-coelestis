import Coelestis.QuantumFieldTheory.GellMannLowProjectionLimit

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example :
    Tendsto (fun _ : ℕ => ((2 : ℂ)⁻¹ • (2 : ℂ))) atTop (𝓝 1) := by
  have h := gellMannLow_projected_normalization atTop (ContinuousLinearMap.id ℂ ℂ)
    (fun _ : ℕ => (1 : ℂ)) (fun _ => 2) 1 tendsto_const_nhds
    (by simp) (by simp)
  simpa [smul_eq_mul] using h

/-- Two-component states `ψ n = (1 + 1/(n+1), 3) → v = (1, 3)`, oscillating non-zero phases
`(−1)ⁿ · 2`, reference functional `fst`. Known answer: the normalized limit is `(1, 3)`. -/
private noncomputable def psiSeq (n : ℕ) : ℂ × ℂ := (1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), 3)
private def phaseSeq (n : ℕ) : ℂ := (-1) ^ n * 2

example : Tendsto (fun n => (ContinuousLinearMap.fst ℂ ℂ ℂ (phaseSeq n • psiSeq n))⁻¹ •
    (phaseSeq n • psiSeq n)) atTop
    (𝓝 ((1 : ℂ), (3 : ℂ))) := by
  have hψ : Tendsto psiSeq atTop (𝓝 ((1 : ℂ), (3 : ℂ))) := by
    apply Tendsto.prodMk_nhds _ tendsto_const_nhds
    have h := ((Complex.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℂ)
    simpa using h
  have hv : (ContinuousLinearMap.fst ℂ ℂ ℂ ((1 : ℂ), (3 : ℂ)))⁻¹ • ((1 : ℂ), (3 : ℂ)) =
      ((1 : ℂ), (3 : ℂ)) := by simp
  rw [← hv]
  exact gellMannLow_projected_normalization atTop (ContinuousLinearMap.fst ℂ ℂ ℂ) psiSeq phaseSeq
    _ hψ (by simp) (Eventually.of_forall fun n => by simp [phaseSeq])

end Coelestis.QuantumFieldTheory
