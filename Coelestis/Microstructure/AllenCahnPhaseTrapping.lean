import Coelestis.Microstructure.AllenCahn
import Mathlib.Topology.Order.Filter

/-!
# MK-14 · Phase convergence from signed-distance barriers

If an Allen–Cahn family is trapped by standing-wave barriers with distance
shifts and amplitude corrections tending to zero, then it converges to the
corresponding pure phase wherever the signed distance is nonzero. The
argument uses inverse thickness `σ` tending to infinity. Construction of
barriers for a moving interface and comparison with PDE solutions remain
separate.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Filter
open scoped Topology

/-- Barrier trapping implies the phase limit at a fixed point off the interface. -/
theorem allenCahn_phase_limit_of_trapping
    (d : ℝ) (hd : d ≠ 0) (v shift error : ℝ → ℝ)
    (hshift : Tendsto shift atTop (𝓝 0)) (herr : Tendsto error atTop (𝓝 0))
    (htrap : ∀ᶠ σ in atTop,
      Real.tanh (((d - shift σ) * σ) / Real.sqrt 2) - error σ ≤ v σ ∧
        v σ ≤ Real.tanh (((d + shift σ) * σ) / Real.sqrt 2) + error σ) :
    Tendsto v atTop (𝓝 (if 0 < d then 1 else -1)) := by
  have hminus : Tendsto (fun σ => d - shift σ) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.sub hshift
  have hplus : Tendsto (fun σ => d + shift σ) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.add hshift
  have hwave (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 d)) :
      Tendsto (fun σ => Real.tanh (f σ * σ / Real.sqrt 2)) atTop
        (𝓝 (if 0 < d then 1 else -1)) := by
    by_cases hpos : 0 < d
    · simp only [hpos, ite_true]
      have h := (tendsto_allenCahnWave_atTop (ε := 1) (by norm_num)).comp
        (hf.pos_mul_atTop hpos tendsto_id)
      simpa [allenCahnWave, Function.comp_def] using h
    · simp only [hpos, ite_false]
      have hneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hd
      have h := (tendsto_allenCahnWave_atBot (ε := 1) (by norm_num)).comp
        (hf.neg_mul_atTop hneg tendsto_id)
      simpa [allenCahnWave, Function.comp_def] using h
  have hlo := (hwave _ hminus).sub herr
  have hhi := (hwave _ hplus).add herr
  simp only [sub_zero] at hlo
  simp only [add_zero] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (htrap.mono fun _ h => h.1) (htrap.mono fun _ h => h.2)

end Coelestis.Microstructure
