import Coelestis.ChemicalEngineering.Micromixing

/-! A no-reaction witness for all comparison hypotheses, a conversion check, and a first-order
batch known answer for the design integral (CE-08). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Coelestis.ChemicalEngineering

example :
    micromixingConversion 1 (∫ t, (fun _ : ℝ => (1 : ℝ)) t ∂expMeasure 1) =
      micromixingConversion 1 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hDecay : Tendsto (fun t : ℝ => Real.exp (-(1 * t)) * 1) atTop (𝓝 0) := by
    simpa only [one_mul, mul_one, Function.comp_def] using
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hRange : ∀ᵐ _ ∂expMeasure 1, (1 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩
  refine (exponential_micromixing_comparison (hazard := 1) (cIn := 1) (cMixed := 1)
    (batch := fun _ => 1) (rate := fun _ => 0) one_pos one_pos rfl ?_ hDecay
    (integrable_const _) (integrable_const _) hRange ⟨zero_le_one, le_rfl⟩
    continuousOn_const ?_ (by norm_num)).2.2 ⟨0, by simp⟩
  · intro t _
    simpa using hasDerivAt_const t (1 : ℝ)
  · intro x _ y _ hxy
    simpa using hxy

example : micromixingConversion 1 (1 / 2) = 1 / 2 := by
  norm_num [micromixingConversion]

/-- First-order batch decay `c(s) = e^{-s}` with `r(c) = c`: the design integral from `e^{-t}`
to `1` equals the elapsed time `t`, i.e. `∫ dc / c = -log (e^{-t})`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    ChemPaperLib.ChemicalEngineering.Reactors.tauPFR (fun c => c) (Real.exp (-t)) 1 = t := by
  have h := batch_time_eq_tauPFR (rate := fun c => c) (batch := fun s => Real.exp (-s)) ht
    (fun s _ => by simpa using (hasDerivAt_neg s).exp) continuousOn_id (fun s _ => Real.exp_pos _)
  simpa using h.symm

end Coelestis.ChemicalEngineering
