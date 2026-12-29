import Coelestis.ContinuumMechanics.RayleighBenardContinuousAssembly

/-! Horizontal trajectories realize zero diffusivity and isolate vertical modes. -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

example (u₀ : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) :
    ∃ u : ℝ≥0 → Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency),
      Continuous u ∧ ∀ t, u t = u₀ := by
  let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
  obtain ⟨u, hcont, _, hFreq⟩ := rayleigh_continuous_transverse_zero_physical 0 (by norm_num) u₀
  refine ⟨u, hcont, fun t => F.injective ?_⟩
  apply Lp.ext
  simpa [F, rayleighContinuousTransverseZero] using hFreq t

example (g : Lp ℂ 2 (volume : Measure RayleighHorizontalFrequency)) :
    ∃ B : Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2 ≃ₗᵢ[ℂ]
      Lp ℂ 2 rayleighContinuousSpectralMeasure,
      B ((lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0).compLpL 2 volume g) =ᵐ[
        rayleighContinuousSpectralMeasure] fun q => if q.2 = 0 then g q.1 else 0 := by
  let μ : Measure RayleighHorizontalFrequency := volume
  let ν : Measure ℕ := Measure.count
  let E := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 0
  let L := E.compLpL 2 μ
  obtain ⟨B, hB⟩ := rayleigh_continuous_sequence_product_plancherel
  refine ⟨B, ?_⟩
  filter_upwards [hB (L g), (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
    (E.coeFn_compLpL g)] with q hq hEq
  rw [hq]
  change L g q.1 = E (g q.1) at hEq
  rw [hEq]
  by_cases hn : q.2 = 0
  · simp [E, hn]
  · simp [E, lp.single_apply, hn]

example : rayleighPositiveUnpack (rayleighPositivePack ![(1 : ℂ), 2, 3]) 1 = 2 := by
  rfl

end Coelestis.ContinuumMechanics
