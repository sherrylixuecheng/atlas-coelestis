import Coelestis.Plasma.LorentzianIntegrableDamping

open Coelestis.Plasma Filter MeasureTheory
open scoped Topology

example (f : ℝ → ℂ) : Tendsto (lorentzianFreeDensity f (-2)) atTop (𝓝 0) :=
  lorentzian_free_vanishes f _ (by norm_num)

example (f : ℝ → ℂ) (t : ℝ) : lorentzianFreeDensity f 0 t = ∫ v, f v := by
  simp [lorentzianFreeDensity]

example (a ω : ℝ) (ha : 0 < a) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, lorentzianSineKernel a ω (t-s) * 0)
      atTop (𝓝 0) :=
  lorentzian_sine_memory_decay a ω 0 ha (fun _ => 0) continuous_const
    (by simp) tendsto_const_nhds
