import Coelestis.Microstructure.AllenCahnIntervalTrace

/-! MK-14 · A zero force gives a representative compatible with the initial trace. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal

example : ∃ U : C(Icc (0 : ℝ) 1 × AddCircle (2 : ℝ), ℂ),
    (∀ t, U (t, ((1 : ℝ) : AddCircle (2 : ℝ))) = 0) ∧
      U (⟨0, by constructor <;> norm_num⟩, ((1 / 2 : ℝ) : AddCircle (2 : ℝ))) = 0 := by
  obtain ⟨U, _, hb, hi, _⟩ := allenCahn_interval_duhamel_continuous_trace 1 1
    (by norm_num) (by norm_num) (fun _ => 0) continuous_const
    (fun _ _ _ => by simp [allenCahnIntervalFourier]) (fun _ _ _ => by simp [allenCahnIntervalFourier])
  exact ⟨U, fun t => (hb t).2, hi _⟩

end Coelestis.Microstructure
