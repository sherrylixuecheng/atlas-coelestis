import CoelestisStatements.AMOPhysics.WeisskopfWignerOscillatoryMemory

/-! Positive memory damping allows a negative amplitude after half a cycle. -/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

example (c z : ℝ → ℝ)
    (hc : ∀ s ∈ Icc 0 Real.pi, HasDerivAt c (-z s) s)
    (hz : ∀ s ∈ Icc 0 Real.pi, HasDerivAt z (2 * (c s - z s)) s)
    (hc₀ : c 0 = 1) (hz₀ : z 0 = 0) :
    c Real.pi = -Real.exp (-Real.pi) ∧ z Real.pi = 0 := by
  have h := weisskopfWigner_oscillatory_memory_unique 1 1 1 Real.pi c z
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs ↦ by simpa using hc s hs) (fun s hs ↦ by simpa using hz s hs)
    hc₀ hz₀ Real.pi ⟨Real.pi_pos.le, le_rfl⟩
  simpa [weisskopfWignerOscillatoryAmplitude, weisskopfWignerOscillatoryLag] using h

end Coelestis.AMOPhysics
