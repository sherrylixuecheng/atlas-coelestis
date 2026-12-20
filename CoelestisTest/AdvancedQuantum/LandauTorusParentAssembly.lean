import CoelestisStatements.AdvancedQuantum.LandauTorusParentAssembly

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example (Q : QuantumMechanics.OneDimension.HarmonicOscillator)
    (plancherel : ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 →
      eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume) :
    Module.finrank ℂ (landauTorusCoefficients 1) = 1 := by
  simpa using (landau_torus_finite_parent 1 Q plancherel).1

#check landau_torus_physical_spectral_bridge

end Coelestis.AdvancedQuantum
