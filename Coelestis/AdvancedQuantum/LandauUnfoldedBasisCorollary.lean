import Coelestis.AdvancedQuantum.LandauTorusUnfoldedBasis
namespace Coelestis.AdvancedQuantum
set_option autoImplicit false
/-- The unfolded Landau modes form a complete orthonormal system under Plancherel. -/
theorem landau_unfolded_modes_orthonormal_complete (N : ℕ) (Q : HarmonicOscillator)
    (plancherel : ∀ {f : ℝ → ℂ}, Integrable f volume → MemLp f 2 →
      eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume) :
    Orthonormal ℂ (landauUnfoldedMode N Q) ∧
      (Submodule.span ℂ (range (landauUnfoldedMode N Q))).topologicalClosure = ⊤ := by
  exact ⟨landau_unfolded_modes_orthonormal N Q,
    landau_unfolded_modes_complete N Q plancherel⟩
end Coelestis.AdvancedQuantum
