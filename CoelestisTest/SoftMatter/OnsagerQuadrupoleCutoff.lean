import Coelestis.SoftMatter.OnsagerQuadrupoleCutoff

/-!
# Tests for PS-47 · Cutoff artefact

1. Nonvacuity: the coupling and amplitude supplied by `onsager_quadrupole_coexistence` satisfy the
   hypotheses, and amplitude `1` lies below the tie.
2. Known answer: the isotropic state has zero entropy.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter.Test

/-- Test 1: the existing tie is not a minimum over the admissible amplitudes. -/
example : ∃ α t : ℝ, 0 < α ∧ onsagerQuadrupoleEntropy t - α * t ^ 2 = 0 ∧
    onsagerQuadrupoleEntropy 1 - α * 1 ^ 2 < 0 := by
  obtain ⟨α, t, hα, _, ht, hTie, _, _⟩ := onsager_quadrupole_coexistence
  exact ⟨α, t, hα, hTie, onsager_quadrupole_tie_not_minimal (by linarith [ht.1]) ht.2 hTie⟩

/-- Test 2: `S(0) = 0`. -/
example : onsagerQuadrupoleEntropy 0 = 0 := by
  unfold onsagerQuadrupoleEntropy
  simp

end Coelestis.SoftMatter.Test
