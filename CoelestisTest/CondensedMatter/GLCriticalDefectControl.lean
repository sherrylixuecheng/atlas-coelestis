import CoelestisStatements.CondensedMatter.GLCriticalDefectControl

/-! Verify the defect convention at a nonzero local test value and check
that the attained critical interface has two vanishing whole-line norms. -/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology

namespace Coelestis.CondensedMatter

example : glCriticalMagneticDefect (fun _ => 1) (fun _ => 1) 0 = 1 ∧
    glCriticalGradientDefect (fun _ => 1) (fun _ => 0) (fun _ => 2) 0 = 2 := by
  simp [glCriticalMagneticDefect, glCriticalGradientDefect]

example : ∃ f df A dA : ℝ → ℝ, GLCriticalInterfaceWithEnergy f df A dA 0 ∧
    lpNorm (glCriticalMagneticDefect f dA) 2 volume = 0 ∧
    lpNorm (glCriticalGradientDefect f df A) 2 volume = 0 := by
  obtain ⟨f, df, A, dA, hF, hA, hdf, hdA, hfl, hfr, hAl, hdl, hdr, hbl, hbr, hE⟩ :=
    gl_surface_energy_critical_attained.1
  have hProfile : GLCriticalInterfaceWithEnergy f df A dA 0 :=
    ⟨hF, hA, hdf, hdA, hfl, hfr, hAl, hdl, hdr, hbl, hbr, hE⟩
  have hSq := (gl_critical_interface_defect_energy f df A dA 0 hProfile).2.2
  refine ⟨f, df, A, dA, hProfile, ?_, ?_⟩
  · by_contra hNonzero
    nlinarith only [hSq, sq_pos_of_ne_zero hNonzero,
      sq_nonneg (lpNorm (glCriticalGradientDefect f df A) 2 volume)]
  · by_contra hNonzero
    nlinarith only [hSq, sq_pos_of_ne_zero hNonzero,
      sq_nonneg (lpNorm (glCriticalMagneticDefect f dA) 2 volume)]

end Coelestis.CondensedMatter
