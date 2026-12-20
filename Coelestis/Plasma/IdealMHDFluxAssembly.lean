import Coelestis.Plasma.IdealMHDMaterialFlux

/-! PL-06 assembly: the smooth-flow theorem gives time-independent material flux.
-/
set_option autoImplicit false
namespace Coelestis.Plasma

theorem ideal_mhd_flux_two_times_equal
    (X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hX : ContDiff ℝ 2 X) (hu : ∀ t, Differentiable ℝ (u t))
    (hB : Differentiable ℝ B)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (hdiv : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => B (t, y)) x)).trace = 0)
    (hInd : ∀ t x, fderiv ℝ B (t, x) (1, 0) =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u t y ⨯₃ B (t, y)) x)))
    (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (B (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  exact ideal_mhd_flux_of_smooth_flow X u B hX hu hB hflow hdiv hInd S hS m s t

end Coelestis.Plasma
