import Coelestis.AdvancedQuantum.ReverseCookScopeClosed
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AdvancedQuantum

/- The zero interaction and constant propagators realize every hypothesis and
   force the supplied scattering sector to be the whole space. -/
example : Set.range ((LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry) = (Set.univ : Set ℂ) := by
  let T : ℝ → ℂ ≃ₗᵢ[ℂ] ℂ := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  let U : ℝ → ℂ ≃ₗᵢ[ℂ] ℂ := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  let Z : ℂ →L[ℂ] ℂ := 0
  apply qa15_short_range_wave_limit_complete T U Z Z
    (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry
  · intro t
    simpa [T, Z] using (hasDerivAt_const (x := t)
      (c := (0 : ℂ →L[ℂ] ℂ)))
  · intro y t
    simpa [U, Z] using (hasDerivAt_const (x := t) (c := (0 : ℂ)))
  · intro y
    simpa [T, U] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => y) atTop (𝓝 y))
  · simp
  · simp
  · intro y hy
    exact ⟨0, 2, by norm_num, by simp [Z]⟩

example : (1 : ℝ) < 2 := by norm_num
end Coelestis.AdvancedQuantum
