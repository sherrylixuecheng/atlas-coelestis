import Coelestis.Microstructure.CahnHilliardScopeClosed

set_option autoImplicit false
namespace Coelestis.Microstructure
open MeasureTheory Set

example : (∫ x in (0 : ℝ)..1, (2 : ℝ) * 1) ^ 2 ≤
    ∫ x in (0 : ℝ)..1, (2 : ℝ) ^ 2 := by
  exact flux_projection_sq_le zero_le_one (fun _ => 2) (fun _ => 1)
    continuous_const continuous_const (by norm_num [intervalIntegral.integral_const])

example (E L : ℝ → ℝ) (hE : ∀ t ∈ Icc (0 : ℝ) 1, 0 < E t)
    (hinterp : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ E t * L t) :
    1 ≤ E 0 * L 0 := hinterp 0 ⟨le_rfl, by norm_num⟩

end Coelestis.Microstructure
