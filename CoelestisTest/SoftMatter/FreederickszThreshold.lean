import Coelestis.SoftMatter.FreederickszThreshold

/-!
# Fréedericksz threshold: tests

Known answers: for `d = π`, `K = ε₀ = Δε = 1` the threshold is `E_c = 1`; the splay-mode energy
at `d = π`, `K = 1`, `ε₀ Δε E² = 0` is `π/2`.
Non-vacuity: with these constants and `E = 1/2 < E_c`, the splay mode `θ = sin(z)` on `[0, π]`
satisfies every hypothesis of `freedericksz_stable_below` (it is nonzero at `z = π/2`), so the
strict-stability conclusion is reached for a genuine perturbation.
-/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter Real

/-- Known answer: `E_c = (π/π) √(1/(1·1)) = 1`. -/
example : freederickszCriticalField 1 1 1 π = 1 := by
  unfold freederickszCriticalField
  rw [div_self Real.pi_ne_zero]
  norm_num

/-- Known answer: the splay mode with no field has energy `(d/2) K (π/d)² = π/2` at `d = π`. -/
example : freederickszQuadratic 1 1 1 0 π (fun z => Real.sin (π / π * z))
    (fun z => π / π * Real.cos (π / π * z)) = π / 2 := by
  rw [freedericksz_sine_mode Real.pi_pos, div_self Real.pi_ne_zero]
  ring

/-- Non-vacuity: all hypotheses of `freedericksz_stable_below` hold together at `d = π`,
`K = ε₀ = Δε = 1`, `E = 1/2`, for the splay mode. -/
example : 0 < freederickszQuadratic 1 1 1 (1 / 2) π (fun z => Real.sin (π / π * z))
    (fun z => π / π * Real.cos (π / π * z)) := by
  obtain ⟨hθ, hθ', h0, hd0⟩ := freedericksz_sine_admissible Real.pi_pos
  have hEc : freederickszCriticalField 1 1 1 π = 1 := by
    unfold freederickszCriticalField
    rw [div_self Real.pi_ne_zero]
    norm_num
  refine freedericksz_stable_below Real.pi_pos one_pos one_pos one_pos (by norm_num)
    (by rw [hEc]; norm_num) _ _ hθ hθ' h0 hd0 ⟨π / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [div_self Real.pi_ne_zero, one_mul, Real.sin_pi_div_two]
  exact one_ne_zero

end CoelestisTest.SoftMatter
