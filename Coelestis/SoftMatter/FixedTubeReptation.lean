import Mathlib

/-!
# Fixed-tube reptation scaling (PS-24)

For a chain of N segments, tube length is aN and curvilinear diffusivity is
θ/(ζN), with θ=kBT and friction ζ per segment. Prescribe the renewal time
as c times the tube length squared divided by curvilinear diffusivity.
Prescribe the three-dimensional diffusivity as d times b²N divided by the
renewal time. The positive model constants c and d absorb convention-dependent
normalizations. The result derives the powers of N and does not solve a
first-exit problem or model constraint release.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- A prescribed tube-renewal time with curvilinear Rouse diffusion. -/
noncomputable def fixedTubeTime (c a θ ζ N : ℝ) : ℝ :=
  c * (a * N) ^ 2 / (θ / (ζ * N))

/-- The coarse-grained self-diffusivity estimated from a coil-scale renewal step. -/
noncomputable def fixedTubeSelfDiffusion (c d a b θ ζ N : ℝ) : ℝ :=
  d * b ^ 2 * N / fixedTubeTime c a θ ζ N

/-- Exact cubic and inverse-square laws for the prescribed renewal model. -/
theorem fixedTube_reptation_powers (c d a b θ ζ N : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hθ : 0 < θ) (hζ : 0 < ζ) (hN : 0 < N) :
    fixedTubeTime c a θ ζ N = (c * a ^ 2 * ζ / θ) * N ^ 3 ∧
      fixedTubeSelfDiffusion c d a b θ ζ N =
        (d * b ^ 2 * θ / (c * a ^ 2 * ζ)) / N ^ 2 := by
  have hTime : fixedTubeTime c a θ ζ N = (c * a ^ 2 * ζ / θ) * N ^ 3 := by
    unfold fixedTubeTime
    field_simp [hθ.ne', hζ.ne', hN.ne'] <;> ring
  refine ⟨hTime, ?_⟩
  unfold fixedTubeSelfDiffusion
  rw [hTime]
  field_simp [hc.ne', ha.ne', hθ.ne', hζ.ne', hN.ne'] <;> ring

end Coelestis.SoftMatter
