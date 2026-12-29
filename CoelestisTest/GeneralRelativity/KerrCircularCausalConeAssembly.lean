import CoelestisStatements.GeneralRelativity.KerrCircularCausalConeAssembly

/-!
# Kerr circular directions at an equatorial ergoregion point

At mass and spin parameter one and radius (3/2), the equator is off the axis and
the Boyer–Lindquist radial coefficient has positive Δ. The circular interval
is ([2/11,2/5]) and excludes zero. Its zero-axial-momentum center is (16/55).
-/

set_option autoImplicit false

open Lightlike Real Set

namespace Coelestis.GeneralRelativity

example :
    let y : Fin 4 → ℝ := ![0, 3 / 2, π / 2, 0]
    kerrFrameDraggingRate 1 1 y = 16 / 55 ∧
    kerrCircularAxialMomentum 1 1 y (16 / 55) = 0 ∧
    0 < kerrCircularMetricNorm 1 1 y 0 ∧
    ∀ Ω, kerrCircularMetricNorm 1 1 y Ω ≤ 0 ↔ Ω ∈ Icc (2 / 11) (2 / 5) := by
  intro y
  have hθ : y 2 ∈ Ioo 0 π := by
    change 0 < π / 2 ∧ π / 2 < π
    exact ⟨by positivity, by linarith [pi_pos]⟩
  have hΔ : 0 < kerrD 1 1 y := by norm_num [kerrD, y]
  have hRate : kerrFrameDraggingRate 1 1 y = 16 / 55 := by
    norm_num [kerrFrameDraggingRate, kerrMetric, kerrS, y]
  have hWidth : kerrCircularAngularHalfWidth 1 1 y = 6 / 55 := by
    norm_num [kerrCircularAngularHalfWidth, kerrMetric, kerrS, kerrD, y, Real.sqrt_div]
  have hCone := kerr_circular_exterior_causal_cone (M := 1) (a := 1)
    (y := y) (by norm_num) (by norm_num [y]) hθ hΔ
  refine ⟨hRate, (hCone.2.1 _).2 hRate.symm, ?_, ?_⟩
  · norm_num [kerrCircularMetricNorm, kerrCircularDirection, Fin.sum_univ_four, kerrMetric, kerrS, y]
  · intro Ω
    have h := hCone.1 Ω
    change kerrCircularMetricNorm 1 1 y Ω ≤ 0 ↔ Ω ∈ Icc
      (kerrFrameDraggingRate 1 1 y - kerrCircularAngularHalfWidth 1 1 y)
      (kerrFrameDraggingRate 1 1 y + kerrCircularAngularHalfWidth 1 1 y) at h
    rw [hRate, hWidth] at h
    norm_num at h
    exact h

end Coelestis.GeneralRelativity
