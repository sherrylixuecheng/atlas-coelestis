import Coelestis.NuclearPhysics.Yukawa

/-!
# Tests for NP-05 · Yukawa potential

1. **The hypotheses of `yukawa_unique` can hold together**: for `m = 1` and `g = 1`, the Yukawa
   potential itself, with `v(s) = −e^{−s}/(4π)`, satisfies them, so the uniqueness theorem is
   not vacuous.
2. **Known answer**: with `g = 4π`, `m = 1`, `φ(1) = e^{−1}`, and in the massless case
   `φ(2) = 1/2`.
3. **Known answer for the three-dimensional field equation**: at the unit vector `e₀` of `ℝ³`,
   `Δφ(e₀) = m² φ(1) = e^{−1}` for `g = 4π`, `m = 1`.
-/

namespace Coelestis.NuclearPhysics.Test

open Real Filter Topology InnerProductSpace Laplacian

/-- Test 1: the Yukawa potential satisfies the hypotheses of the uniqueness theorem. -/
example : ∃ φ v : ℝ → ℝ, (∀ r, 0 < r → HasDerivAt (fun s => s * φ s) (v r) r) ∧
    (∀ r, 0 < r → HasDerivAt v ((1 : ℝ) ^ 2 * (r * φ r)) r) ∧ Tendsto φ atTop (𝓝 0) := by
  refine ⟨yukawa 1 1, fun s => -(1 / (4 * π)) * Real.exp (-(1 * s)), fun r hr => ?_,
    fun r hr => ?_, tendsto_yukawa 1 one_pos⟩
  · have hd : HasDerivAt (fun s => 1 / (4 * π) * Real.exp (-(1 * s)))
        (1 / (4 * π) * (Real.exp (-(1 * r)) * -(1 * 1))) r :=
      (((hasDerivAt_id r).const_mul 1).neg.exp).const_mul _
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [lt_mem_nhds hr] with s hs
    simp only [yukawa]
    field_simp
  · have hd : HasDerivAt (fun s => -(1 / (4 * π)) * Real.exp (-(1 * s)))
        (-(1 / (4 * π)) * (Real.exp (-(1 * r)) * -(1 * 1))) r :=
      (((hasDerivAt_id r).const_mul 1).neg.exp).const_mul _
    refine hd.congr_deriv ?_
    simp only [yukawa]
    field_simp

/-- Test 2: `φ(1) = e^{−1}` for `g = 4π`, `m = 1`. -/
example : yukawa (4 * π) 1 1 = Real.exp (-1) := by
  simp only [yukawa]; field_simp

/-- Test 2: the Coulomb case `g = 4π`, `m = 0` gives `φ(2) = 1/2`. -/
example : yukawa (4 * π) 0 2 = 1 / 2 := by
  rw [yukawa_zero_mass]; field_simp

/-- Test 3: at the unit vector `e₀ ∈ ℝ³`, `Δφ(e₀) = e^{−1}` for `g = 4π`, `m = 1`. -/
example : Δ (fun y : EuclideanSpace ℝ (Fin 3) => yukawa (4 * π) 1 ‖y‖)
    (EuclideanSpace.single 0 1) = Real.exp (-1) := by
  have hx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
    simp at this
  have h := yukawa_laplacian_kleinGordon (4 * π) 1 hx
  have hn : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [hn] at h
  have h1 : yukawa (4 * π) 1 1 = Real.exp (-1) := by simp only [yukawa]; field_simp
  rw [h1] at h
  linarith

end Coelestis.NuclearPhysics.Test
