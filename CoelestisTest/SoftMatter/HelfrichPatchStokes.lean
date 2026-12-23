import Coelestis.SoftMatter.HelfrichPatchStokes

/-!
# Tests for the local Gauss–Bonnet calculation

Non-vacuity: the flat patch with zero connection and constant right angle `θ = π/2`
satisfies `HelfrichPatch.Regular`, so `helfrich_patch_stokes` applies; its corner sum is
`2π`, giving total curvature plus turning equal to zero. Known answer: the flat patch has
zero integrated Gaussian curvature.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The flat square with orthogonal coordinate lines. -/
private noncomputable def flatPatch : HelfrichPatch :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Real.pi / 2, fun _ => 0⟩

private theorem flatPatch_regular : flatPatch.Regular := by
  refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, fun _ y => hasDerivAt_const y 0, fun x _ => hasDerivAt_const x 0,
    fun _ y => hasDerivAt_const y (Real.pi / 2), ?_⟩
  intro x _ y _
  change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
  constructor <;> linarith [Real.pi_pos]

/-- Known answer: zero integrated curvature density. -/
example : flatPatch.total = 0 := by simp [HelfrichPatch.total, flatPatch]

/-- Known answer: four right angles sum to `2π`. -/
private theorem flatPatch_corners : (∑ i, flatPatch.corner i) = 2 * Real.pi := by
  simp [Fin.sum_univ_four, HelfrichPatch.corner, flatPatch] <;> ring

/-- Non-vacuity: the Stokes identity on the flat patch. -/
example : flatPatch.total + (∑ i, ∫ t in (0 : ℝ)..1, flatPatch.turn i t) = 0 := by
  rw [helfrich_patch_stokes flatPatch flatPatch_regular, flatPatch_corners, sub_self]

/-! ### A patch with non-zero curvature density

Connection `A(x, y) = y` (so `∂y A = 1`), `B = 0`, right angles `θ = π/2`. The curvature density
`∂y A − ∂x B` is `1`, so the total is `1`; the only non-zero turning is `−A(1 − t, 1) = −1` on the
top edge. Stokes: `1 + (−1) = 2π − 2π`. -/

/-- The curved patch. -/
private noncomputable def shearPatch : HelfrichPatch :=
  ⟨fun z => z.2, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => Real.pi / 2, fun _ => 0⟩

private theorem shearPatch_regular : shearPatch.Regular := by
  refine ⟨continuous_snd, continuous_const, continuous_const, continuous_const,
    continuous_const, fun _ y => hasDerivAt_id y, fun x _ => hasDerivAt_const x 0,
    fun _ y => hasDerivAt_const y (Real.pi / 2), ?_⟩
  intro x _ y _
  change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
  constructor <;> linarith [Real.pi_pos]

open MeasureTheory in
/-- Known answer: the integrated curvature density of the curved patch is `1`. -/
private theorem shearPatch_total : shearPatch.total = 1 := by
  simp only [HelfrichPatch.total, shearPatch, sub_zero, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod]
  simp

/-- Known answer: the four corners are right angles. -/
private theorem shearPatch_corners : (∑ i, shearPatch.corner i) = 2 * Real.pi := by
  simp [Fin.sum_univ_four, HelfrichPatch.corner, shearPatch]
  ring

/-- Known answer, computed directly: the boundary turning integrals sum to `−1`. -/
private theorem shearPatch_turns : (∑ i, ∫ t in (0 : ℝ)..1, shearPatch.turn i t) = -1 := by
  simp [Fin.sum_univ_four, HelfrichPatch.turn, shearPatch]

/-- Headline on the curved patch: the theorem's right side `2π − 2π = 0` matches the direct
values `1 + (−1)`; equivalently it predicts the boundary turning `−1`. -/
example : (∑ i, ∫ t in (0 : ℝ)..1, shearPatch.turn i t) = -1 := by
  have h := helfrich_patch_stokes shearPatch shearPatch_regular
  rw [shearPatch_total, shearPatch_corners] at h
  linarith

example : shearPatch.total + (∑ i, ∫ t in (0 : ℝ)..1, shearPatch.turn i t) =
    (∑ i, shearPatch.corner i) - 2 * Real.pi := by
  rw [shearPatch_total, shearPatch_turns, shearPatch_corners]; ring

end Coelestis.SoftMatter
