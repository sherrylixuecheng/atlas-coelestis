import Coelestis.Elasticity.RiceOpenCrackStrip

/-! EA-23 tests: a Cartesian strip with a nonzero, non-constant current component.

The strip is the identity chart, `U = (1, 0)`, `V = (0, 1)`, with `P(t, s) = s + 2` and
`Q = 0`. The local jet holds with `a = 0`, `b = 1`, `c = 0`. On both crack faces the
second-column stress vanishes, so the face current is zero while the bulk stress and
displacement gradient are nonzero. Both contour integrals equal `5/2`. -/

set_option autoImplicit false

open Set Filter Topology
open MeasureTheory
namespace Coelestis.Elasticity

example (W : ℝ) (u : Fin 2 → ℝ) :
    riceCurrent W (fun _ j => if j = 0 then 2 else 0) u 1 = 0 :=
  rice_current_crack_face_zero W u (by simp)

example : (∫ _s in (0 : ℝ)..1, (3 : ℝ) * 1 - 0 * 2) = 3 := by norm_num

private def stripP : ℝ × ℝ → ℝ := fun z => z.2 + 2
private def stripQ : ℝ × ℝ → ℝ := fun _ => 0
private def stripU : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)
private def stripV : ℝ × ℝ → ℝ × ℝ := fun _ => (0, 1)

/-- A traction-free face stress: the second column vanishes, the first does not. -/
private def faceStress : Fin 2 → Fin 2 → ℝ := fun _ j => if j = 0 then 3 else 0

/-- Known answer: the bulk current component `W - Σᵢ σᵢ₀ uᵢ = 2 - (3·1 + 3·4) = -13`,
while the face component vanishes. -/
example : riceCurrent 2 faceStress ![1, 4] 0 = -13 ∧ riceCurrent 2 faceStress ![1, 4] 1 = 0 := by
  constructor
  · norm_num [riceCurrent, faceStress, Fin.sum_univ_two]
  · exact rice_current_crack_face_zero 2 ![1, 4] (fun _ => by simp [faceStress])

/-- Known answer: the contour integral at `t = 0` is `∫₀¹ (s + 2) ds = 5/2`. -/
example : (∫ s in (0 : ℝ)..1,
    stripP (0, s) * (stripV (0, s)).2 - stripQ (0, s) * (stripV (0, s)).1) = 5 / 2 := by
  have hShift : (∫ s in (0 : ℝ)..1, s + 2) = ∫ s in (0 : ℝ) + 2..1 + 2, s :=
    intervalIntegral.integral_comp_add_right (fun x : ℝ => x) 2
  simp only [stripP, stripQ, stripV, mul_one, zero_mul, sub_zero]
  rw [hShift, integral_id]
  norm_num

/-- Non-vacuity witness: every hypothesis of `rice_open_crack_strip` is discharged. -/
example : (∫ s in (0 : ℝ)..1,
      stripP (0, s) * (stripV (0, s)).2 - stripQ (0, s) * (stripV (0, s)).1) =
    ∫ s in (0 : ℝ)..1, stripP (1, s) * (stripV (1, s)).2 - stripQ (1, s) * (stripV (1, s)).1 :=
  rice_open_crack_strip stripP stripQ stripU stripV
    (fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun z => hasFDerivAt_snd.add_const 2)
    (fun z => hasFDerivAt_const 0 z)
    (fun z => hasFDerivAt_const (1, 0) z)
    (fun z => hasFDerivAt_const (0, 1) z)
    (fun _ => by simp)
    (fun _ => ⟨0, 1, 0, by simp [stripU], by simp [stripV], by simp [stripU],
      by simp [stripV]⟩)
    (fun _ _ _ => ⟨rfl, 2, faceStress, ![1, 4],
      (rice_current_crack_face_zero 2 ![1, 4] (fun _ => by simp [faceStress])).symm,
      fun _ => by simp [faceStress]⟩)

end Coelestis.Elasticity

/-!
## Tests for EA-23.2 · J-integral on contours between flat traction-free faces

1. **The hypotheses can hold together with a nonzero field**: the displacement `u = (x, x)` with
   energy `W(H) = H₀₀` (stress `S₀₀ = 1`, all other components zero, so the faces `y = 0` and
   `y = 1` are traction-free) and the identity strip satisfies every hypothesis of
   `rice_elastic_notch_strip`.
2. **Known answer** for the current: uniaxial stress `σ₀₀ = 1` parallel to the faces with
   `W = 1/2` and `∂ₓu = (1, 0)` gives `P₀ = W − σ₀₀ ∂ₓu₀ = −1/2` and `P₁ = 0`.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.RiceElasticNotchStripTest

open Coelestis.Elasticity

/-- The linear energy `W(H) = H₀₀` as a continuous linear map. -/
noncomputable def testEnergyCLM : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) 0)

/-- Test 1: the hypotheses hold together for `u = (x, x)`, `W(H) = H₀₀` and the identity strip. -/
example : (∫ s in (0 : ℝ)..1,
      riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 0 (id ((0 : ℝ), s)) * (fderiv ℝ id ((0 : ℝ), s) (0, 1)).2 -
        riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 1 (id ((0 : ℝ), s)) * (fderiv ℝ id ((0 : ℝ), s) (0, 1)).1) =
    ∫ s in (0 : ℝ)..1,
      riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 0 (id ((1 : ℝ), s)) * (fderiv ℝ id ((1 : ℝ), s) (0, 1)).2 -
        riceCurrentField (fun H => H 0 0) (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
          (fun _ => Prod.fst) 1 (id ((1 : ℝ), s)) * (fderiv ℝ id ((1 : ℝ), s) (0, 1)).1 := by
  refine rice_elastic_notch_strip (fun _ => Prod.fst) (fun H => H 0 0)
    (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0) (fun _ => testEnergyCLM) id
    contDiff_id (fun _ _ => contDiffAt_fst) (fun _ => testEnergyCLM.hasFDerivAt) ?_
    (fun _ _ _ => differentiableAt_const _) ?_ ?_
  · intro _ K
    simp [testEnergyCLM, Fin.sum_univ_two]
  · intro _ i
    simp
  · intro t s _
    exact ⟨by simp, fun i => by simp⟩

/-- Test 2a: `P₀ = W − σ₀₀ ∂ₓu₀ = 1/2 − 1 = −1/2` for uniaxial stress parallel to the faces. -/
example : riceCurrent (1 / 2) (fun i j => if i = 0 ∧ j = 0 then 1 else 0) ![1, 0] 0 = -1 / 2 := by
  norm_num [riceCurrent, Fin.sum_univ_two]

/-- Test 2b: the normal current `P₁` vanishes for the same traction-free state. -/
example : riceCurrent (1 / 2) (fun i j => if i = 0 ∧ j = 0 then 1 else 0) ![1, 0] 1 = 0 := by
  norm_num [riceCurrent, Fin.sum_univ_two]

end Coelestis.Elasticity.RiceElasticNotchStripTest
