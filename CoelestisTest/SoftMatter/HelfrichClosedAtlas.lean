import Coelestis.SoftMatter.HelfrichClosedAtlas

open Coelestis.SoftMatter

private noncomputable def flat : HelfrichPatch :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => Real.pi/2, fun _ => 0⟩

private def sides : (Fin 2 × Fin 2) ≃ (Unit × Fin 4) where
  toFun := fun z => ((), ⟨z.1.val + 2*z.2.val, by omega⟩)
  invFun := fun z => (⟨z.2.val % 2, by omega⟩, ⟨z.2.val / 2, by omega⟩)
  left_inv := by decide
  right_inv := by decide

example : sides (0,1) = ((),2) ∧ sides (1,1) = ((),3) := by decide

-- One square with opposite sides identified and a single vertex.
example (κ : ℝ) : (∑ _ : Unit, κ * flat.total) = 0 := by
  have hp : flat.Regular := by
    refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
      continuous_const, fun _ y => hasDerivAt_const y 0, fun x _ => hasDerivAt_const x 0,
      fun _ y => hasDerivAt_const y (Real.pi/2), ?_⟩
    intro x _ y _
    change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
    constructor <;> linarith [Real.pi_pos]
  have h := helfrich_closed_patch_energy (fun _ : Unit => flat) (fun _ _ => ())
    sides (fun _ => hp) (by
      intro v
      cases v
      simp [Fin.sum_univ_four, HelfrichPatch.corner, flat]
      <;> ring) (by
      intro e t
      have hz (j : Fin 4) (x : ℝ) : flat.turn j x = 0 := by
        fin_cases j <;> simp [flat, HelfrichPatch.turn]
      simp [hz]) κ
  convert h using 1
  norm_num


/-! ### A curved square torus

Connection `A(x, y) = sin(2πy)` with `∂y A = 2π cos(2πy)`, `B = 0`, right angles. The curvature
density `2π cos(2πy)` is non-zero, but `A` vanishes on the edges `y = 0` and `y = 1`, so every
turning rate is zero and the gluing holds; the theorem then gives total Gaussian energy
`κ · 2π · (1 − 2 + 1) = 0`, i.e. `∫∫ 2π cos(2πy) = 0` on the unit square. -/

private noncomputable def wavy : HelfrichPatch :=
  ⟨fun z => Real.sin (2 * Real.pi * z.2), fun _ => 0,
    fun z => 2 * Real.pi * Real.cos (2 * Real.pi * z.2), fun _ => 0, fun _ => Real.pi / 2,
    fun _ => 0⟩

private theorem wavy_regular : wavy.Regular := by
  refine ⟨by unfold wavy; fun_prop, continuous_const, by unfold wavy; fun_prop, continuous_const,
    continuous_const, fun _ y => ?_, fun x _ => hasDerivAt_const x 0,
    fun _ y => hasDerivAt_const y (Real.pi / 2), ?_⟩
  · change HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * y)) y
    have h := ((hasDerivAt_id' y).const_mul (2 * Real.pi)).sin
    convert h using 1
    simp; ring
  · intro x _ y _
    change 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
    constructor <;> linarith [Real.pi_pos]

private theorem wavy_turn (j : Fin 4) (t : ℝ) : wavy.turn j t = 0 := by
  fin_cases j <;> simp [wavy, HelfrichPatch.turn]

/-- Known answer: the curvature density is non-zero (it is `2π` at `y = 0`). -/
example : wavy.Ay (0, 0) = 2 * Real.pi := by simp [wavy]

/-- Headline on the curved torus: the total Gaussian energy is `κ · 2π · χ = 0`. -/
example (κ : ℝ) : (∑ _ : Unit, κ * wavy.total) = 0 := by
  have h := helfrich_closed_patch_energy (fun _ : Unit => wavy) (fun _ _ => ())
    sides (fun _ => wavy_regular) (by
      intro v
      cases v
      simp [Fin.sum_univ_four, HelfrichPatch.corner, wavy]
      ring) (by
      intro e t
      simp [wavy_turn]) κ
  convert h using 1
  norm_num
