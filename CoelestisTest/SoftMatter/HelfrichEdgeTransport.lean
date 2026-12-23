import Coelestis.SoftMatter.HelfrichEdgeTransport

/-!
# PS-20 · Tests for edge transport and vertex fans

* Edge lemmas: the reversed parametrization `s ↦ -(1 - s)` of the identity has derivative `1`,
  and the turn read off `u = id` against the unit conormal `1` is `1`.
* Witness for `helfrich_fan_total` and `helfrich_frame_energy`: the flat square torus. One
  quadrilateral patch with zero connection data and constant angle `θ = π/2`, two edges and one
  vertex at which all four right-angled corners meet. Sides `0, 2` and `1, 3` are glued in
  opposite directions; the tangents are constant, the turns vanish, and the conormal is `+1` on
  sides `0, 1` and `-1` on sides `2, 3`, so every hypothesis of the frame-energy theorem holds.
* Known answers: the four right angles at the vertex sum to `2π`, the Gaussian term of the flat
  patch is `0`, and the frame-energy theorem returns `κ · 2π · χ` with `χ = 1 - 2 + 1 = 0`.
-/

set_option autoImplicit false

open Finset
open scoped InnerProductSpace
open Coelestis.SoftMatter

namespace CoelestisTest.SoftMatter

example (t : ℝ) : deriv (fun s : ℝ => -(1-s)) t = 1 := by
  rw [helfrich_reverse_tangent (fun s : ℝ => s) _ (fun _ => rfl) (differentiable_id) t]
  simp

example : (⟪deriv (fun s : ℝ => s) 0, (1 : ℝ)⟫_ℝ) = 1 := by
  apply helfrich_read_turn (N := (0 : ℝ))
  · simpa using hasDerivAt_id' (0 : ℝ)
  · simp
  · simp

/-! ### The flat square torus -/

/-- A flat chart: zero connection data and right angles everywhere. -/
private noncomputable def flatPatch : HelfrichPatch where
  A _ := 0
  B _ := 0
  Ay _ := 0
  Bx _ := 0
  θ _ := Real.pi / 2
  θy _ := 0

private lemma flatPatch_regular : flatPatch.Regular := by
  refine ⟨continuous_const, continuous_const, continuous_const, continuous_const,
    continuous_const, ?_, ?_, ?_, ?_⟩
  · intro _ y
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 y
    exact hasDerivAt_const y 0
  · intro x _
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x
    exact hasDerivAt_const x 0
  · intro _ y
    show HasDerivAt (fun _ : ℝ => Real.pi / 2) 0 y
    exact hasDerivAt_const y _
  intro _ _ _ _
  show (0 : ℝ) < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
  constructor <;> linarith [Real.pi_pos]

private lemma flatPatch_corner (j : Fin 4) : flatPatch.corner j = Real.pi / 2 := by
  fin_cases j <;> simp [HelfrichPatch.corner, flatPatch] <;> ring

private lemma flatPatch_turn (j : Fin 4) (t : ℝ) : flatPatch.turn j t = 0 := by
  fin_cases j <;> simp [HelfrichPatch.turn, flatPatch]

/-- Known answer: the Gaussian term of the flat patch vanishes. -/
example : flatPatch.total = 0 := by
  simp [HelfrichPatch.total, flatPatch]

/-- The `i`-th corner around the single vertex. -/
private def torusIndex (i : ℕ) : Unit × Fin 4 := ((), ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩)

/-- Lifted ray angles `i · π/2`. -/
private noncomputable def torusAngle (i : ℕ) : ℝ := (i : ℝ) * (Real.pi / 2)

/-- The four corners of the square meet at the single vertex of the torus. -/
private noncomputable def torusFan (v : Unit) :
    HelfrichVertexFan (fun _ : Unit => flatPatch) (fun _ _ => ()) v where
  n := 4
  atIndex := torusIndex
  cover := by
    refine ⟨fun _ _ => show () = v from Subsingleton.elim _ _, ?_, ?_⟩
    · intro i hi j hj hij
      have hi' : i < 4 := by simpa using hi
      have hj' : j < 4 := by simpa using hj
      have h : i % 4 = j % 4 := congrArg (fun z : Unit × Fin 4 => (z.2 : ℕ)) hij
      rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at h
    · rintro ⟨⟨⟩, j⟩ -
      exact ⟨j.val, by simp, Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt j.isLt))⟩
  angle := torusAngle
  gap := by
    intro i _
    simp only [flatPatch_corner, torusAngle]
    push_cast
    ring
  winding := by
    simp only [torusAngle]
    push_cast
    ring

/-- Known answer (`helfrich_fan_total`): four right angles at one vertex make `2π`. -/
example :
    (∑ _f : Unit, ∑ j : Fin 4, if () = () then flatPatch.corner j else 0) = 2 * Real.pi :=
  helfrich_fan_total (torusFan ())

/-- Edge `0` glues side `0` to side `2`, edge `1` glues side `1` to side `3`. -/
private def torusSide : Fin 2 × Fin 2 ≃ Unit × Fin 4 where
  toFun z := ((), ![![0, 2], ![1, 3]] z.1 z.2)
  invFun w := (![(0, 0), (1, 0), (0, 1), (1, 1)] : Fin 4 → Fin 2 × Fin 2) w.2
  left_inv := by
    rintro ⟨e, k⟩
    fin_cases e <;> fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟩, j⟩
    fin_cases j <;> rfl

private lemma torusSide_apply (e k : Fin 2) : torusSide (e, k) = ((), ![![0, 2], ![1, 3]] e k) :=
  rfl

/-- Unit conormal: `+1` on sides `0, 1`, `-1` on the reversed sides `2, 3`. -/
private noncomputable def torusNu (z : Unit × Fin 4) (_t : ℝ) : ℝ := ![1, 1, -1, -1] z.2

/-- Witness and known answer for `helfrich_frame_energy`: on the flat torus every hypothesis
holds, and the theorem gives total Gaussian energy `κ · 2π · (1 - 2 + 1) = 0`. -/
example (κ : ℝ) : (∑ _f : Unit, κ * flatPatch.total) = 0 :=
  (helfrich_frame_energy (fun _ : Unit => flatPatch) (fun _ _ => ()) torusSide
    (fun _ => flatPatch_regular) torusFan (fun _ _ => (0 : ℝ)) torusNu (fun _ _ => (0 : ℝ))
    (fun z t => by simpa [flatPatch_turn] using hasDerivAt_const t (0 : ℝ))
    (fun z _ => by
      rcases z with ⟨⟨⟩, j⟩
      fin_cases j <;> simp [torusNu])
    (fun _ _ => by simp)
    (fun _ _ => by simp)
    (fun e _ => by fin_cases e <;> simp [torusSide_apply, torusNu])
    κ).trans (by norm_num)

/-! ### A curved square torus

Connection `A(x, y) = sin(2πy)` (curvature density `2π cos(2πy) ≠ 0`), `B = 0`, right angles.
`A` vanishes on `y = 0, 1`, so all edge turns are zero and the same tangents, conormals, gluing
and vertex fan as for the flat torus satisfy the hypotheses of `helfrich_frame_energy`, which
returns total Gaussian energy `κ · 2π · 0 = 0` for a patch whose curvature density is not zero. -/

private noncomputable def wavyPatch : HelfrichPatch where
  A z := Real.sin (2 * Real.pi * z.2)
  B _ := 0
  Ay z := 2 * Real.pi * Real.cos (2 * Real.pi * z.2)
  Bx _ := 0
  θ _ := Real.pi / 2
  θy _ := 0

private lemma wavyPatch_regular : wavyPatch.Regular := by
  refine ⟨by unfold wavyPatch; fun_prop, continuous_const, by unfold wavyPatch; fun_prop,
    continuous_const, continuous_const, ?_, ?_, ?_, ?_⟩
  · intro _ y
    show HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
      (2 * Real.pi * Real.cos (2 * Real.pi * y)) y
    have h := ((hasDerivAt_id' y).const_mul (2 * Real.pi)).sin
    convert h using 1
    ring
  · intro x _
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x
    exact hasDerivAt_const x 0
  · intro _ y
    show HasDerivAt (fun _ : ℝ => Real.pi / 2) 0 y
    exact hasDerivAt_const y _
  intro _ _ _ _
  show (0 : ℝ) < Real.pi / 2 ∧ Real.pi / 2 < Real.pi
  constructor <;> linarith [Real.pi_pos]

private lemma wavyPatch_corner (j : Fin 4) : wavyPatch.corner j = Real.pi / 2 := by
  fin_cases j <;> simp [HelfrichPatch.corner, wavyPatch] <;> ring

private lemma wavyPatch_turn (j : Fin 4) (t : ℝ) : wavyPatch.turn j t = 0 := by
  fin_cases j <;> simp [HelfrichPatch.turn, wavyPatch]

/-- Known answer: the curvature density is non-zero (`2π` on the line `y = 0`). -/
example : wavyPatch.Ay (0, 0) = 2 * Real.pi := by simp [wavyPatch]

private noncomputable def wavyFan (v : Unit) :
    HelfrichVertexFan (fun _ : Unit => wavyPatch) (fun _ _ => ()) v where
  n := 4
  atIndex := torusIndex
  cover := (torusFan v).cover
  angle := torusAngle
  gap := by
    intro i _
    simp only [wavyPatch_corner, torusAngle]
    push_cast
    ring
  winding := (torusFan v).winding

/-- Headline on the curved torus: every hypothesis of `helfrich_frame_energy` holds and the total
Gaussian energy is `κ · 2π · (1 − 2 + 1) = 0`, i.e. `∫∫ 2π cos(2πy) = 0`. -/
example (κ : ℝ) : (∑ _f : Unit, κ * wavyPatch.total) = 0 :=
  (helfrich_frame_energy (fun _ : Unit => wavyPatch) (fun _ _ => ()) torusSide
    (fun _ => wavyPatch_regular) wavyFan (fun _ _ => (0 : ℝ)) torusNu (fun _ _ => (0 : ℝ))
    (fun z t => by simpa [wavyPatch_turn] using hasDerivAt_const t (0 : ℝ))
    (fun z _ => by
      rcases z with ⟨⟨⟩, j⟩
      fin_cases j <;> simp [torusNu])
    (fun _ _ => by simp)
    (fun _ _ => by simp)
    (fun e _ => by fin_cases e <;> simp [torusSide_apply, torusNu])
    κ).trans (by norm_num)

end CoelestisTest.SoftMatter
