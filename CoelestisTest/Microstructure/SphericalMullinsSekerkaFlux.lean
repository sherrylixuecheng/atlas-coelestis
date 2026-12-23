import Coelestis.Microstructure.SphericalMullinsSekerkaFlux

open Coelestis.Microstructure
open scoped Topology

-- Equal capillary and far concentrations give the constant exterior field.
example : ∀ r : ℝ, r ≥ 1 → (fun _ : ℝ => (2 : ℝ)) r = 2 + (2 * 1 / 1 - 2) * 1 / r := by
  apply mullinsSekerka_radial_solution (fun _ => 2) 1 1 2 (by norm_num)
  · exact differentiable_const _
  · intro r _
    simpa using (hasDerivAt_const r (0 : ℝ))
  · norm_num
  · exact tendsto_const_nhds

-- At unit radius with zero capillary coefficient and unit driving, the velocity coefficient is 1.
example : HasDerivAt (fun r : ℝ => 1 + (2 * 0 / 1 - 1) * 1 / r) 1 1 := by
  norm_num at ⊢; simpa using mullinsSekerka_radial_boundary_derivative 1 0 1 (by norm_num)

-- Non-zero capillarity: `R = 2`, `Γ = 3`, `Δ = 1`. The exterior field is `1 + 4/r` and its radial
-- slope at the interface is `(Δ − 2Γ/R)/R = (1 − 3)/2 = −1`.
example : HasDerivAt (fun r : ℝ => 1 + (2 * 3 / 2 - 1) * 2 / r) (-1) 2 := by
  have h := mullinsSekerka_radial_boundary_derivative 2 3 1 (by norm_num)
  norm_num at h ⊢
  exact h

/-! Nondegenerate witness for `mullinsSekerka_radial_solution` with `R = 1`, `Γ = 1`, `Δ = 0`:
the Coulomb profile `2 / r` outside the sphere, continued inside by its tangent line `4 - 2r` so
that it is differentiable on the whole line. -/

open Set

private noncomputable def msProfile (x : ℝ) : ℝ := if 1 ≤ x then 2 / x else 4 - 2 * x

private theorem msProfile_of_ge {x : ℝ} (hx : 1 ≤ x) : msProfile x = 2 / x := by
  simp [msProfile, hx]

private theorem msProfile_of_lt {x : ℝ} (hx : x < 1) : msProfile x = 4 - 2 * x := by
  simp [msProfile, not_le.2 hx]

private theorem coulomb_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => 2 / y) (-2 / x ^ 2) x :=
  ((hasDerivAt_const x (2 : ℝ)).fun_div (hasDerivAt_id' x) hx).congr_deriv (by ring)

private theorem msProfile_hasDerivAt_gt {x : ℝ} (hx : 1 < x) :
    HasDerivAt msProfile (-2 / x ^ 2) x :=
  (coulomb_hasDerivAt (lt_trans one_pos hx).ne').congr_of_eventuallyEq
    (Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy => msProfile_of_ge (le_of_lt hy))

private theorem tangent_hasDerivAt (x : ℝ) : HasDerivAt (fun y : ℝ => 4 - 2 * y) (-2) x := by
  simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub 4

private theorem msProfile_differentiable : Differentiable ℝ msProfile := by
  intro x
  rcases lt_trichotomy x 1 with hx | rfl | hx
  · exact ((tangent_hasDerivAt x).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy => msProfile_of_lt hy)).differentiableAt
  · have hR : HasDerivWithinAt msProfile (-2) (Ici 1) 1 :=
      ((coulomb_hasDerivAt one_ne_zero).hasDerivWithinAt (s := Ici 1)).congr
        (fun y hy => msProfile_of_ge hy) (msProfile_of_ge le_rfl) |>.congr_deriv (by norm_num)
    have hL : HasDerivWithinAt msProfile (-2) (Iic 1) 1 :=
      ((tangent_hasDerivAt 1).hasDerivWithinAt (s := Iic 1)).congr
        (fun y hy => by
          rcases (show y < 1 ∨ y = 1 from lt_or_eq_of_le hy) with hlt | rfl
          · exact msProfile_of_lt hlt
          · rw [msProfile_of_ge le_rfl]; norm_num)
        (by rw [msProfile_of_ge le_rfl]; norm_num)
    have h := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    exact h.differentiableAt
  · exact (msProfile_hasDerivAt_gt hx).differentiableAt

example : ∀ r ≥ (1 : ℝ), msProfile r = 0 + (2 * 1 / 1 - 0) * 1 / r := by
  refine mullinsSekerka_radial_solution msProfile 1 1 0 one_pos msProfile_differentiable
    (fun r hr => ?_) (by rw [msProfile_of_ge le_rfl]; norm_num) ?_
  · refine (hasDerivAt_const r (-2 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hr) fun x hx => ?_)
    have hx0 : x ≠ 0 := (lt_trans one_pos (show (1 : ℝ) < x from hx)).ne'
    show x ^ 2 * deriv msProfile x = -2
    rw [(msProfile_hasDerivAt_gt hx).deriv]
    field_simp
  · exact (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := (2 : ℝ))) Filter.tendsto_id).congr'
      (Filter.mem_of_superset (Filter.Ici_mem_atTop 1) fun x hx => (msProfile_of_ge hx).symm)
