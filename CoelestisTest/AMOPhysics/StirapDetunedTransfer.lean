import Coelestis.AMOPhysics.StirapDetunedTransfer

/-! AM-54 · Detuned shaped-pulse STIRAP: a regular detuned ratio profile, and an
explicit resonant solution that discharges every hypothesis of `stirap_detuned_transfer`. -/
set_option autoImplicit false
open Set Filter
namespace Coelestis.AMOPhysics

-- θ = πt²/2 and Ω = Δ = t give both ratios equal to π.
example (t : ℝ) : HasDerivAt (fun u : ℝ => Real.pi * u ^ 2 / 2) (Real.pi * t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul Real.pi).div_const 2).congr_deriv
  ring

example : ∃ s r Ω Δ : ℝ → ℝ,
    (∀ t, s t * Ω t = r t * Δ t) ∧ Δ 1 ≠ 0 :=
  ⟨fun _ => Real.pi, fun _ => Real.pi, id, id, fun _ => rfl, one_ne_zero⟩

-- The endpoint dark ray has unit target population.
example : (-Real.sin (Real.pi / 2) * (1 : ℝ)) ^ 2 +
    (-Real.sin (Real.pi / 2) * (0 : ℝ)) ^ 2 = 1 := by
  rw [Real.sin_pi_div_two]
  norm_num

/-! ### An explicit resonant solution

With `Ω ≡ 1`, `r ≡ π/2` and `θ t = π t / 2`, the resonant dark/bright/intermediate
amplitudes rotate rigidly about the axis `(A, 0, π/2)` with angular frequency
`w = √((π/2)² + A²)`. Starting from the dark state, the solution is explicit. -/

private noncomputable def wF (A : ℝ) : ℝ := Real.sqrt ((Real.pi / 2) ^ 2 + A ^ 2)

private theorem wF_sq (A : ℝ) : wF A ^ 2 = (Real.pi / 2) ^ 2 + A ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem wF_pos (A : ℝ) : 0 < wF A :=
  Real.sqrt_pos.mpr (by positivity)

private theorem wF_inv (A : ℝ) : wF A * (wF A)⁻¹ = 1 :=
  mul_inv_cancel₀ (wF_pos A).ne'

/-- Dark amplitude. -/
private noncomputable def dSol (A t : ℝ) : ℝ :=
  A ^ 2 / wF A ^ 2 + (Real.pi / 2) ^ 2 / wF A ^ 2 * Real.cos (wF A * t)

/-- Bright amplitude. -/
private noncomputable def bSol (A t : ℝ) : ℝ :=
  Real.pi / 2 / wF A * Real.sin (wF A * t)

/-- Intermediate-state amplitude. -/
private noncomputable def cSol (A t : ℝ) : ℝ :=
  A * (Real.pi / 2) / wF A ^ 2 * (1 - Real.cos (wF A * t))

private theorem dSol_deriv (A t : ℝ) :
    HasDerivAt (dSol A) (-(Real.pi / 2 * 1) * bSol A t) t := by
  have h : HasDerivAt
      (fun u : ℝ => A ^ 2 / wF A ^ 2 + (Real.pi / 2) ^ 2 / wF A ^ 2 * Real.cos (wF A * u))
      ((Real.pi / 2) ^ 2 / wF A ^ 2 * (-Real.sin (wF A * t) * (wF A * 1))) t :=
    (((hasDerivAt_id' t).const_mul (wF A)).cos.const_mul
      ((Real.pi / 2) ^ 2 / wF A ^ 2)).const_add (A ^ 2 / wF A ^ 2)
  refine h.congr_deriv ?_
  simp only [bSol]
  linear_combination
    (-(Real.pi / 2) ^ 2 * Real.sin (wF A * t) * (wF A)⁻¹) * wF_inv A

private theorem bSol_deriv (A t : ℝ) :
    HasDerivAt (bSol A) (Real.pi / 2 * 1 * dSol A t - A * 1 * cSol A t) t := by
  have h : HasDerivAt (fun u : ℝ => Real.pi / 2 / wF A * Real.sin (wF A * u))
      (Real.pi / 2 / wF A * (Real.cos (wF A * t) * (wF A * 1))) t :=
    ((hasDerivAt_id' t).const_mul (wF A)).sin.const_mul (Real.pi / 2 / wF A)
  refine h.congr_deriv ?_
  simp only [dSol, cSol]
  linear_combination
    (-(Real.pi / 2) * (wF A)⁻¹ * Real.cos (wF A * t) * wF A) * wF_inv A +
      (Real.pi / 2 * (wF A)⁻¹ ^ 2 * Real.cos (wF A * t)) * wF_sq A

private theorem cSol_deriv (A t : ℝ) :
    HasDerivAt (cSol A) (A * 1 * bSol A t + 0 * 0) t := by
  have h : HasDerivAt (fun u : ℝ => A * (Real.pi / 2) / wF A ^ 2 * (1 - Real.cos (wF A * u)))
      (A * (Real.pi / 2) / wF A ^ 2 * -(-Real.sin (wF A * t) * (wF A * 1))) t :=
    (((hasDerivAt_id' t).const_mul (wF A)).cos.const_sub 1).const_mul
      (A * (Real.pi / 2) / wF A ^ 2)
  refine h.congr_deriv ?_
  simp only [bSol]
  linear_combination (A * (Real.pi / 2) * (wF A)⁻¹ * Real.sin (wF A * t)) * wF_inv A

private theorem dSol_zero (A : ℝ) : dSol A 0 = 1 := by
  simp only [dSol, mul_zero, Real.cos_zero, mul_one]
  rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (wF_pos A).ne'), wF_sq]
  ring

private theorem bSol_zero (A : ℝ) : bSol A 0 = 0 := by
  simp [bSol]

private theorem cSol_zero (A : ℝ) : cSol A 0 = 0 := by
  simp [cSol]

private theorem angle_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.pi / 2 * u) (Real.pi / 2 * 1) t :=
  (hasDerivAt_id' t).const_mul (Real.pi / 2)

/-! The imaginary parts and the detuning vanish identically on this resonant solution. -/

private theorem dI_deriv (t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(Real.pi / 2 * 1) * 0) t :=
  (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)

private theorem bI_deriv (A t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (Real.pi / 2 * 1 * 0 - A * 1 * 0) t :=
  (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)

private theorem cI_deriv (A t : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) (A * 1 * 0 - 0 * cSol A t) t :=
  (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)

private theorem resonant_ratio : (0 : ℝ) * 1 = Real.pi / 2 * 0 := by ring

private theorem resonant_L : |(0 : ℝ)| + |0 * (Real.pi / 2 * 1)| ≤ 0 := by simp

/-- Known answer: the rotation frequency at coupling `A = 10` satisfies `w² = π²/4 + 100`. -/
example : wF 10 ^ 2 = Real.pi ^ 2 / 4 + 100 := by
  rw [wF_sq]
  ring

/-- AM-54 applied at coupling `A = 10` with `K = L = 0`: every hypothesis is discharged
by the explicit solution, giving a transfer error of at most `π/10`. -/
example :
    let P := (-Real.sin (Real.pi / 2 * 1) * dSol 10 1 +
        Real.cos (Real.pi / 2 * 1) * bSol 10 1) ^ 2 +
      (-Real.sin (Real.pi / 2 * 1) * 0 + Real.cos (Real.pi / 2 * 1) * 0) ^ 2
    0 ≤ 1 - P ∧ 1 - P ≤ 2 * (10 * (0 + |Real.pi / 2|) + 0 + |(0 : ℝ)|) / 10 ^ 2 :=
  stirap_detuned_transfer (A := 10) (K := 0) (L := 0) (by norm_num)
    (fun _ => 1) (fun u => Real.pi / 2 * u) (fun _ => Real.pi / 2) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)
    (dSol 10) (fun _ => 0) (bSol 10) (fun _ => 0) (cSol 10) (fun _ => 0)
    (fun t _ => angle_deriv t) (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (fun _ _ => resonant_ratio)
    (fun _ _ => abs_zero.le) (fun _ _ => resonant_L)
    (fun t _ => dSol_deriv 10 t) (fun t _ => dI_deriv t)
    (fun t _ => bSol_deriv 10 t) (fun t _ => bI_deriv 10 t)
    (fun t _ => cSol_deriv 10 t) (fun t _ => cI_deriv 10 t)
    (mul_zero _) (mul_one _) (dSol_zero 10) rfl (bSol_zero 10) rfl (cSol_zero 10) rfl

end Coelestis.AMOPhysics
