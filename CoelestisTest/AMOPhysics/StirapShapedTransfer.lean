import Coelestis.AMOPhysics.StirapShapedTransfer

/-! AM-19 · A resonant pulse pair with a nonconstant envelope and regular ratio, and an
explicit resonant solution that discharges every hypothesis of the AM-19 theorems. -/
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.AMOPhysics

-- θ = π t²/2, Ω = t and r = π. Both pulses vanish at the initial endpoint.
example (t : ℝ) : HasDerivAt (fun s : ℝ => Real.pi * s ^ 2 / 2) (Real.pi * t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul Real.pi).div_const 2).congr_deriv
  ring

example : Real.pi * (0 : ℝ) ^ 2 / 2 = 0 ∧ Real.pi * (1 : ℝ) ^ 2 / 2 = Real.pi / 2 := by
  simp

-- Constant ratio K = 0 gives the explicit error guarantee at A = 100π.
example : 2 * (0 + |Real.pi|) / (100 * Real.pi) = 1 / 50 := by
  rw [abs_of_pos Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  <;> ring

-- AM-19.3: at the endpoint θ(1) = π/2 the bare target population in
-- `stirap_detuned_target_limit` is the dark-state population.
example (dR dI bR bI : ℝ) :
    (-Real.sin (Real.pi / 2) * dR + Real.cos (Real.pi / 2) * bR) ^ 2 +
      (-Real.sin (Real.pi / 2) * dI + Real.cos (Real.pi / 2) * bI) ^ 2 = dR ^ 2 + dI ^ 2 := by
  simp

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
  rw [← add_div, div_eq_one_iff_eq (pow_pos (wF_pos A) 2).ne', wF_sq]
  ring

private theorem bSol_zero (A : ℝ) : bSol A 0 = 0 := by
  simp [bSol]

private theorem cSol_zero (A : ℝ) : cSol A 0 = 0 := by
  simp [cSol]

private theorem angle_deriv (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.pi / 2 * u) (Real.pi / 2 * 1) t :=
  (hasDerivAt_id' t).const_mul (Real.pi / 2)

/-! Bare amplitudes `x = d cos θ + b sin θ` and `y = b cos θ - d sin θ`. -/

private noncomputable def xSol (A t : ℝ) : ℝ :=
  dSol A t * Real.cos (Real.pi / 2 * t) + bSol A t * Real.sin (Real.pi / 2 * t)

private noncomputable def ySol (A t : ℝ) : ℝ :=
  bSol A t * Real.cos (Real.pi / 2 * t) - dSol A t * Real.sin (Real.pi / 2 * t)

private theorem xSol_deriv (A t : ℝ) :
    HasDerivAt (xSol A) (-A * 1 * Real.sin (Real.pi / 2 * t) * cSol A t) t := by
  have h : HasDerivAt
      (fun u : ℝ => dSol A u * Real.cos (Real.pi / 2 * u) +
        bSol A u * Real.sin (Real.pi / 2 * u))
      (-(Real.pi / 2 * 1) * bSol A t * Real.cos (Real.pi / 2 * t) +
          dSol A t * (-Real.sin (Real.pi / 2 * t) * (Real.pi / 2 * 1)) +
        ((Real.pi / 2 * 1 * dSol A t - A * 1 * cSol A t) * Real.sin (Real.pi / 2 * t) +
          bSol A t * (Real.cos (Real.pi / 2 * t) * (Real.pi / 2 * 1)))) t :=
    ((dSol_deriv A t).mul (angle_deriv t).cos).add ((bSol_deriv A t).mul (angle_deriv t).sin)
  exact h.congr_deriv (by ring)

private theorem ySol_deriv (A t : ℝ) :
    HasDerivAt (ySol A) (-A * 1 * Real.cos (Real.pi / 2 * t) * cSol A t) t := by
  have h : HasDerivAt
      (fun u : ℝ => bSol A u * Real.cos (Real.pi / 2 * u) -
        dSol A u * Real.sin (Real.pi / 2 * u))
      ((Real.pi / 2 * 1 * dSol A t - A * 1 * cSol A t) * Real.cos (Real.pi / 2 * t) +
          bSol A t * (-Real.sin (Real.pi / 2 * t) * (Real.pi / 2 * 1)) -
        (-(Real.pi / 2 * 1) * bSol A t * Real.sin (Real.pi / 2 * t) +
          dSol A t * (Real.cos (Real.pi / 2 * t) * (Real.pi / 2 * 1)))) t :=
    ((bSol_deriv A t).mul (angle_deriv t).cos).sub ((dSol_deriv A t).mul (angle_deriv t).sin)
  exact h.congr_deriv (by ring)

private theorem cSol_bare_deriv (A t : ℝ) :
    HasDerivAt (cSol A)
      (A * 1 * (Real.sin (Real.pi / 2 * t) * xSol A t + Real.cos (Real.pi / 2 * t) * ySol A t))
      t := by
  refine (cSol_deriv A t).congr_deriv ?_
  simp only [xSol, ySol]
  linear_combination (-A * bSol A t) * Real.sin_sq_add_cos_sq (Real.pi / 2 * t)

private theorem xSol_zero (A : ℝ) : xSol A 0 = 1 := by
  simp [xSol, dSol_zero, bSol_zero]

private theorem ySol_zero (A : ℝ) : ySol A 0 = 0 := by
  simp [ySol, dSol_zero, bSol_zero]

/-- Known answer: the bare amplitudes start in the initial state `(1, 0, 0)` and the
rotation frequency satisfies `w² = π²/4 + A²`. -/
example : xSol 10 0 = 1 ∧ ySol 10 0 = 0 ∧ wF 10 ^ 2 = Real.pi ^ 2 / 4 + 100 := by
  refine ⟨xSol_zero 10, ySol_zero 10, ?_⟩
  rw [wF_sq]
  ring

/-- `stirap_shaped_transfer` applied at `A = 10`, `K = 0`: the bare target population
misses one by at most `π/10`. -/
example : 0 ≤ 1 - ySol 10 1 ^ 2 ∧ 1 - ySol 10 1 ^ 2 ≤ 2 * (0 + |Real.pi / 2|) / 10 :=
  stirap_shaped_transfer (A := 10) (K := 0) (by norm_num)
    (fun _ => 1) (fun u => Real.pi / 2 * u) (fun _ => Real.pi / 2) (fun _ => 0)
    (xSol 10) (cSol 10) (ySol 10)
    (fun t _ => angle_deriv t) (fun t _ => hasDerivAt_const t _) (fun _ _ => abs_zero.le)
    (fun t _ => xSol_deriv 10 t) (fun t _ => cSol_bare_deriv 10 t) (fun t _ => ySol_deriv 10 t)
    (mul_zero _) (mul_one _) (xSol_zero 10) (cSol_zero 10) (ySol_zero 10)

/-- `stirap_shaped_limit` applied along `A n = n + 1`: unit transfer in the adiabatic limit. -/
example : Tendsto (fun n : ℕ => ySol ((n : ℝ) + 1) 1 ^ 2) atTop (𝓝 1) :=
  stirap_shaped_limit (K := 0) (fun n : ℕ => (n : ℝ) + 1) (fun n => Nat.cast_add_one_pos n)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun _ => 1) (fun u => Real.pi / 2 * u) (fun _ => Real.pi / 2) (fun _ => 0)
    (fun n => xSol ((n : ℝ) + 1)) (fun n => cSol ((n : ℝ) + 1)) (fun n => ySol ((n : ℝ) + 1))
    (fun t _ => angle_deriv t) (fun t _ => hasDerivAt_const t _) (fun _ _ => abs_zero.le)
    (fun n t _ => xSol_deriv ((n : ℝ) + 1) t) (fun n t _ => cSol_bare_deriv ((n : ℝ) + 1) t)
    (fun n t _ => ySol_deriv ((n : ℝ) + 1) t)
    (mul_zero _) (mul_one _) (fun n => xSol_zero ((n : ℝ) + 1))
    (fun n => cSol_zero ((n : ℝ) + 1)) (fun n => ySol_zero ((n : ℝ) + 1))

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

/-- `stirap_detuned_target_limit` (AM-19.3) applied along `A n = n + 1` with zero detuning:
the bare target population at the end of the pulse pair tends to one. -/
example : Tendsto (fun n : ℕ =>
      (-Real.sin (Real.pi / 2 * 1) * dSol ((n : ℝ) + 1) 1 +
          Real.cos (Real.pi / 2 * 1) * bSol ((n : ℝ) + 1) 1) ^ 2 +
        (-Real.sin (Real.pi / 2 * 1) * 0 + Real.cos (Real.pi / 2 * 1) * 0) ^ 2)
      atTop (𝓝 1) :=
  stirap_detuned_target_limit (K := 0) (L := 0) (fun n : ℕ => (n : ℝ) + 1)
    (fun n => Nat.cast_add_one_pos n)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun _ => 1) (fun u => Real.pi / 2 * u) (fun _ => Real.pi / 2) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun n => dSol ((n : ℝ) + 1)) (fun _ _ => 0) (fun n => bSol ((n : ℝ) + 1)) (fun _ _ => 0)
    (fun n => cSol ((n : ℝ) + 1)) (fun _ _ => 0)
    (fun t _ => angle_deriv t) (fun t _ => hasDerivAt_const t _)
    (fun t _ => hasDerivAt_const t _) (fun _ _ => resonant_ratio)
    (fun _ _ => abs_zero.le) (fun _ _ => resonant_L)
    (fun n t _ => dSol_deriv ((n : ℝ) + 1) t) (fun _ t _ => dI_deriv t)
    (fun n t _ => bSol_deriv ((n : ℝ) + 1) t) (fun n t _ => bI_deriv ((n : ℝ) + 1) t)
    (fun n t _ => cSol_deriv ((n : ℝ) + 1) t) (fun n t _ => cI_deriv ((n : ℝ) + 1) t)
    (mul_zero _) (mul_one _) (fun n => dSol_zero ((n : ℝ) + 1)) (fun _ => rfl)
    (fun n => bSol_zero ((n : ℝ) + 1)) (fun _ => rfl)
    (fun n => cSol_zero ((n : ℝ) + 1)) (fun _ => rfl)

end Coelestis.AMOPhysics
