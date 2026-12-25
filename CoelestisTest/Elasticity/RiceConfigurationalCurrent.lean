import Coelestis.Elasticity.RiceConfigurationalCurrent

set_option autoImplicit false

namespace Coelestis.Elasticity

example : riceCurrent 5 (fun _ j => if j = 0 then 2 else 0) (fun _ => 1) 0 = 1 := by
  norm_num [riceCurrent, Fin.sum_univ_two]

example :
    ∃ qx qy : ℝ, qx + qy = 0 ∧
      HasDerivAt (fun _ : ℝ => riceCurrent 5 (fun _ j => if j = 0 then 2 else 0)
        (fun _ => 1) 0) qx 0 ∧
      HasDerivAt (fun _ : ℝ => riceCurrent 5 (fun _ j => if j = 0 then 2 else 0)
        (fun _ => 1) 1) qy 0 := by
  apply rice_current_divergence_zero (Wx := 0) (ds := fun _ _ => 0) (dux := fun _ _ => 0)
    (W := fun _ _ => 5) (stress := fun _ j _ => if j = 0 then 2 else 0) (ux := fun _ _ _ => 1)
  · exact hasDerivAt_const 0 5
  · intro i j
    exact hasDerivAt_const 0 _
  · intro i j
    exact hasDerivAt_const 0 1
  · intros
    rfl
  · intro i
    norm_num
  · simp

/-! ### A witness with nonzero derivatives

Encoding of `rice_current_divergence_zero`: `stress i 0`, `ux i 0` and `W 0` are sampled along
the horizontal line through the point, `stress i 1` and `ux i 1` along the vertical line, both
parametrized so that the point sits at parameter `t`; `ux i j` is the `x`-derivative `∂₀uᵢ`
and `dux i j` its derivative along line `j` (mixed partials commuted). `W 1` is not used.

Take the point `(1, 1)`, `t = 1`, displacement `u₀ = (x² − y²)/2`, `u₁ = 0`, and the
(anisotropic but homogeneous) energy `W = ½ ∑ (∂ⱼuᵢ)²` with `σᵢⱼ = ∂ⱼuᵢ`. Since `u₀` is
harmonic, equilibrium holds. Then `σ₀₀ = x`, `σ₀₁ = −y`, `W = (x² + y²)/2`, and the current
is `J₀ = (y² − x²)/2`, `J₁ = x y`, so `∂ₓJ₀ = −1` and `∂ᵧJ₁ = 1` at the point. -/

private def riceStress (i j : Fin 2) (s : ℝ) : ℝ :=
  if i = 0 then (if j = 0 then s else -s) else 0

private def riceUx (i j : Fin 2) (s : ℝ) : ℝ :=
  if i = 0 then (if j = 0 then s else 1) else 0

private noncomputable def riceW (_j : Fin 2) (s : ℝ) : ℝ := (s ^ 2 + 1) / 2

example :
    ∃ qx qy : ℝ, qx + qy = 0 ∧ qx = -1 ∧ qy = 1 ∧
      HasDerivAt (fun s => riceCurrent (riceW 0 s) (fun i j => riceStress i j s)
        (fun i => riceUx i 0 s) 0) qx 1 ∧
      HasDerivAt (fun s => riceCurrent (riceW 1 s) (fun i j => riceStress i j s)
        (fun i => riceUx i 1 s) 1) qy 1 := by
  obtain ⟨qx, qy, hSum, hx, hy⟩ := rice_current_divergence_zero (W := riceW)
    (stress := riceStress) (ux := riceUx) (t := 1) (Wx := 1)
    (ds := fun i j => if i = 0 then (if j = 0 then 1 else -1) else 0)
    (dux := fun i j => if i = 0 then (if j = 0 then 1 else 0) else 0)
    (by
      show HasDerivAt (fun s : ℝ => (s ^ 2 + 1) / 2) 1 1
      have h := ((hasDerivAt_pow 2 (1 : ℝ)).add_const 1).div_const 2
      convert h using 1
      norm_num)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [riceStress]
      · exact hasDerivAt_id' 1
      · exact (hasDerivAt_id' 1).neg
      all_goals exact hasDerivAt_const _ _)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [riceUx]
      · exact hasDerivAt_id' 1
      all_goals exact hasDerivAt_const _ _)
    (by intro i; fin_cases i <;> simp [riceUx])
    (by intro i; fin_cases i <;> simp)
    (by simp [Fin.sum_univ_two, riceStress])
  have hJ₀ : (fun s => riceCurrent (riceW 0 s) (fun i j => riceStress i j s)
      (fun i => riceUx i 0 s) 0) = fun s : ℝ => (1 - s ^ 2) / 2 := by
    funext s
    simp [riceCurrent, Fin.sum_univ_two, riceStress, riceUx, riceW]
    ring
  have hJ₁ : (fun s => riceCurrent (riceW 1 s) (fun i j => riceStress i j s)
      (fun i => riceUx i 1 s) 1) = fun s : ℝ => s := by
    funext s
    simp [riceCurrent, Fin.sum_univ_two, riceStress, riceUx]
  have hdx : HasDerivAt (fun s : ℝ => (1 - s ^ 2) / 2) (-1) 1 := by
    have h := ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).div_const 2
    convert h using 1
    norm_num
  have hqx : qx = -1 := (hJ₀ ▸ hx).unique hdx
  have hqy : qy = 1 := (hJ₁ ▸ hy).unique (hasDerivAt_id' 1)
  exact ⟨qx, qy, hSum, hqx, hqy, hx, hy⟩

end Coelestis.Elasticity

/-!
Tests for `EA38RiceCurrentPlaneFields` (EA-38).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Known answer: the displacement `u = (x, x)` has `∂₀u₀ = 1` and `∂₁u₀ = 0`. -/
example : displacementGradient (fun _ => Prod.fst) ((3 : ℝ), (4 : ℝ)) 0 0 = 1 := by
  simp [displacementGradient, planeBasis, fderiv_fst]

example : displacementGradient (fun _ => Prod.fst) ((3 : ℝ), (4 : ℝ)) 0 1 = 0 := by
  simp [displacementGradient, planeBasis, fderiv_fst]

/-- Non-vacuity: the displacement `u = (x, x)` with the energy `W(H) = H₀₀`
(stress `S₀₀ = 1`, all other components zero) meets every hypothesis. -/
example :
    ∑ j, fderiv ℝ (riceCurrentField (fun H => H 0 0)
      (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0) (fun _ => Prod.fst) j)
      ((3 : ℝ), (4 : ℝ)) (planeBasis j) = 0 := by
  refine rice_current_field_divergence_zero (fun _ => Prod.fst) (fun H => H 0 0)
    (fun _ i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0) ((3 : ℝ), (4 : ℝ))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) 0))
    (fun _ => contDiffAt_fst) ?_ ?_ (fun _ _ => differentiableAt_const _) ?_
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) 0)).hasFDerivAt
  · intro K
    simp [Fin.sum_univ_two]
  · intro i
    simp

end Coelestis.Elasticity
