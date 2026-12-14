import Coelestis.ClassicalMechanics.HamiltonJacobi

/-!
# CM-08 · Tests for the Hamilton–Jacobi equation and Jacobi's theorem

Free particle of positive mass `m > 0` in `ℝⁿ`: `H(q, p, t) = p · p / (2m)` and the complete integral
`S(q, α, t) = α · q − (α · α) t / (2m)`.

1. **Known answers** for the definitions: `∇_q S = α`, `∇_α S = q − (t/m) α`,
   `∂S/∂t = −α · α / (2m)`, mixed Hessian `= 1` (identity matrix), `∂H/∂p = p / m`, `∂H/∂q = 0`.
2. **The hypotheses can hold together** (the statements are not vacuous): `S` is a complete
   integral of the free-particle Hamilton–Jacobi equation, and `H` is differentiable.
3. **Jacobi's theorem gives straight lines**: the curve `q(t) = β + (t/m) α` keeps `∇_α S = β`,
   so Jacobi's theorem yields `q̇ = ∂H/∂p = α / m` with constant momentum `p = α`
   (`ṗ = −∂H/∂q = 0`), and the action rate `p · q̇ − H = α · α / (2m)` (the kinetic energy,
   i.e. the free Lagrangian).
-/

namespace Coelestis.ClassicalMechanics.HamiltonJacobiTest

open Matrix Coelestis.ClassicalMechanics

variable {n : ℕ}

/-- Free-particle Hamiltonian `p · p / (2m)`. -/
noncomputable def freeH (m : ℝ) (_q p : Fin n → ℝ) (_t : ℝ) : ℝ := (p ⬝ᵥ p) / (2 * m)

/-- Free-particle complete integral `α · q − (α · α) t / (2m)`. -/
noncomputable def freeS (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) : ℝ :=
  α ⬝ᵥ q - (α ⬝ᵥ α) * t / (2 * m)

private lemma hasFDerivAt_dot (c x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => c ⬝ᵥ y)
      (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  have h : HasFDerivAt (fun y : Fin n → ℝ => ∑ i, c i * y i)
      (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).const_mul (c i)
  exact h

private lemma dot_single (c : Fin n → ℝ) (j : Fin n) :
    (∑ i, c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
      (Pi.single j 1) = c j := by
  simp [Pi.single_apply]

private lemma hasFDerivAt_selfDot (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y ⬝ᵥ y)
      (∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℝ) i x) (hasFDerivAt_apply (𝕜 := ℝ) i x))
  have hfun : (fun y : Fin n → ℝ => y ⬝ᵥ y) = fun y => ∑ i, y i * y i := by
    funext y; rfl
  rw [hfun]
  convert h using 1
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, add_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Test 1: known answers -/

theorem freeS_gradFst (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) : gradFst (freeS m) q α t = α := by
  funext j
  have h := (hasFDerivAt_dot α q).sub_const ((α ⬝ᵥ α) * t / (2 * m))
  simp only [gradFst, freeS]
  rw [h.fderiv, dot_single]

theorem freeS_gradSnd {m : ℝ} (hm : m ≠ 0) (q α : Fin n → ℝ) (t : ℝ) :
    gradSnd (freeS m) q α t = q - (t / m) • α := by
  funext j
  have h := ((hasFDerivAt_dot q α).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun y => dotProduct_comm y q)).sub ((hasFDerivAt_selfDot α).mul_const (t / (2 * m)))
  have hfun : (fun α' => freeS m q α' t) =
      fun α' => α' ⬝ᵥ q - (α' ⬝ᵥ α') * (t / (2 * m)) := by
    funext α'; simp only [freeS]; ring
  have h' : HasFDerivAt (fun α' : Fin n → ℝ => α' ⬝ᵥ q - (α' ⬝ᵥ α') * (t / (2 * m))) _ α := h
  simp only [gradSnd, hfun]
  rw [h'.fderiv]
  simp only [sub_apply, smul_apply, dot_single,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem freeS_timeDeriv (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) :
    timeDeriv (freeS m) q α t = -(α ⬝ᵥ α) / (2 * m) := by
  have h : HasDerivAt (fun t' => freeS m q α t') (-(α ⬝ᵥ α) / (2 * m)) t := by
    have := ((hasDerivAt_id t).const_mul ((α ⬝ᵥ α) / (2 * m))).const_sub (α ⬝ᵥ q)
    convert this using 1
    · funext t'; simp only [freeS, id]; ring
    · ring
  exact h.deriv

theorem freeS_mixedHessian (m : ℝ) (q α : Fin n → ℝ) (t : ℝ) :
    mixedHessian (freeS m) q α t = 1 := by
  ext i j
  have hfun : (fun α' => gradFst (freeS m) q α' t i) = fun α' => α' i := by
    funext α'; rw [freeS_gradFst]
  simp only [mixedHessian, hfun]
  rw [(hasFDerivAt_apply i α).fderiv]
  simp [Pi.single_apply, Matrix.one_apply]

theorem freeH_gradSnd {m : ℝ} (hm : m ≠ 0) (q p : Fin n → ℝ) (t : ℝ) :
    gradSnd (freeH m) q p t = (1 / m) • p := by
  funext j
  have h : HasFDerivAt (fun p' : Fin n → ℝ => (p' ⬝ᵥ p') * (1 / (2 * m))) _ p :=
    HasFDerivAt.mul_const (hasFDerivAt_selfDot p) (1 / (2 * m))
  have hfun : (fun p' => freeH m q p' t) = fun p' => (p' ⬝ᵥ p') * (1 / (2 * m)) := by
    funext p'; simp only [freeH]; ring
  simp only [gradSnd, hfun]
  rw [h.fderiv]
  simp only [smul_apply, dot_single, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem freeH_gradFst (m : ℝ) (q p : Fin n → ℝ) (t : ℝ) : gradFst (freeH m) q p t = 0 := by
  funext j
  simp [gradFst, freeH]

/-! ### Test 2: the hypotheses can hold together -/

theorem freeS_isCompleteIntegral {m : ℝ} (hm : 0 < m) :
    IsCompleteIntegral (freeH m) (freeS (n := n) m) where
  contDiff := by
    simp only [freeS, dotProduct]
    fun_prop
  hamiltonJacobi q α t := by
    rw [freeS_timeDeriv, freeS_gradFst, freeH]
    ring
  det_mixedHessian_ne_zero q α t := by
    rw [freeS_mixedHessian, det_one]
    exact one_ne_zero

theorem freeH_differentiable (m : ℝ) :
    Differentiable ℝ (fun x : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => freeH m x.1 x.2.1 x.2.2) := by
  simp only [freeH, dotProduct]
  fun_prop

/-! ### Test 3: Jacobi's theorem gives straight lines -/

/-- The curve `q(t) = β + (t/m) α` keeps `∇_α S = β`; Jacobi's theorem then gives the uniform
velocity `q̇ = α / m` and constant momentum `p = α`. -/
theorem free_jacobi_straight_line {m : ℝ} (hm : 0 < m) (α β : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => β + (s / m) • α) ((1 / m) • α) t ∧
      HasDerivAt (fun s : ℝ => gradFst (freeS m) (β + (s / m) • α) α s) 0 t := by
  have hq : Differentiable ℝ (fun s : ℝ => β + (s / m) • α) := by fun_prop
  have hβ : ∀ s, gradSnd (freeS m) (β + (s / m) • α) α s = β := by
    intro s; rw [freeS_gradSnd (ne_of_gt hm)]; simp
  obtain ⟨h1, h2⟩ := jacobi_hamilton (freeS_isCompleteIntegral hm) (freeH_differentiable m)
    α β _ hq hβ t
  rw [freeS_gradFst, freeH_gradSnd (ne_of_gt hm)] at h1
  rw [freeS_gradFst, freeH_gradFst, neg_zero] at h2
  exact ⟨h1, h2⟩

/-- Along the straight line, `d/dt S = p · q̇ − H = α · α / (2m)`, the free Lagrangian. -/
theorem free_action_rate {m : ℝ} (hm : 0 < m) (α β : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => freeS m (β + (s / m) • α) α s) ((α ⬝ᵥ α) / (2 * m)) t := by
  have hS : Differentiable ℝ (fun x : (Fin n → ℝ) × ℝ => freeS m x.1 α x.2) := by
    simp only [freeS, dotProduct]; fun_prop
  have hv : ∀ s, HasDerivAt (fun s : ℝ => β + (s / m) • α) ((1 / m) • α) s :=
    fun s => (free_jacobi_straight_line hm α β s).1
  have h := hamiltonJacobi_action (freeH m) (freeS m) α hS
    (fun q t => (freeS_isCompleteIntegral hm).hamiltonJacobi q α t) _ _ hv t
  rw [freeS_gradFst, freeH, dotProduct_smul, smul_eq_mul] at h
  convert h using 1
  field_simp
  ring

end Coelestis.ClassicalMechanics.HamiltonJacobiTest
