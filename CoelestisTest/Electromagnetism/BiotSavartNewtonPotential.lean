import Coelestis.Electromagnetism.BiotSavartNewtonPotential

/-! # EL-17 · Tests for the Newton-potential derivation of gauge and Poisson

Witness: `ψ` a smooth bump on `Space 3` supported in the closed ball of radius 2 and
`J = (∂₂ψ, -∂₁ψ, 0)` (0-based `(∂[1] ψ, -∂[0] ψ, 0)`). It is C^∞, vanishes outside the ball,
is divergence-free by symmetry of second derivatives, and is non-zero. All hypotheses of
`magnetostatic_maxwell_of_current` therefore hold together with `J ≠ 0`.

Known answer: for this current the derived vector Poisson equation at `μ₀ = 1` gives
`Δᵥ A = -J`, which is not identically zero. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.TestBiotSavartNewtonPotential

open Coelestis.Electromagnetism Space
open scoped ContDiff

noncomputable def bump : ContDiffBump (0 : Space 3) := ⟨1, 2, by norm_num, by norm_num⟩

theorem bump_contDiff : ContDiff ℝ ∞ (bump : Space 3 → ℝ) := bump.contDiff

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

theorem contDiff_deriv_bump (i : Fin 3) : ContDiff ℝ ∞ (∂[i] (bump : Space 3 → ℝ)) :=
  (contDiff_infty_iff_fderiv.1 bump_contDiff).2.clm_apply contDiff_const

/-- Components of the current `(∂[1] ψ, -∂[0] ψ, 0)`. -/
noncomputable def comp : Fin 3 → Space 3 → ℝ :=
  ![∂[1] (bump : Space 3 → ℝ), fun x => -∂[0] (bump : Space 3 → ℝ) x, fun _ => 0]

/-- The witness current. -/
noncomputable def current (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => comp i x

theorem current_contDiff : ContDiff ℝ 2 current := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_deriv_bump 1).of_le two_le_infty
  · exact ((contDiff_deriv_bump 0).neg).of_le two_le_infty
  · exact contDiff_const

theorem deriv_bump_eq_zero {i : Fin 3} {x : Space 3} (hx : x ∉ Metric.closedBall 0 2) :
    ∂[i] (bump : Space 3 → ℝ) x = 0 := by
  have hsub : tsupport (∂[i] (bump : Space 3 → ℝ)) ⊆ Metric.closedBall 0 2 := by
    rw [show Metric.closedBall (0 : Space 3) 2 = tsupport (bump : Space 3 → ℝ) from
      bump.tsupport_eq.symm]
    exact (tsupport_comp_subset (g := fun L : Space 3 →L[ℝ] ℝ => L (basis i)) (by simp)
      (fderiv ℝ (bump : Space 3 → ℝ))).trans (tsupport_fderiv_subset ℝ)
  exact image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)

theorem current_support (x : Space 3) (hx : x ∉ Metric.closedBall 0 2) : current x = 0 := by
  ext i
  fin_cases i <;> simp [current, comp, deriv_bump_eq_zero hx]

theorem current_div : (∇ ⬝ current) = 0 := by
  funext x
  simp only [Space.div, Fin.sum_univ_three, Pi.zero_apply]
  have h0 : (fun x => (current x) 0) = ∂[1] (bump : Space 3 → ℝ) := rfl
  have h1 : (fun x => (current x) 1) = fun x => -∂[0] (bump : Space 3 → ℝ) x := rfl
  have h2 : (fun x => (current x) 2) = fun _ => (0 : ℝ) := rfl
  have hneg : ∂[1] (fun x => -∂[0] (bump : Space 3 → ℝ) x) x =
      -∂[1] (∂[0] (bump : Space 3 → ℝ)) x := by
    show fderiv ℝ (fun x => -∂[0] (bump : Space 3 → ℝ) x) x (basis 1) =
      -(fderiv ℝ (∂[0] (bump : Space 3 → ℝ)) x (basis 1))
    rw [fderiv_fun_neg]
    rfl
  rw [h0, h1, h2, hneg, Space.deriv_commute (u := 0) (v := 1) _
    (bump_contDiff.of_le two_le_infty), Space.deriv_const]
  ring

theorem current_ne_zero : current ≠ 0 := by
  intro hJ
  have hderiv : ∀ y : Space 3, ∂[1] (bump : Space 3 → ℝ) y = 0 := fun y => by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (congrFun hJ y)
    simpa [current, comp] using this
  let b : Space 3 := basis 1
  have hdiff : Differentiable ℝ (bump : Space 3 → ℝ) := bump_contDiff.differentiable (by simp)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (bump : Space 3 → ℝ) (s • b)) 0 t := by
    intro t
    have h := (hdiff (t • b)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const b)
    have h0 : (fderiv ℝ (bump : Space 3 → ℝ) (t • b)) b = 0 := hderiv (t • b)
    simpa [Function.comp_def, h0] using h
  have hconst : (bump : Space 3 → ℝ) ((0 : ℝ) • b) = (bump : Space 3 → ℝ) ((2 : ℝ) • b) :=
    is_const_of_deriv_eq_zero (fun t => (hline t).differentiableAt) (fun t => (hline t).deriv) 0 2
  have hb : ‖b‖ = 1 := basis.orthonormal.1 1
  have hval0 : (bump : Space 3 → ℝ) ((0 : ℝ) • b) = 1 := by
    rw [zero_smul]
    exact bump.one_of_mem_closedBall (by simp [bump])
  have hval2 : (bump : Space 3 → ℝ) ((2 : ℝ) • b) = 0 := by
    refine bump.zero_of_le_dist ?_
    simp [bump, dist_zero_right, norm_smul, hb]
  rw [hval0, hval2] at hconst
  exact one_ne_zero hconst

/-- Non-vacuity: the current conditions of `magnetostatic_maxwell_of_current` hold together for a
non-zero current, and the Maxwell equations follow for every `μ₀`. -/
example (μ₀ : ℝ) : ∃ (K : Set (Space 3)) (J : Space 3 → EuclideanSpace ℝ (Fin 3)),
    IsCompact K ∧ ContDiff ℝ 2 J ∧ (∀ x ∉ K, J x = 0) ∧ (∇ ⬝ J) = 0 ∧ J ≠ 0 ∧
    (∇ ⬝ (∇ ⨯ magnetostaticPotential μ₀ K J)) = 0 ∧
      (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) = fun x => μ₀ • J x :=
  ⟨_, current, isCompact_closedBall 0 2, current_contDiff, current_support, current_div,
    current_ne_zero, magnetostatic_maxwell_of_current μ₀ (isCompact_closedBall 0 2)
      current_contDiff current_support current_div⟩

/-- Known answer: at `μ₀ = 1` the derived Poisson equation gives `Δᵥ A = -J`, and this is not
identically zero. The gauge condition holds for the same potential. -/
example : Δᵥ (magnetostaticPotential 1 (Metric.closedBall 0 2) current) = (fun x => -current x) ∧
    Δᵥ (magnetostaticPotential 1 (Metric.closedBall 0 2) current) ≠ 0 ∧
    (∇ ⬝ magnetostaticPotential 1 (Metric.closedBall 0 2) current) = 0 := by
  have hP := magnetostaticPotential_poisson_of_current 1 (isCompact_closedBall 0 2)
    current_contDiff current_support
  have hP' : Δᵥ (magnetostaticPotential 1 (Metric.closedBall 0 2) current) =
      fun x => -current x := by
    rw [hP]
    funext x
    rw [one_smul]
  refine ⟨hP', ?_, magnetostaticPotential_coulombGauge_of_current 1 (isCompact_closedBall 0 2)
    (current_contDiff.of_le (by norm_num)) current_support current_div⟩
  rw [hP']
  intro h
  apply current_ne_zero
  funext x
  have := congrFun h x
  simpa using this

end Coelestis.Electromagnetism.TestBiotSavartNewtonPotential
