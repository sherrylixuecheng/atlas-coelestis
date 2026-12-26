import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Unsteady Bernoulli laws for barotropic Euler flow (FL-01)

Theory: along a pathline the Bernoulli quantity changes only through the explicit time
dependence of pressure and body potential; in an irrotational flow the unsteady quantity
`∂ₜφ + |v|²/2 + H(p) + Φ` is uniform in space.
Setting: real inner product space; differentiable velocity, pressure and potential; density a
function of pressure with specific enthalpy `H' = 1/ρ`; an open connected region for the
potential-flow law.
Proved: both laws, and that rigid rotation is a steady Euler flow whose Bernoulli quantity is
not uniform, so irrotationality cannot be dropped.
Proof sketch: chain rule along the pathline; the symmetric velocity gradient turns the
convective term into the gradient of the kinetic energy.
Not covered: shocks, existence of the velocity potential, nonsmooth equations of state.
Catalogue id: FL-01. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set
open scoped RealInnerProductSpace

/-- Pathline law: the rate of `|v|²/2 + H(p) + Φ` is `∂ₜp / ρ + ∂ₜΦ`. Space-time derivatives
are linear maps on `ℝ × E`. -/
theorem unsteady_bernoulli_pathline {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℝ × E → E) (p Phi : ℝ × E → ℝ) (H : ℝ → ℝ) (X : ℝ → E) (gradP gradPhi : E)
    (Dv : ℝ × E →L[ℝ] E) (Dp DPhi : ℝ × E →L[ℝ] ℝ) (rho t : ℝ)
    (hVelocity : HasFDerivAt v Dv (t, X t)) (hPressure : HasFDerivAt p Dp (t, X t))
    (hPotential : HasFDerivAt Phi DPhi (t, X t))
    (hGradP : ∀ w : E, Dp (0, w) = ⟪gradP, w⟫) (hGradPhi : ∀ w : E, DPhi (0, w) = ⟪gradPhi, w⟫)
    (hEnthalpy : HasDerivAt H rho⁻¹ (p (t, X t)))
    (hPath : HasDerivAt X (v (t, X t)) t)
    (hEuler : Dv (1, v (t, X t)) = -(rho⁻¹ • gradP) - gradPhi) :
    HasDerivAt (fun s => ‖v (s, X s)‖ ^ 2 / 2 + H (p (s, X s)) + Phi (s, X s))
      (rho⁻¹ * Dp (1, 0) + DPhi (1, 0)) t := by
  have hCurve : HasDerivAt (fun s => (s, X s)) ((1 : ℝ), v (t, X t)) t :=
    (hasDerivAt_id' t).prodMk hPath
  have hV : HasDerivAt (fun s => v (s, X s)) (Dv (1, v (t, X t))) t :=
    hVelocity.comp_hasDerivAt t hCurve
  have hP : HasDerivAt (fun s => p (s, X s)) (Dp (1, v (t, X t))) t :=
    hPressure.comp_hasDerivAt t hCurve
  have hF : HasDerivAt (fun s => Phi (s, X s)) (DPhi (1, v (t, X t))) t :=
    hPotential.comp_hasDerivAt t hCurve
  have hEnt : HasDerivAt (fun s => H (p (s, X s))) (rho⁻¹ * Dp (1, v (t, X t))) t :=
    hEnthalpy.comp t hP
  have hSplit : ((1 : ℝ), v (t, X t)) = (1, 0) + (0, v (t, X t)) := by
    simp
  have hPSplit : Dp (1, v (t, X t)) = Dp (1, 0) + ⟪gradP, v (t, X t)⟫ := by
    rw [hSplit, map_add, hGradP]
  have hFSplit : DPhi (1, v (t, X t)) = DPhi (1, 0) + ⟪gradPhi, v (t, X t)⟫ := by
    rw [hSplit, map_add, hGradPhi]
  refine (((hV.norm_sq).div_const 2).add hEnt |>.add hF).congr_deriv ?_
  rw [hPSplit, hFSplit, hEuler, inner_sub_right, inner_neg_right, real_inner_smul_right,
    real_inner_comm gradP, real_inner_comm gradPhi]
  ring

/-- Potential-flow law at one instant: on an open connected region the unsteady Bernoulli
quantity is uniform. The velocity gradient is symmetric and `vt` is the gradient of `∂ₜφ`. -/
theorem unsteady_bernoulli_irrotational {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} (hOpen : IsOpen Ω) (hConnected : IsPreconnected Ω)
    (v vt gradP gradPhi : E → E) (Dv : E → E →L[ℝ] E) (phiT p Phi : E → ℝ) (rho H : ℝ → ℝ)
    (hVelocity : ∀ x ∈ Ω, HasFDerivAt v (Dv x) x)
    (hPhiT : ∀ x ∈ Ω, HasFDerivAt phiT (innerSL ℝ (vt x)) x)
    (hPressure : ∀ x ∈ Ω, HasFDerivAt p (innerSL ℝ (gradP x)) x)
    (hPotential : ∀ x ∈ Ω, HasFDerivAt Phi (innerSL ℝ (gradPhi x)) x)
    (hEnthalpy : ∀ x ∈ Ω, HasDerivAt H (rho (p x))⁻¹ (p x))
    (hSymmetric : ∀ x ∈ Ω, ∀ a b : E, ⟪Dv x a, b⟫ = ⟪a, Dv x b⟫)
    (hEuler : ∀ x ∈ Ω, vt x + Dv x (v x) = -((rho (p x))⁻¹ • gradP x) - gradPhi x)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    phiT x + ‖v x‖ ^ 2 / 2 + H (p x) + Phi x = phiT y + ‖v y‖ ^ 2 / 2 + H (p y) + Phi y := by
  let B : E → ℝ := fun x => phiT x + (1 / 2) * ‖v x‖ ^ 2 + H (p x) + Phi x
  have hDerivative (x : E) (hx : x ∈ Ω) : HasFDerivAt B (0 : E →L[ℝ] ℝ) x := by
    have hKinetic := ((hVelocity x hx).norm_sq).const_mul (1 / 2 : ℝ)
    have hEnt := (hEnthalpy x hx).comp_hasFDerivAt x (hPressure x hx)
    refine (((hPhiT x hx).add hKinetic).add hEnt |>.add (hPotential x hx)).congr_fderiv ?_
    ext a
    have hForce := congrArg (fun u : E => ⟪u, a⟫) (hEuler x hx)
    simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left] at hForce
    have hConvective : ⟪v x, Dv x a⟫ = ⟪Dv x (v x), a⟫ := (hSymmetric x hx (v x) a).symm
    simp
    linear_combination hForce + hConvective
  have hConstant := hOpen.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hConnected
    (fun x hx => (hDerivative x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hDerivative x hx).fderiv) hx hy
  have hResult : B x = B y := hConstant
  simp only [B] at hResult
  linarith

/-- Rigid rotation of the plane (written as `ℂ`) with unit density and pressure `|z|²/2` is a
steady Euler flow, but its Bernoulli quantity differs between streamlines. -/
theorem rotation_bernoulli_counterexample :
    (∀ z : ℂ, HasFDerivAt (fun z : ℂ => Complex.I * z)
        (Complex.I • ContinuousLinearMap.id ℝ ℂ) z) ∧
      (∀ z : ℂ, HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2 / 2) (innerSL ℝ z) z) ∧
      (∀ z : ℂ, (Complex.I • ContinuousLinearMap.id ℝ ℂ) (Complex.I * z) = -z) ∧
      ‖Complex.I * (0 : ℂ)‖ ^ 2 / 2 + ‖(0 : ℂ)‖ ^ 2 / 2 ≠
        ‖Complex.I * (1 : ℂ)‖ ^ 2 / 2 + ‖(1 : ℂ)‖ ^ 2 / 2 := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · exact (hasFDerivAt_id (𝕜 := ℝ) z).const_smul Complex.I
  · have h := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq).const_mul (1 / 2 : ℝ)
    have hFunction : (fun z : ℂ => ‖z‖ ^ 2 / 2) = fun z : ℂ => 1 / 2 * ‖id z‖ ^ 2 := by
      funext w
      simp only [id]
      ring
    rw [hFunction]
    refine h.congr_fderiv ?_
    ext <;> simp
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination z * Complex.I_mul_I
  · simp

end Coelestis.ContinuumMechanics
