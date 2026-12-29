import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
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
Catalogue id: FL-01. Proof by GPT-6.2 Sol medium.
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
  let x := (t, X t)
  let u := v x
  have hCurve : HasDerivAt (fun s => (s, X s)) (1, u) t := (hasDerivAt_id t).prodMk hPath
  have hKinetic := (hVelocity.comp_hasDerivAt t hCurve).norm_sq.div_const 2
  have hThermal := hEnthalpy.comp t (hPressure.comp_hasDerivAt t hCurve)
  have hBody := hPotential.comp_hasDerivAt t hCurve
  have hMap (L : ℝ × E →L[ℝ] ℝ) : L (1, u) = L (1, 0) + L (0, u) := by
    convert L.map_add (1, 0) (0, u) using 2 <;> simp
  have hVal : 2 * ⟪u, Dv (1, u)⟫ / 2 + rho⁻¹ * Dp (1, u) + DPhi (1, u) =
      rho⁻¹ * Dp (1, 0) + DPhi (1, 0) := by
    rw [hMap Dp, hMap DPhi, hGradP, hGradPhi, hEuler]
    simp only [inner_sub_right, inner_neg_right, real_inner_smul_right]
    rw [real_inner_comm (gradP) u, real_inner_comm (gradPhi) u]
    ring
  rw [← hVal]
  exact (hKinetic.add hThermal).add hBody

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
  let B (z : E) := phiT z + ‖v z‖ ^ 2 / 2 + H (p z) + Phi z
  have hDerivative (z : E) (hz : z ∈ Ω) : HasFDerivAt (𝕜 := ℝ) B 0 z := by
    have hKin : HasFDerivAt (fun x => ‖v x‖ ^ 2 / 2) ((innerSL ℝ (v z)).comp (Dv z)) z := by
      have hSq := HasFDerivAt.norm_sq (hVelocity z hz)
      convert HasFDerivAt.const_smul hSq (1 / 2 : ℝ) using 1
      · funext x
        change ‖v x‖ ^ 2 / 2 = (1 / 2 : ℝ) * ‖v x‖ ^ 2
        ring
      · ext w
        simp
    have hTotal := (((hPhiT z hz).add hKin).add
      ((hEnthalpy z hz).comp_hasFDerivAt z (hPressure z hz))).add (hPotential z hz)
    convert hTotal using 1
    · rfl
    · ext w
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      have hSym := hSymmetric z hz (v z) w
      have hEulerW := congrArg (fun a : E => ⟪a, w⟫) (hEuler z hz)
      simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left] at hEulerW
      linarith
  exact hOpen.is_const_of_fderiv_eq_zero hConnected
    (fun z hz => (hDerivative z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hDerivative z hz).fderiv) hx hy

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
  · change HasFDerivAt (Complex.I • id) (Complex.I • ContinuousLinearMap.id ℝ ℂ) z
    exact (hasFDerivAt_id (𝕜 := ℝ) z).const_smul Complex.I
  · convert (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (1 / 2 : ℝ) using 1
    · funext x
      change ‖x‖ ^ 2 / 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2
      ring
    · ext w
      simp
      ring
  · simp [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  · norm_num

end Coelestis.ContinuumMechanics
