import Coelestis.ContinuumMechanics.HelmholtzVortexFlow
import Coelestis.Plasma.VlasovCasimirTransport

/-!
# PL-05 · Liouville property for the electrostatic characteristic flow

For one position and one velocity coordinate, the phase vector is
(v, E(t,x)). Its spatial derivative is off-diagonal. Hence the common
material deformation has unit determinant, and Haar change of variables
makes the flow measure-preserving. Applying characteristic transport
then gives mass and Casimir conservation for smooth global bijective
flows. Existence of such flows for a self-consistent Poisson field and
the kinetic/field energy balance are separate here.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Coelestis.ContinuumMechanics MeasureTheory Set

/-- Position and velocity components of the electrostatic phase flow. -/
def vlasovPhaseVector (E : ℝ → ℝ → ℝ) (t : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![z 1, E t (z 0)]

/-- The phase-space derivative is off-diagonal, even for nonuniform fields. -/
theorem vlasov_phase_divergence_zero (E : ℝ → ℝ → ℝ)
    (hE : ∀ t, Differentiable ℝ (E t)) (t : ℝ) (z : Fin 2 → ℝ) :
    materialFlowDivergence (Pi.basisFun ℝ (Fin 2)) (vlasovPhaseVector E) t z = 0 := by
  let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![p 1, (deriv (E t) (z 0)) • p 0]
  have hd : HasFDerivAt (vlasovPhaseVector E t) L z := by
    change HasFDerivAt (fun z i => (![z 1, E t (z 0)] : Fin 2 → ℝ) i) L z
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact (p 1).hasFDerivAt
    · change HasFDerivAt (fun w => E t (w 0)) ((deriv (E t) (z 0)) • p 0) z
      have h := (hE t (z 0)).hasDerivAt.hasFDerivAt.comp z (p 0).hasFDerivAt
      have hLinear : (ContinuousLinearMap.toSpanSingleton ℝ (deriv (E t) (z 0))).comp (p 0) =
          (deriv (E t) (z 0)) • p 0 := by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        exact mul_comm _ _
      rw [hLinear] at h
      exact h
  simp [materialFlowDivergence, hd.fderiv, L, p, Matrix.trace,
    LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, Fin.sum_univ_two]

/-- A smooth bijective electrostatic characteristic has unit volume
Jacobian and preserves Lebesgue measure in phase space. -/
theorem vlasov_phase_measure_preserving
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (E : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hE : ∀ t, Differentiable ℝ (E t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector E t (Φ t x)) (t : ℝ) :
    MeasurePreserving (Φ t) volume volume := by
  let X := fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2
  have hv (s : ℝ) : Differentiable ℝ (vlasovPhaseVector E s) := by
    intro z
    let p (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
    have h0 : DifferentiableAt ℝ (fun x : Fin 2 → ℝ => E s (x 0)) z :=
      (hE s (z 0)).comp z (p 0).differentiableAt
    have h1 : DifferentiableAt ℝ (fun x : Fin 2 → ℝ => x 1) z :=
      (p 1).differentiableAt
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · exact h1
    · exact h0
  have hdet := helmholtz_material_volume_preservation (Pi.basisFun ℝ (Fin 2))
    X (vlasovPhaseVector E) hΦ hv h₀ hFlow (vlasov_phase_divergence_zero E hE) t
  refine ⟨(Φ t).measurable, ?_⟩
  ext U hU
  rw [Measure.map_apply (Φ t).measurable hU]
  let S := Φ t ⁻¹' U
  have hS : MeasurableSet S := (Φ t).measurable hU
  have hJac := lintegral_abs_det_fderiv_eq_addHaar_image volume hS
    (f := Φ t) (f' := materialDeformation X t)
    (fun a _ => (material_deformation_hasFDerivAt X hΦ t a).hasFDerivWithinAt)
    (Φ t).injective.injOn
  rw [image_preimage_eq U (Φ t).surjective] at hJac
  simpa [hdet, S] using hJac

/-- Each Casimir, in particular mass for `G = id`, is conserved under the
same smooth characteristic and the electrostatic Vlasov transport PDE. -/
theorem vlasov_electrostatic_casimir_of_smooth_flow
    (Φ : ℝ → (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ)) (E : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2))
    (hE : ∀ t, Differentiable ℝ (E t)) (h₀ : ∀ x, Φ 0 x = x)
    (hFlow : ∀ t x, fderiv ℝ (fun z : ℝ × (Fin 2 → ℝ) => Φ z.1 z.2)
      (t, x) (1, 0) = vlasovPhaseVector E t (Φ t x))
    (f : ℝ × (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (hPDE : ∀ t x, fderiv ℝ f (t, x) (1, vlasovPhaseVector E t x) = 0)
    (G : ℝ → ℝ) (t : ℝ) :
    (∫ x, G (f (t, x))) = ∫ x, G (f (0, x)) := by
  apply vlasov_casimir_by_characteristics volume Φ f (fderiv ℝ f) (vlasovPhaseVector E) h₀
    (vlasov_phase_measure_preserving Φ E hΦ hE h₀ hFlow)
  · intro s x
    have h := (((hΦ.differentiable (by norm_num)) (s, x)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left s x)).hasDerivAt
    exact h.congr_deriv (hFlow s x)
  · exact fun z => (hf z).hasFDerivAt
  · exact hPDE

end Coelestis.Plasma
