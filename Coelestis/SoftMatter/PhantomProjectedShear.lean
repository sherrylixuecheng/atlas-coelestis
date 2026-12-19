import Mathlib
import Coelestis.SoftMatter.PhantomNetworkModes

/-!
# PS-12 · Phantom elasticity from strand second moments

Let X and Y be two Cartesian components of the strand vectors, with
isotropic uncorrelated second moments as in the Gaussian model. A unit
cycle direction u sees the projections u·X and u·Y. Expand the shear
energy before averaging. The transverse covariance gives one thermal
unit per mode, irrespective of its orientation. The quotient dimension
then gives the finite-network correction. We take a normalized mode
representation as input and do not derive the junction relaxation model.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.SoftMatter
variable {Ω E : Type*} [MeasurableSpace Ω] [Fintype E] [DecidableEq E]

noncomputable def rubberMode (u : E → ℝ) (X : E → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ e, u e * X e ω

/-- Projection of an isotropic covariance onto a normalized mode. -/
theorem rubber_mode_moment (μ : Measure Ω) (u : E → ℝ) (hu : ∑ e, u e ^ 2 = 1)
    (X Y : E → Ω → ℝ) (b : ℝ)
    (hi : ∀ e f, Integrable (fun ω => X e ω * Y f ω) μ)
    (hm : ∀ e f, (∫ ω, X e ω * Y f ω ∂μ) = if e = f then b else 0) :
    Integrable (fun ω => rubberMode u X ω * rubberMode u Y ω) μ ∧
    (∫ ω, rubberMode u X ω * rubberMode u Y ω ∂μ) = b := by
  have h (ω : Ω) : rubberMode u X ω * rubberMode u Y ω =
      ∑ e, ∑ f, (u e * u f) * (X e ω * Y f ω) := by
    unfold rubberMode
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hj (e f : E) := (hi e f).const_mul (u e * u f)
  simp_rw [h]
  refine ⟨integrable_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hj e f)), ?_⟩
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hj e f))]
  calc
    _ = ∑ e, u e ^ 2 * b := by
      apply Finset.sum_congr rfl
      intro e _
      rw [integral_finsetSum _ (fun f _ => hj e f)]
      simp [integral_const_mul, hm, mul_ite, pow_two]
    _ = b := by rw [← Finset.sum_mul, hu, one_mul]

/-- Mean Gaussian energy change summed over the normalized cycle coordinates. -/
theorem phantom_projected_shear {J : Type*} [Fintype J]
    (tail head : E → J) (root : J)
    (connected : ∀ j, Relation.EqvGen (TubeStrandAdjacent tail head) root j)
    (f θ V b γ : ℝ) (hb : 0 < b) (hf : f ≠ 0) (hV : 0 < V)
    (hE : (Fintype.card E : ℝ) ≠ 0)
    (hdegree : f * (Fintype.card J : ℝ) = 2 * (Fintype.card E : ℝ))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : E → Ω → ℝ)
    (hxy : ∀ e j, Integrable (fun ω => X e ω * Y j ω) μ)
    (hyy : ∀ e j, Integrable (fun ω => Y e ω * Y j ω) μ)
    (hzero : ∀ e j, (∫ ω, X e ω * Y j ω ∂μ) = 0)
    (hcov : ∀ e j, (∫ ω, Y e ω * Y j ω ∂μ) = if e = j then b else 0)
    (u : Fin (Module.finrank ℝ ((E → ℝ) ⧸ (phantomJunctionDifference tail head).range)) → E → ℝ)
    (hu : ∀ k, ∑ e, u k e ^ 2 = 1) :
    θ / (2 * b * V) * (∑ k, ∫ ω,
      (rubberMode (u k) X ω + γ * rubberMode (u k) Y ω) ^ 2 -
        rubberMode (u k) X ω ^ 2 ∂μ) =
      (Fintype.card E : ℝ) / V * θ * (1 - 2 / f + 1 / (Fintype.card E : ℝ)) * γ ^ 2 / 2 := by
  have per (k) : (∫ ω, (rubberMode (u k) X ω + γ * rubberMode (u k) Y ω) ^ 2 -
      rubberMode (u k) X ω ^ 2 ∂μ) = γ ^ 2 * b := by
    obtain ⟨hi, h⟩ := rubber_mode_moment μ (u k) (hu k) X Y 0 hxy
      (fun e j => by simp [hzero])
    obtain ⟨hi', h'⟩ := rubber_mode_moment μ (u k) (hu k) Y Y b hyy hcov
    have he (x y : ℝ) : (x + γ * y) ^ 2 - x ^ 2 =
        (2 * γ) * (x * y) + γ ^ 2 * (y * y) := by ring
    simp_rw [he]
    rw [integral_add (hi.const_mul _) (hi'.const_mul _), integral_const_mul,
      integral_const_mul, h, h', mul_zero, zero_add]
  simp_rw [per]
  rw [← phantomShearModulus_finite tail head root connected f θ V hf hV.ne' hE hdegree,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hb.ne', hV.ne']
  <;> ring

end Coelestis.SoftMatter
