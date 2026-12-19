import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Barotropic Bernoulli invariant within a flow domain (FL-35)

On a spatial domain, assume the steady Euler acceleration is the sum of the
pressure-gradient force divided by density and a conservative force. Density is
a function of pressure, and specific enthalpy has derivative 1/ρ in pressure.
Contracting the Euler equation with the velocity gives zero derivative of the
Bernoulli quantity on any streamline remaining in the domain.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set
open scoped RealInnerProductSpace

/-- Specific enthalpy plus kinetic and potential energy is constant on a steady streamline. -/
theorem barotropic_bernoulli_streamline {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (I : Set ℝ) (hI : Convex ℝ I) (hUnique : UniqueDiffOn ℝ I)
    (v gradP gradPhi : E → E) (Dv : E → E →L[ℝ] E)
    (p Phi : E → ℝ) (ρ H : ℝ → ℝ) (X : ℝ → E)
    (hv : ∀ x ∈ Ω, HasFDerivWithinAt v (Dv x) Ω x)
    (hp : ∀ x ∈ Ω, HasFDerivWithinAt p (innerSL ℝ (gradP x)) Ω x)
    (hPhi : ∀ x ∈ Ω, HasFDerivWithinAt Phi (innerSL ℝ (gradPhi x)) Ω x)
    (hH : ∀ x ∈ Ω, HasDerivAt H (ρ (p x))⁻¹ (p x))
    (hEuler : ∀ x ∈ Ω, Dv x (v x) = -((ρ (p x))⁻¹ • gradP x) - gradPhi x)
    (hX : MapsTo X I Ω) (hStream : ∀ t ∈ I, HasDerivWithinAt X (v (X t)) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    let B := fun t => H (p (X t)) + ⟪v (X t), v (X t)⟫ / 2 + Phi (X t)
    B s = B t := by
  let B := fun t => H (p (X t)) + ⟪v (X t), v (X t)⟫ / 2 + Phi (X t)
  have hB (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt B 0 I t := by
    have hx := hX ht
    have hV := (hv (X t) hx).comp_hasDerivWithinAt t (hStream t ht) hX
    have hP := (hp (X t) hx).comp_hasDerivWithinAt t (hStream t ht) hX
    have hU := (hPhi (X t) hx).comp_hasDerivWithinAt t (hStream t ht) hX
    have hEnt := (hH (X t) hx).scomp_hasDerivWithinAt t hP
    have hKin := (hV.inner ℝ hV).div_const 2
    refine ((hEnt.add hKin).add hU).congr_deriv ?_
    simp only [Function.comp_apply, innerSL_apply_apply]
    have hSym : ⟪v (X t), Dv (X t) (v (X t))⟫ =
        ⟪Dv (X t) (v (X t)), v (X t)⟫ := real_inner_comm _ _
    rw [hSym, hEuler (X t) hx]
    simp only [inner_sub_left, inner_neg_left, real_inner_smul_left]
    ring
  exact hI.is_const_of_fderivWithin_eq_zero (fun u hu => (hB u hu).differentiableWithinAt)
    (fun u hu => by simpa using (hB u hu).hasFDerivWithinAt.fderivWithin (hUnique u hu)) hs ht

end Coelestis.ContinuumMechanics
