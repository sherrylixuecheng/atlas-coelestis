import CoelestisStatements.ContinuumMechanics.KolmogorovLongitudinal

/-!
# FL-15 · Isotropic two-point tensor coefficients

Use smooth signed-separation coefficients of the reflection-symmetric
three-dimensional correlation ⟨uᵢ uⱼ u′ₖ⟩ in the basis nᵢnⱼnₖ,
nᵢδⱼₖ+nⱼδᵢₖ, nₖδᵢⱼ. Write a,b,c for the three coefficients.
The two scalar equations are the nᵢnⱼ and δᵢⱼ components of zero
divergence in the primed slot, multiplied by separation. Their trace
kills the singular integration constant. The longitudinal and transverse
third moments of the increments are then 6(a+2b+c) and 2(2b+c).
The second-moment input is the radial solenoidal relation. These are
kinematic hypotheses, independent of the momentum balance.
-/

set_option autoImplicit false
open Set
namespace Coelestis.ContinuumMechanics

/-- Regularity eliminates the inverse-square trace mode. -/
theorem khm_trace_free (f : ℝ → ℝ) (hd : Differentiable ℝ f)
    (hdiv : ∀ r, r * deriv f r + 2 * f r = 0) (r : ℝ) : f r = 0 := by
  sorry

/-- The longitudinal third moment and its single-transverse companion
are constrained by the two component equations, including at zero. -/
theorem khm_third_tensor (a b c : ℝ → ℝ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hc : Differentiable ℝ c)
    (hn : ∀ r, r * deriv a r + 2 * a r + 2 * r * deriv b r - 2 * b r = 0)
    (hd : ∀ r, r * deriv c r + 2 * c r + 2 * b r = 0) :
    let S := fun r => 6 * (a r + 2 * b r + c r)
    ∀ r, 6 * (2 * (2 * b r + c r)) = S r + r * deriv S r := by
  sorry

/-- Assemble the longitudinal reduction from trace moments, without
assuming the derivative of either weighted third-order flux. -/
theorem khm_isotropic_reduction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ν G R : ℝ} (A : KHMTrace H ν G R) (a b c L N : ℝ → ℝ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hc : Differentiable ℝ c)
    (hL : Differentiable ℝ L) (hD : Differentiable ℝ (deriv L))
    (hn : ∀ r, r * deriv a r + 2 * a r + 2 * r * deriv b r - 2 * b r = 0)
    (hd : ∀ r, r * deriv c r + 2 * c r + 2 * b r = 0)
    (hN : ∀ r, N r = L r + r * deriv L r / 2)
    (ht : ∀ r ∈ Icc 0 R, A.T r = 6 * (a r + 2 * b r + c r) + 4 * (2 * b r + c r))
    (hu : ∀ r ∈ Icc 0 R, A.D r = deriv L r + 2 * deriv N r) :
    ∃ I : KHMIsotropy A, I.S₃ = (fun r => 6 * (a r + 2 * b r + c r)) ∧ I.D₂ = deriv L := by
  sorry

end Coelestis.ContinuumMechanics
