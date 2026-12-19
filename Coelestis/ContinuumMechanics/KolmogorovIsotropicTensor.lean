import Coelestis.ContinuumMechanics.KolmogorovLongitudinal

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
  let F := fun s => s^2 * f s
  have h (s : ℝ) : HasDerivAt F 0 s := by
    have hp := ((hasDerivAt_id' s).pow 2).mul (hd s).hasDerivAt
    have hz : (2 : ℝ) * s ^ (2-1 : ℕ) * 1 * f s + s^2 * deriv f s = 0 := by
      norm_num
      linear_combination s * hdiv s
    convert hp using 1 <;> norm_num [F] at hz ⊢ <;> linarith
  have he := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) r 0
  by_cases hr : r = 0
  · subst r
    linarith [hdiv 0]
  · have hw : r^2 * f r = 0 := by simpa [F] using he
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hr)

/-- The longitudinal third moment and its single-transverse companion
are constrained by the two component equations, including at zero. -/
theorem khm_third_tensor (a b c : ℝ → ℝ)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hc : Differentiable ℝ c)
    (hn : ∀ r, r * deriv a r + 2 * a r + 2 * r * deriv b r - 2 * b r = 0)
    (hd : ∀ r, r * deriv c r + 2 * c r + 2 * b r = 0) :
    let S := fun r => 6 * (a r + 2 * b r + c r)
    ∀ r, 6 * (2 * (2 * b r + c r)) = S r + r * deriv S r := by
  let f := fun r => a r + 2 * b r + 3 * c r
  have hf (r : ℝ) : HasDerivAt f (deriv a r + 2 * deriv b r + 3 * deriv c r) r :=
    ((ha r).hasDerivAt.add ((hb r).hasDerivAt.const_mul 2)).add ((hc r).hasDerivAt.const_mul 3)
  have ht : ∀ r, f r = 0 := by
    apply khm_trace_free f (fun r => (hf r).differentiableAt)
    intro r
    rw [(hf r).deriv]
    unfold f
    linear_combination hn r + 3 * hd r
  intro S r
  have hs : HasDerivAt S (6 * (deriv a r + 2 * deriv b r + deriv c r)) r :=
    (((ha r).hasDerivAt.add ((hb r).hasDerivAt.const_mul 2)).add (hc r).hasDerivAt).const_mul 6
  rw [hs.deriv]
  have h := ht r
  unfold f at h
  dsimp [S]
  linear_combination 6 * h - 6 * hn r - 6 * hd r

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
  have hperp (r : ℝ) : 2 * deriv N r = 3 * deriv L r + r * deriv (deriv L) r := by
    have h : HasDerivAt N (deriv L r + (1 * deriv L r + r * deriv (deriv L) r) / 2) r := by
      rw [funext hN]
      exact (hL r).hasDerivAt.add (((hasDerivAt_id' r).mul (hD r).hasDerivAt).div_const 2)
    rw [h.deriv]
    ring
  refine ⟨{ S₃ := fun r => 6 * (a r + 2 * b r + c r)
            D₂ := deriv L
            B := fun r => 2 * (2 * b r + c r)
            P := deriv N
            smooth₃ := fun r _ => by fun_prop
            smooth₂ := fun r _ => hD r
            trace₃ := fun r hr => by rw [ht r hr] <;> ring
            trace₂ := hu
            mixed := fun r _ => khm_third_tensor a b c ha hb hc hn hd r
            transverse := fun r _ => hperp r }, rfl, rfl⟩

end Coelestis.ContinuumMechanics
