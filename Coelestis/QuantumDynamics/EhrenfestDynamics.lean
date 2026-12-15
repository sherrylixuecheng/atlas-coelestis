import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# QD-16 · Ehrenfest mixed quantum–classical dynamics

The electronic state lies in a finite-dimensional complex inner product space and classical
positions and momenta in a finite-dimensional real inner product space. With ħ = 1 and a
constant positive scalar mass, the electronic equation is `ψ̇ = -i H(q) ψ`, the position
equation is `q̇ = p/m`, and the force paired with any displacement `u` is
`⟪ṗ,u⟫ = -Re ⟪ψ,(DH(q) u) ψ⟫`. The Hamiltonian is Hermitian along the trajectory,
has no explicit time dependence, and has the indicated Fréchet derivative at each visited
position. All trajectory derivatives are taken within the same closed interval.

The electronic norm is conserved because evolution by `-i H(q)` contributes zero to
its squared derivative. For total energy, the two terms from differentiating the electronic
state cancel by Hermiticity. The remaining derivative of the electronic expectation is
the negative of the classical force paired with the velocity, which cancels the derivative
of classical kinetic energy. Trajectory existence, continuum electronic dynamics, and the
approximation of full quantum dynamics are outside the scope of these statements.

Catalogue id QD-16.
-/

namespace Coelestis.QuantumDynamics

open Set
open scoped InnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- An Ehrenfest trajectory on `[a, b]`, with `pDot` the classical force. -/
def IsEhrenfestSolution (H : E → V →L[ℂ] V) (DH : E → E →L[ℝ] (V →L[ℂ] V))
    (m a b : ℝ) (q p pDot : ℝ → E) (ψ : ℝ → V) : Prop :=
  0 < m ∧ ∀ t ∈ Icc a b,
    HasFDerivAt H (DH (q t)) (q t) ∧
    HasDerivWithinAt q (m⁻¹ • p t) (Icc a b) t ∧
    HasDerivWithinAt p (pDot t) (Icc a b) t ∧
    HasDerivWithinAt ψ (-(Complex.I • H (q t) (ψ t))) (Icc a b) t ∧
    ∀ u : E, ⟪pDot t, u⟫_ℝ = -(⟪ψ t, DH (q t) u (ψ t)⟫_ℂ).re

/-- Classical kinetic energy plus the real electronic energy expectation. -/
noncomputable def ehrenfestEnergy (H : E → V →L[ℂ] V) (m : ℝ)
    (q p : E) (ψ : V) : ℝ :=
  m⁻¹ / 2 * ‖p‖ ^ 2 + (⟪ψ, H q ψ⟫_ℂ).re

private lemma eq_at_left_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = f a := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ => (0 : ℝ)) (C := 0) hf
    (fun _ _ => by simp) t ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-- QD-16.1. A finite-dimensional Ehrenfest trajectory preserves the electronic norm. -/
theorem ehrenfest_norm_conserved [FiniteDimensional ℝ E] [FiniteDimensional ℂ V]
    {H : E → V →L[ℂ] V} {DH : E → E →L[ℝ] (V →L[ℂ] V)}
    {m a b : ℝ} {q p pDot : ℝ → E} {ψ : ℝ → V}
    (hHerm : ∀ t ∈ Icc a b, (H (q t)).toLinearMap.IsSymmetric)
    (hsol : IsEhrenfestSolution H DH m a b q p pDot ψ) :
    ∀ t ∈ Icc a b, ‖ψ t‖ = ‖ψ a‖ := by
  have hconst : ∀ t ∈ Icc a b, ‖ψ t‖ ^ 2 = ‖ψ a‖ ^ 2 := by
    refine eq_at_left_of_hasDerivWithinAt_zero fun t ht => ?_
    obtain ⟨-, -, -, hψ, -⟩ := hsol.2 t ht
    have hreal : (⟪ψ t, H (q t) (ψ t)⟫_ℂ).im = 0 := by
      have hs := hHerm t ht (ψ t) (ψ t)
      change ⟪H (q t) (ψ t), ψ t⟫_ℂ = ⟪ψ t, H (q t) (ψ t)⟫_ℂ at hs
      rw [← inner_conj_symm] at hs
      exact Complex.conj_eq_iff_im.1 hs
    have hzero : (⟪ψ t, -(Complex.I • H (q t) (ψ t))⟫_ℂ).re = 0 := by
      simp [inner_smul_right, Complex.mul_re, hreal]
    let := InnerProductSpace.complexToReal (G := V)
    have hd : HasDerivWithinAt (fun s => ‖ψ s‖ ^ 2)
        (2 * (⟪ψ t, -(Complex.I • H (q t) (ψ t))⟫_ℂ).re) (Icc a b) t :=
      hψ.norm_sq
    rwa [hzero, mul_zero] at hd
  intro t ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hconst t ht)

/-- QD-16.2. A finite-dimensional Ehrenfest trajectory preserves the total energy. -/
theorem ehrenfest_energy_conserved [FiniteDimensional ℝ E] [FiniteDimensional ℂ V]
    {H : E → V →L[ℂ] V} {DH : E → E →L[ℝ] (V →L[ℂ] V)}
    {m a b : ℝ} {q p pDot : ℝ → E} {ψ : ℝ → V}
    (hHerm : ∀ t ∈ Icc a b, (H (q t)).toLinearMap.IsSymmetric)
    (hsol : IsEhrenfestSolution H DH m a b q p pDot ψ) :
    ∀ t ∈ Icc a b, ehrenfestEnergy H m (q t) (p t) (ψ t) =
      ehrenfestEnergy H m (q a) (p a) (ψ a) := by
  refine eq_at_left_of_hasDerivWithinAt_zero fun t ht => ?_
  obtain ⟨hH, hq, hp, hψ, hForce⟩ := hsol.2 t ht
  let velocity := m⁻¹ • p t
  let ψDot := -(Complex.I • H (q t) (ψ t))
  have hElectronic : HasDerivWithinAt (fun s => H (q s) (ψ s))
      (H (q t) ψDot + DH (q t) velocity (ψ t)) (Icc a b) t := by
    have hAlong := hH.comp_hasDerivWithinAt t hq
    have hRestrict := ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt)
      |>.comp_hasDerivWithinAt t hAlong
    simpa [velocity, ψDot, add_comm] using hRestrict.clm_apply hψ
  have hExpect := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hψ.inner ℂ hElectronic)
  have hKinetic := hp.norm_sq.const_mul (m⁻¹ / 2)
  have hSchr : (⟪ψ t, H (q t) ψDot⟫_ℂ + ⟪ψDot, H (q t) (ψ t)⟫_ℂ).re = 0 := by
    have hs := hHerm t ht (ψ t) ψDot
    change ⟪H (q t) (ψ t), ψDot⟫_ℂ = ⟪ψ t, H (q t) ψDot⟫_ℂ at hs
    rw [← hs]
    simp [ψDot, inner_smul_right, inner_smul_left]
  have hCancel :
      m⁻¹ / 2 * (2 * ⟪p t, pDot t⟫_ℝ) +
        (⟪ψ t, H (q t) ψDot + DH (q t) velocity (ψ t)⟫_ℂ +
          ⟪ψDot, H (q t) (ψ t)⟫_ℂ).re = 0 := by
    have hWork := hForce velocity
    rw [show ⟪pDot t, velocity⟫_ℝ = m⁻¹ * ⟪p t, pDot t⟫_ℝ by
      unfold velocity
      rw [real_inner_smul_right, real_inner_comm (p t) (pDot t)]] at hWork
    simp only [inner_add_right, Complex.add_re] at hSchr ⊢
    linarith
  convert hKinetic.add hExpect using 1
  · rfl
  · simpa [ψDot] using hCancel.symm

end Coelestis.QuantumDynamics
