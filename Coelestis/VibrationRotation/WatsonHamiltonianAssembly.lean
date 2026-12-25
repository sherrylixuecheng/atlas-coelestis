import Coelestis.VibrationRotation.WatsonClassicalHamiltonian
import Coelestis.VibrationRotation.WatsonQuantumOrdering
import Coelestis.VibrationRotation.WatsonSumRules
import Coelestis.VibrationRotation.WatsonPseudopotential

/-!
# Watson's vibration-rotation Hamiltonian: assembly (VR-13)

Collects the VR-13 results in one module; the component results of the five modules below are
re-exposed as wrappers with their hypotheses intact. Headlines: `watsonHamiltonian_classical` (Watson's
classical Hamiltonian near equilibrium with `μ` from the factorisation, no invertibility
hypothesis), `watsonHamiltonian_ordering` (the quantum ordering step) and
`watsonHamiltonian_pseudopotential` (the scalar left by the ordering is `−(ħ²/8) Σ_a μ_aa`).

* `VibrationRotation.WatsonClassicalHamiltonian`: the classical Eckart-frame Hamiltonian
  `H = ½ (J − Λπ)ᵀ μ (J − Λπ) + ½ |p|² + V` derived by Legendre transform, Watson's factorisation
  `I' = I'' I_e⁻¹ I''` and invertibility of `I'` near equilibrium.
* `VibrationRotation.WatsonQuantumOrdering`: the Darling–Dennison form equals Watson's ordered
  form plus an explicit scalar `orderingPotential`.
* `VibrationRotation.WatsonSumRules`: the completeness sum rules and the logarithmic derivatives
  of the Darling–Dennison weight `(det μ)^{1/4}`.
* `VibrationRotation.WatsonPseudopotentialAlgebra` and `VibrationRotation.WatsonPseudopotential`:
  the Coriolis action and tensor sum rule of the modes, and the evaluation
  `orderingPotential = −(ħ²/8) Σ_a μ_aa` in the concrete model of complex functions of `Q`.

**Not covered.** Linear molecules (`det I_e = 0`); the abstract operator algebra of
`WatsonQuantumOrdering` is not instantiated by unbounded operators on `L²`.

Catalogue id: VR-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix Filter

section Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Watson's classical Hamiltonian near equilibrium.** For a complete set of Eckart normal
modes, at every configuration close enough to equilibrium the Hamiltonian is
`½ (J − Λπ)ᵀ μ (J − Λπ) + ½ |π|² + V` with `μ = (I'' I_e⁻¹ I'')⁻¹`. -/
theorem watsonHamiltonian_classical [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (V : (κ → ℝ) → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) :
    ∀ᶠ Q in nhds (0 : κ → ℝ), ∀ (ω : Fin 3 → ℝ) (Qdot : κ → ℝ),
      rovibHamiltonian m a c V Q ω Qdot =
        (1 / 2) * ((bodyAngularMomentum m a c Q ω Qdot -
            coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot) ⬝ᵥ
          ((watsonHalfInertia m a c Q * (inertiaTensor m a)⁻¹ * watsonHalfInertia m a c Q)⁻¹ *ᵥ
            (bodyAngularMomentum m a c Q ω Qdot -
              coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot))) +
        (1 / 2) * (vibrationalMomentum m a c Q ω Qdot ⬝ᵥ vibrationalMomentum m a c Q ω Qdot) +
        V Q := by
  filter_upwards [effectiveInertia_det_ne_zero_eventually m a c hCOM hTrans hOrtho hEckart hSpan
    hIe] with Q hDet ω Qdot
  rw [← effectiveInertia_factorization m a c hCOM hTrans hOrtho hEckart hSpan hIe Q]
  exact watson_classical_hamiltonian m a c V hOrtho hEckart Q hDet ω Qdot

end Classical

section Quantum

variable {F A κ : Type*} [CommRing F] [Algebra ℂ F] [Ring A] [Algebra ℂ A] [Fintype κ]

/-- **Watson's quantum ordering.** The Darling–Dennison form equals Watson's ordered form plus
the scalar `orderingPotential`. -/
theorem watsonHamiltonian_ordering (φ : F →ₐ[ℂ] A) (ħ : ℝ) (J : Fin 3 → A) (P : κ → A)
    (q : κ → F) (ζ : Fin 3 → κ → κ → ℂ) (dQ : κ → F → F) (μ : Fin 3 → Fin 3 → F)
    (s sinv V : F)
    (hJ : ∀ a f, J a * φ f = φ f * J a)
    (hP : ∀ k f, P k * φ f - φ f * P k = (-(Complex.I * ħ)) • φ (dQ k f))
    (hSymm : ∀ a b, μ a b = μ b a) (hInv : s * sinv = 1) :
    (1 / 2 : ℂ) • ∑ a, ∑ b, φ s * (J a - quantumVibAngMom φ ζ q P a) * φ (μ a b * sinv ^ 2) *
        (J b - quantumVibAngMom φ ζ q P b) * φ s +
      (1 / 2 : ℂ) • ∑ k, φ s * P k * φ (sinv ^ 2) * P k * φ s + φ V =
    (1 / 2 : ℂ) • ∑ a, ∑ b, (J a - quantumVibAngMom φ ζ q P a) * φ (μ a b) *
        (J b - quantumVibAngMom φ ζ q P b) +
      (1 / 2 : ℂ) • ∑ k, P k * P k + φ (orderingPotential ħ ζ q dQ μ s sinv) + φ V :=
  darlingDennison_eq_watsonOrdered φ ħ J P q ζ dQ μ s sinv V hJ hP hSymm hInv

end Quantum

section Pseudopotential

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Watson's pseudopotential.** Near equilibrium, the scalar left by the Darling–Dennison
ordering, evaluated on complex functions of the normal coordinates with `μ = I'⁻¹` and
`s = (det μ)^{1/4}`, is `U = −(ħ²/8) Σ_a μ_aa`. -/
theorem watsonHamiltonian_pseudopotential (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (hM : ∑ α, m α ≠ 0) (ħ : ℝ) :
    ∀ᶠ Q in nhds (0 : κ → ℝ),
      orderingPotential ħ (zetaComplex m c) modeCoord modeDeriv (reciprocalInertiaFn m a c)
          (darlingDennisonFn m a c) (darlingDennisonFn m a c)⁻¹ Q =
        -((ħ : ℂ) ^ 2 / 8) * ∑ i, reciprocalInertiaFn m a c i i Q :=
  watson_pseudopotential_eventually m a c hCOM hTrans hOrtho hEckart hSpan hIePos hM ħ

end Pseudopotential

section ClassicalComponents

/-! Component results of the classical derivation, the sum rules and the pseudopotential algebra,
re-exposed with their hypotheses intact. -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Eckart-frame kinetic energy.** `T = ½ ωᵀ I ω + ω·Λ Q̇ + ½ |Q̇|²`. -/
theorem watsonHamiltonian_kineticEnergy [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    rovibKineticEnergy m a c Q ω Qdot =
      (1 / 2) * (ω ⬝ᵥ (inertiaTensor m (bodyPosition a c Q) *ᵥ ω)) +
        ω ⬝ᵥ (coriolisMatrix m c Q *ᵥ Qdot) + (1 / 2) * (Qdot ⬝ᵥ Qdot) :=
  rovibKineticEnergy_eq m a c hOrtho hEckart Q ω Qdot

/-- `J` and `P` are the conjugate momenta: the derivative of `T` along any velocity direction
`(e, y)` is `J·e + P·y`. No Eckart or orthonormality hypothesis is needed. -/
theorem watsonHamiltonian_momenta_gradient (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (ω e : Fin 3 → ℝ) (Qdot y : κ → ℝ) :
    HasDerivAt (fun t : ℝ => rovibKineticEnergy m a c Q (ω + t • e) (Qdot + t • y))
      (bodyAngularMomentum m a c Q ω Qdot ⬝ᵥ e + vibrationalMomentum m a c Q ω Qdot ⬝ᵥ y) 0 :=
  hasDerivAt_rovibKineticEnergy m a c Q ω e Qdot y

/-- `J = I ω + Λ Q̇`. -/
theorem watsonHamiltonian_angularMomentum (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    bodyAngularMomentum m a c Q ω Qdot =
      inertiaTensor m (bodyPosition a c Q) *ᵥ ω + coriolisMatrix m c Q *ᵥ Qdot :=
  bodyAngularMomentum_eq m a c hEckart Q ω Qdot

/-- `P = Λᵀ ω + Q̇`. -/
theorem watsonHamiltonian_vibrationalMomentum [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    vibrationalMomentum m a c Q ω Qdot = (coriolisMatrix m c Q)ᵀ *ᵥ ω + Qdot :=
  vibrationalMomentum_eq m a c hOrtho hEckart Q ω Qdot

/-- `J − π = I' ω`, where `π = Λ P` is the vibrational angular momentum. -/
theorem watsonHamiltonian_angularMomentum_sub_vibrational [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    bodyAngularMomentum m a c Q ω Qdot -
        coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot =
      effectiveInertia m a c Q *ᵥ ω :=
  bodyAngularMomentum_sub_vibrational_eq m a c hOrtho hEckart Q ω Qdot

/-- The angular velocity is recovered from the momenta: `ω = μ (J − π)`. -/
theorem watsonHamiltonian_angularVelocity [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (hDet : (effectiveInertia m a c Q).det ≠ 0) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    ω = (effectiveInertia m a c Q)⁻¹ *ᵥ (bodyAngularMomentum m a c Q ω Qdot -
        coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot) :=
  angularVelocity_eq m a c hOrtho hEckart Q hDet ω Qdot

/-- **Watson's classical Hamiltonian.** For an invertible effective inertia tensor,
`H = ½ (J − π)·μ (J − π) + ½ P·P + V` with `μ = I'⁻¹` and `π = Λ P`. -/
theorem watsonHamiltonian_legendre [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (V : (κ → ℝ) → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (hDet : (effectiveInertia m a c Q).det ≠ 0) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    rovibHamiltonian m a c V Q ω Qdot =
      (1 / 2) * ((bodyAngularMomentum m a c Q ω Qdot -
          coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot) ⬝ᵥ
        ((effectiveInertia m a c Q)⁻¹ *ᵥ (bodyAngularMomentum m a c Q ω Qdot -
          coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot))) +
      (1 / 2) * (vibrationalMomentum m a c Q ω Qdot ⬝ᵥ vibrationalMomentum m a c Q ω Qdot) +
      V Q :=
  watson_classical_hamiltonian m a c V hOrtho hEckart Q hDet ω Qdot

/-- `ωᵀ I' ω = 2 T(ω, Q̇ = −Λᵀ ω)`: the effective inertia quadratic form is twice the kinetic
energy of the motion with the vibrational velocities that cancel the Coriolis momentum. -/
theorem watsonHamiltonian_effectiveInertia_quadratic [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) :
    ω ⬝ᵥ (effectiveInertia m a c Q *ᵥ ω) =
      2 * rovibKineticEnergy m a c Q ω (-((coriolisMatrix m c Q)ᵀ *ᵥ ω)) :=
  effectiveInertia_quadratic_eq m a c hOrtho hEckart Q ω

/-- For nonnegative masses the effective inertia tensor is positive semidefinite. -/
theorem watsonHamiltonian_effectiveInertia_nonneg [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (hMass : ∀ α, 0 ≤ m α)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) :
    0 ≤ ω ⬝ᵥ (effectiveInertia m a c Q *ᵥ ω) :=
  effectiveInertia_quadratic_nonneg m a c hMass hOrtho hEckart Q ω

/-- **Watson's factorisation.** If the vibrational modes together with the rigid translations
and rotations span all displacements, the reference geometry is centred and nonlinear, and the
modes satisfy the Eckart and translational conditions, then
`I' = I'' I_e⁻¹ I''` with `I'' = I_e + ½ Σ_k a^{(k)} Q_k`. -/
theorem watsonHamiltonian_effectiveInertia_factorization [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) :
    effectiveInertia m a c Q =
      watsonHalfInertia m a c Q * (inertiaTensor m a)⁻¹ * watsonHalfInertia m a c Q :=
  effectiveInertia_factorization m a c hCOM hTrans hOrtho hEckart hSpan hIe Q

/-- `det I' · det I_e = (det I'')²`. -/
theorem watsonHamiltonian_effectiveInertia_det [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) :
    (effectiveInertia m a c Q).det * (inertiaTensor m a).det =
      (watsonHalfInertia m a c Q).det ^ 2 :=
  effectiveInertia_det m a c hCOM hTrans hOrtho hEckart hSpan hIe Q

/-- Near the reference geometry the effective inertia tensor is invertible, so the hypothesis
`hDet` of `watson_classical_hamiltonian` holds for all `Q` in a neighbourhood of `0`. -/
theorem watsonHamiltonian_effectiveInertia_invertible_near_equilibrium [DecidableEq κ] (m : ι → ℝ)
    (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) :
    ∀ᶠ Q in nhds (0 : κ → ℝ), (effectiveInertia m a c Q).det ≠ 0 :=
  effectiveInertia_det_ne_zero_eventually m a c hCOM hTrans hOrtho hEckart hSpan hIe

/-- **Completeness relation (Parseval form).** For a complete set of Eckart normal modes,
`Σ_k ⟨c_k, x⟩ ⟨c_k, y⟩ = ⟨x, y⟩ − M⁻¹ (Σ m x)·(Σ m y) − ρ(x)·I_e⁻¹ ρ(y)` for all displacement
fields `x`, `y`, where `⟨·,·⟩` is the mass-weighted inner product, `M = Σ m` and
`ρ(x) = Σ m a × x`. -/
theorem watsonHamiltonian_mode_completeness [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (x y : ι → Fin 3 → ℝ) :
    ∑ k, massDot m (fun α => c α k) x * massDot m (fun α => c α k) y =
      massDot m x y - (∑ α, m α)⁻¹ * ((∑ α, m α • x α) ⬝ᵥ (∑ α, m α • y α)) -
        rotMoment m a x ⬝ᵥ ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a y) :=
  modeSum_parseval m a c hCOM hTrans hOrtho hEckart hSpan hIe hM x y

/-- **Inertia derivatives as mode projections.** Under the Eckart condition,
`uᵀ a^{(k)} v = 2 ⟨c_k, W_uv⟩`. -/
theorem watsonHamiltonian_inertiaFirstOrder_mode (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (k : κ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v) =
      2 * massDot m (fun α => c α k) (rotRotField a u v) :=
  inertiaFirstOrder_mode_eq m a c hEckart k u v

/-- `ρ(u × x) = ½ A(x) u` for a field with `Σ m a × x = 0`. -/
theorem watsonHamiltonian_rotMoment_cross (m : ι → ℝ) (a x : ι → Fin 3 → ℝ) (u : Fin 3 → ℝ)
    (hEck : ∑ α, m α • (a α ⨯₃ x α) = 0) :
    rotMoment m a (fun α => u ⨯₃ x α) = (1 / 2 : ℝ) • (inertiaFirstOrder m a x *ᵥ u) :=
  rotMoment_cross_eq m a x u hEck

/-- `u · ζ_kl = ⟨c_l, u × c_k⟩`. -/
theorem watsonHamiltonian_coriolisZeta_dot (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (k l : κ) (u : Fin 3 → ℝ) :
    u ⬝ᵥ coriolisZeta m c k l = massDot m (fun α => c α l) (fun α => u ⨯₃ c α k) :=
  coriolisZeta_dot_eq m c k l u

/-- **Watson's inertia-derivative sum rule.** For a complete set of Eckart normal modes,
`Σ_k (uᵀ a^{(k)} v)(u'ᵀ a^{(k)} v') = 4 [⟨W_uv, W_u'v'⟩ − ρ(W_uv)·I_e⁻¹ ρ(W_u'v')]`. -/
theorem watsonHamiltonian_inertiaFirstOrder_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (u v u' v' : Fin 3 → ℝ) :
    ∑ k, (u ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v)) *
        (u' ⬝ᵥ (inertiaFirstOrder m a (fun α => c α k) *ᵥ v')) =
      4 * (massDot m (rotRotField a u v) (rotRotField a u' v') -
        rotMoment m a (rotRotField a u v) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a (rotRotField a u' v'))) :=
  inertiaFirstOrder_sum_rule m a c hCOM hTrans hOrtho hEckart hSpan hIe hM u v u' v'

/-- **Meal–Polo Coriolis sum rule.** For a complete set of Eckart normal modes,
`Σ_l (u·ζ_kl)(u'·ζ_k'l) = ⟨u × c_k, u' × c_k'⟩ − ¼ (a^{(k)} u)·I_e⁻¹ (a^{(k')} u')`. -/
theorem watsonHamiltonian_coriolisZeta_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k k' : κ) (u u' : Fin 3 → ℝ) :
    ∑ l, (u ⬝ᵥ coriolisZeta m c k l) * (u' ⬝ᵥ coriolisZeta m c k' l) =
      massDot m (fun α => u ⨯₃ c α k) (fun α => u' ⨯₃ c α k') -
        (1 / 4 : ℝ) * ((inertiaFirstOrder m a (fun α => c α k) *ᵥ u) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ (inertiaFirstOrder m a (fun α => c α k') *ᵥ u'))) :=
  coriolisZeta_sum_rule m a c hCOM hTrans hOrtho hEckart hSpan hIe hM k k' u u'

/-- **Mixed Coriolis–inertia sum rule.** For a complete set of Eckart normal modes,
`Σ_l (u·ζ_kl)(u'ᵀ a^{(l)} v') = 2 [⟨u × c_k, W_u'v'⟩ − ½ (a^{(k)} u)·I_e⁻¹ ρ(W_u'v')]`. -/
theorem watsonHamiltonian_coriolisZeta_inertiaFirstOrder_sum_rule [DecidableEq κ] (m : ι → ℝ)
    (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k : κ) (u u' v' : Fin 3 → ℝ) :
    ∑ l, (u ⬝ᵥ coriolisZeta m c k l) *
        (u' ⬝ᵥ (inertiaFirstOrder m a (fun α => c α l) *ᵥ v')) =
      2 * (massDot m (fun α => u ⨯₃ c α k) (rotRotField a u' v') -
        (1 / 2 : ℝ) * ((inertiaFirstOrder m a (fun α => c α k) *ᵥ u) ⬝ᵥ
          ((inertiaTensor m a)⁻¹ *ᵥ rotMoment m a (rotRotField a u' v')))) :=
  coriolisZeta_inertiaFirstOrder_sum_rule m a c hCOM hTrans hOrtho hEckart hSpan hIe hM k u u' v'

/-- Jacobi's formula for `3 × 3` matrices along a line. -/
theorem watsonHamiltonian_jacobi_det_line (N B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => (N + t • B).det) (adjugate N * B).trace 0 :=
  hasDerivAt_det_line N B

/-- **Logarithmic derivative of `det I''`.** `∂_k ln det I'' = ½ tr(I''⁻¹ a^{(k)})` wherever
`det I'' ≠ 0`. -/
theorem watsonHamiltonian_logDet_halfInertia_deriv [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (k : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log (watsonHalfInertia m a c (Q + t • Pi.single k 1)).det)
      ((1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *
        inertiaFirstOrder m a (fun α => c α k)).trace) 0 :=
  hasDerivAt_log_det_watsonHalfInertia m a c Q k hN

/-- `ln det μ = ln det I_e − 2 ln det I''` for `μ = I'⁻¹` (from Watson's factorisation). -/
theorem watsonHamiltonian_logDet_reciprocalInertia [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    Real.log ((effectiveInertia m a c Q)⁻¹).det =
      Real.log (inertiaTensor m a).det - 2 * Real.log (watsonHalfInertia m a c Q).det :=
  log_det_reciprocalInertia m a c hCOM hTrans hOrtho hEckart hSpan hIe Q hN

/-- **Darling–Dennison weight.** For `s = (det μ)^{1/4}`, `∂_k ln s = −¼ tr(I''⁻¹ a^{(k)})`. -/
theorem watsonHamiltonian_darlingDennisonWeight_logDeriv [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) (k : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ((effectiveInertia m a c (Q + t • Pi.single k 1))⁻¹).det / 4)
      (-(1 / 4 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *
        inertiaFirstOrder m a (fun α => c α k)).trace) 0 :=
  hasDerivAt_log_darlingDennisonWeight m a c hCOM hTrans hOrtho hEckart hSpan hIe Q k hN

theorem watsonHamiltonian_modeInertia_sum_rule [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (p q r s : Fin 3) :
    ∑ k, modeInertia m a c k p q * modeInertia m a c k r s =
      sumRuleTensor (secondMoment m a) (inertiaTensor m a)⁻¹ p q r s :=
  modeInertia_sum_rule m a c hCOM hTrans hOrtho hEckart hSpan hIe hM p q r s

/-- **Coriolis action on the inertia derivatives (Watson).** For a complete set of Eckart normal
modes, `Σ_l ζ^b_kl B_l = δ_b(B_k)`: the vibrational angular momentum acts on the first-order
inertia tensors as the infinitesimal rotation `δ_b`. -/
theorem watsonHamiltonian_coriolis_modeInertia [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (k : κ) (b : Fin 3) :
    ∑ l, coriolisZeta m c k l b • modeInertia m a c l =
      rotDir (inertiaTensor m a) (inertiaTensor m a)⁻¹ b (modeInertia m a c k) :=
  zeta_modeInertia_sum m a c hCOM hTrans hOrtho hEckart hSpan hIe hM k b

/-- **Pointwise pseudopotential identity.** With `K = I''⁻¹`, `L = I_e⁻¹`, the inertia
derivatives `B_k`, the Coriolis action `Σ_l y_il B_l = δ_i(I'' − I_e)` and the tensor sum rule,
the three groups of terms of the ordering potential (with `v_l = −½ tr(K B_l)`,
`w_i = Σ_l y_il v_l`, and the derivatives of `μ w` and `v` written through `−K B_l K`) add up
to `−¼ tr(K I_e K) = −¼ Σ_a μ_aa`. -/
theorem watsonHamiltonian_pseudopotential_pointwise (S J K L X : Matrix (Fin 3) (Fin 3) ℝ)
    (B : κ → Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → κ → ℝ)
    (hJS : J = S.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - S)
    (hS : Sᵀ = S) (hK : Kᵀ = K) (hX : Xᵀ = X) (hL : Lᵀ = L)
    (hKX : K * X = 1) (hXK : X * K = 1) (hLJ : L * J = 1) (hJL : J * L = 1) (hJ : J.det ≠ 0)
    (hRot : ∀ i, ∑ l, y i l • B l = rotDir J L i (X - J))
    (hT : ∀ p q r s, ∑ k, B k p q * B k r s = sumRuleTensor S L p q r s) :
    ∑ i, ∑ j, (K * J * K) i j * (∑ l, y i l * (-(1 / 2 : ℝ) * (K * B l).trace)) *
        (∑ l, y j l * (-(1 / 2 : ℝ) * (K * B l).trace)) -
      ∑ i, ∑ l, y i l * omegaVariation J K i (-(K * B l * K)) +
      ∑ k, ((-(1 / 2 : ℝ) * (K * B k).trace) ^ 2 - (1 / 2) * (K * B k * K * B k).trace) =
      -(1 / 4) * (K * J * K).trace :=
  watson_pseudopotential_pointwise S J K L X B y hJS hS hK hX hL hKX hXK hLJ hJL hJ hRot hT

/-- `d/dt (N + t B)⁻¹ = −N⁻¹ B N⁻¹` at `t = 0`, entrywise. -/
theorem watsonHamiltonian_inverse_line_deriv (N B : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0) (p q : Fin 3) :
    HasDerivAt (fun t : ℝ => (N + t • B)⁻¹ p q) ((-(N⁻¹ * B * N⁻¹)) p q) 0 :=
  hasDerivAt_inv_line N B hN p q

end ClassicalComponents

section QuantumComponents

variable {F A κ : Type*} [CommRing F] [Algebra ℂ F] [Ring A] [Algebra ℂ A] [Fintype κ]

/-- `[J_a − π_a, f] = iħ D_a f`: the commutator of `J_a − π_a` with a function of `Q`. -/
theorem watsonHamiltonian_vibAngMom_commutator (φ : F →ₐ[ℂ] A) (ħ : ℝ) (J : Fin 3 → A) (P : κ → A) (q : κ → F)
    (ζ : Fin 3 → κ → κ → ℂ) (dQ : κ → F → F)
    (hJ : ∀ a f, J a * φ f = φ f * J a)
    (hP : ∀ k f, P k * φ f - φ f * P k = (-(Complex.I * ħ)) • φ (dQ k f)) (a : Fin 3) (f : F) :
    (J a - quantumVibAngMom φ ζ q P a) * φ f =
      φ f * (J a - quantumVibAngMom φ ζ q P a) +
        (Complex.I * ħ) • φ (coriolisDerivation ζ q dQ a f) :=
  vibAngMom_commutator φ ħ J P q ζ dQ hJ hP a f

end QuantumComponents

section PseudopotentialComponents

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Watson's pseudopotential.** In the concrete model (complex functions of the normal
coordinates, `∂_k` the directional derivative, `μ = I'⁻¹`, `s = (det μ)^{1/4}`), the scalar left by
the Darling–Dennison ordering is `U = −(ħ²/8) Σ_a μ_aa` at every configuration with
`det I'' ≠ 0`. -/
theorem watsonHamiltonian_pseudopotential_at (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (hM : ∑ α, m α ≠ 0) (ħ : ℝ) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    orderingPotential ħ (zetaComplex m c) modeCoord modeDeriv (reciprocalInertiaFn m a c)
        (darlingDennisonFn m a c) (darlingDennisonFn m a c)⁻¹ Q =
      -((ħ : ℂ) ^ 2 / 8) * ∑ i, reciprocalInertiaFn m a c i i Q :=
  watson_pseudopotential m a c hCOM hTrans hOrtho hEckart hSpan hIePos hM ħ Q hN

end PseudopotentialComponents

end Coelestis.VibrationRotation
