import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Instances.Matrix

/-!
# Watson's classical vibration-rotation Hamiltonian and Coriolis coupling (VR-13)

**Theory.** Watson (1968) simplified the Darling–Dennison vibration-rotation Hamiltonian of a
nonlinear molecule in the Eckart frame to
`H = ½ Σ_ab (J_a − π_a) μ_ab (J_b − π_b) + ½ Σ_k P_k² + V − ⅛ Σ_a μ_aa` (ħ = 1),
with `μ = I'⁻¹` the effective reciprocal inertia tensor and `π_a = Σ_kl ζ^a_kl Q_k P_l` the
vibrational angular momentum. This file proves the **classical** (commuting-variable) version:
the Hamiltonian of the classical kinetic energy of the atoms in the Eckart frame equals
`½ (J − π)ᵀ μ (J − π) + ½ Σ_k P_k² + V`. The quantum pseudopotential `−⅛ Σ μ_aa` comes from
operator ordering and does not arise in this version.

**Setting.** Atoms `α : ι` with masses `m α`, reference (equilibrium) positions `a α`, and
mass-weighted normal-mode vectors `c α k` for modes `k : κ`, all as body-frame components in
`ℝ³`. The instantaneous body-frame position is `r_α = a_α + Σ_k Q_k c_αk`, the relative
velocity is `ṙ_α = Σ_k Q̇_k c_αk`, and the space-fixed velocity, written in body components, is
`v_α = ω × r_α + ṙ_α` for body angular velocity `ω`. The kinetic energy is the atomic one,
`T = ½ Σ_α m_α |v_α|²`. Its conjugate momenta are defined physically: the body-frame angular
momentum `J = Σ_α m_α r_α × v_α` and the mode momenta `P_k = Σ_α m_α c_αk · v_α`; the
Hamiltonian is the Legendre transform `H = J·ω + P·Q̇ − T + V(Q)`.

**Assumptions** (explicit hypotheses):
* `hOrtho`: mass-weighted orthonormality of the mode vectors, `Σ_α m_α c_αk · c_αl = δ_kl`;
* `hEckart`: the rotational Eckart condition, `Σ_α m_α a_α × c_αk = 0` for each mode. This is
  the condition `Σ_α m_α a_α × r_α = 0` of VR-02 (identity frame, origin at the centre of mass)
  required for every value of the normal coordinates;
* `hDet`: the effective inertia tensor `I' = I(r) − Λ Λᵀ` is invertible (nonlinear molecule,
  away from singular configurations); `hMass` (nonnegative masses) only for semidefiniteness.

**Derived, not assumed.** With the inertia tensor `I(r) = Σ m (|r|² 1 − r rᵀ)`, the Coriolis
constants `ζ^a_kl = Σ_α m_α (c_αk × c_αl)_a` and the Coriolis matrix `Λ_al = Σ_k Q_k ζ^a_kl`
(all built from the geometry):
* `rovibKineticEnergy_eq`: `T = ½ ωᵀ I ω + ω·Λ Q̇ + ½ |Q̇|²` — the Eckart condition removes the
  reference-geometry Coriolis term and leaves exactly the ζ coupling;
* `hasDerivAt_rovibKineticEnergy`: `J` and `P` are the velocity gradient of `T`;
* `bodyAngularMomentum_eq`, `vibrationalMomentum_eq`: `J = I ω + Λ Q̇`, `P = Λᵀ ω + Q̇`;
* `bodyAngularMomentum_sub_vibrational_eq`, `angularVelocity_eq`: `J − π = I' ω` with
  `π = Λ P`, so `ω = μ (J − π)` (block inversion of the kinetic matrix);
* `watson_classical_hamiltonian`: `H = ½ (J − π)·μ (J − π) + ½ P·P + V`;
* `effectiveInertia_quadratic_eq`, `effectiveInertia_quadratic_nonneg`: `ωᵀ I' ω` is twice a
  kinetic energy, hence `I'` is positive semidefinite.
* `effectiveInertia_factorization`: Watson's identity `I' = I'' I_e⁻¹ I''` with
  `I'' = I_e + ½ A(Q)`, `A(Q) = Σ_k a^{(k)} Q_k` the first-order change of the inertia tensor.
  Extra hypotheses: the reference geometry is centred (`hCOM`), the modes carry no momentum
  (`hTrans`), `I_e` is invertible (nonlinear reference), and translations, infinitesimal
  rotations `θ × a_α` and the modes together span every displacement field (`hSpan`,
  completeness of the 3N − 6 normal modes). The proof splits `ω × d_α` into its rotational and
  vibrational parts and uses `Σ_α m_α a_α × (ω × d_α) = ½ A ω` (Eckart condition).
* `effectiveInertia_det`, `effectiveInertia_det_ne_zero_eventually`:
  `det I' · det I_e = (det I'')²`, so `hDet` holds for all `Q` near the reference geometry.

**Not covered.** The quantum operator version: Podolsky/Darling–Dennison ordering, the
commutation relations, the sum rules on `μ` and the pseudopotential `−(ħ²/8) Σ μ_aa`; the
construction of the Eckart frame itself (VR-02) and of normal modes from a force field;
translation and the centre-of-mass motion (the origin is taken at the centre of mass);
linear molecules (where `I'` is singular); and invertibility of `I'` far from the reference
geometry, which stays an explicit hypothesis of the Hamiltonian theorems. The quantum ordering
step (minus the sum rule) is in `VibrationRotation.WatsonQuantumOrdering`.

Catalogue id: VR-13. Written by Claude Opus 5.5 medium. Statements; proofs in
`Coelestis/VibrationRotation/WatsonClassicalHamiltonian.lean`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Body-frame position `r_α = a_α + Σ_k Q_k c_αk` at normal coordinates `Q`. -/
noncomputable def bodyPosition (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (α : ι) :
    Fin 3 → ℝ :=
  a α + ∑ k, Q k • c α k

/-- Body-frame relative velocity `ṙ_α = Σ_k Q̇_k c_αk`. -/
noncomputable def bodyVelocity (c : ι → κ → Fin 3 → ℝ) (Qdot : κ → ℝ) (α : ι) : Fin 3 → ℝ :=
  ∑ k, Qdot k • c α k

/-- Space-fixed velocity in body components, `v_α = ω × r_α + ṙ_α`. -/
noncomputable def frameVelocity (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ)
    (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) (α : ι) : Fin 3 → ℝ :=
  ω ⨯₃ bodyPosition a c Q α + bodyVelocity c Qdot α

/-- Classical kinetic energy of the atoms, `T = ½ Σ_α m_α |v_α|²`. -/
noncomputable def rovibKineticEnergy (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) : ℝ :=
  (1 / 2) * ∑ α, m α * (frameVelocity a c Q ω Qdot α ⬝ᵥ frameVelocity a c Q ω Qdot α)

/-- Instantaneous inertia tensor `I = Σ_α m_α (|r_α|² 1 − r_α r_αᵀ)`. -/
noncomputable def inertiaTensor (m : ι → ℝ) (r : ι → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • ((r α ⬝ᵥ r α) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecMulVec (r α) (r α))

/-- Coriolis coupling constants `ζ_kl = Σ_α m_α c_αk × c_αl` (vector over the axes `a`). -/
noncomputable def coriolisZeta (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (k l : κ) : Fin 3 → ℝ :=
  ∑ α, m α • (c α k ⨯₃ c α l)

/-- Coriolis matrix `Λ_al = Σ_k Q_k ζ^a_kl`; the vibrational angular momentum is `π = Λ P`. -/
noncomputable def coriolisMatrix (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) :
    Matrix (Fin 3) κ ℝ :=
  Matrix.of fun i l => ∑ k, Q k * coriolisZeta m c k l i

/-- Watson's effective inertia tensor `I' = I(r) − Λ Λᵀ`, i.e.
`I'_ab = I_ab − Σ_klm ζ^a_km ζ^b_lm Q_k Q_l`; `μ = I'⁻¹`. -/
noncomputable def effectiveInertia (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  inertiaTensor m (bodyPosition a c Q) - coriolisMatrix m c Q * (coriolisMatrix m c Q)ᵀ

/-- Body-frame total angular momentum `J = Σ_α m_α r_α × v_α`. -/
noncomputable def bodyAngularMomentum (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) : Fin 3 → ℝ :=
  ∑ α, m α • (bodyPosition a c Q α ⨯₃ frameVelocity a c Q ω Qdot α)

/-- Momentum conjugate to the normal coordinate `Q_k`, `P_k = Σ_α m_α c_αk · v_α`. -/
noncomputable def vibrationalMomentum (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) : κ → ℝ :=
  fun k => ∑ α, m α * (c α k ⬝ᵥ frameVelocity a c Q ω Qdot α)

/-- Legendre-transform energy `H = J·ω + P·Q̇ − T + V(Q)`, as a function of the velocities. -/
noncomputable def rovibHamiltonian (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (V : (κ → ℝ) → ℝ) (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) : ℝ :=
  bodyAngularMomentum m a c Q ω Qdot ⬝ᵥ ω + vibrationalMomentum m a c Q ω Qdot ⬝ᵥ Qdot -
    rovibKineticEnergy m a c Q ω Qdot + V Q

/-! ### Kinetic energy in the Eckart frame -/

/-- **Eckart-frame kinetic energy.** `T = ½ ωᵀ I ω + ω·Λ Q̇ + ½ |Q̇|²`. -/
theorem rovibKineticEnergy_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    rovibKineticEnergy m a c Q ω Qdot =
      (1 / 2) * (ω ⬝ᵥ (inertiaTensor m (bodyPosition a c Q) *ᵥ ω)) +
        ω ⬝ᵥ (coriolisMatrix m c Q *ᵥ Qdot) + (1 / 2) * (Qdot ⬝ᵥ Qdot) := by
  sorry

/-! ### Conjugate momenta -/

/-- `J = I ω + Λ Q̇`. -/
theorem bodyAngularMomentum_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    bodyAngularMomentum m a c Q ω Qdot =
      inertiaTensor m (bodyPosition a c Q) *ᵥ ω + coriolisMatrix m c Q *ᵥ Qdot := by
  sorry

/-- `P = Λᵀ ω + Q̇`. -/
theorem vibrationalMomentum_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    vibrationalMomentum m a c Q ω Qdot = (coriolisMatrix m c Q)ᵀ *ᵥ ω + Qdot := by
  sorry

/-! ### Watson's classical Hamiltonian -/

/-- `J − π = I' ω`, where `π = Λ P` is the vibrational angular momentum. -/
theorem bodyAngularMomentum_sub_vibrational_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    bodyAngularMomentum m a c Q ω Qdot -
        coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot =
      effectiveInertia m a c Q *ᵥ ω := by
  sorry

/-- The angular velocity is recovered from the momenta: `ω = μ (J − π)`. -/
theorem angularVelocity_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (hDet : (effectiveInertia m a c Q).det ≠ 0) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    ω = (effectiveInertia m a c Q)⁻¹ *ᵥ (bodyAngularMomentum m a c Q ω Qdot -
        coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot) := by
  sorry

/-- **Watson's classical Hamiltonian.** For an invertible effective inertia tensor,
`H = ½ (J − π)·μ (J − π) + ½ P·P + V` with `μ = I'⁻¹` and `π = Λ P`. -/
theorem watson_classical_hamiltonian [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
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
      V Q := by
  sorry

/-! ### The momenta are the velocity gradient of the kinetic energy -/

/-- `J` and `P` are the conjugate momenta: the derivative of `T` along any velocity direction
`(e, y)` is `J·e + P·y`. No Eckart or orthonormality hypothesis is needed. -/
theorem hasDerivAt_rovibKineticEnergy (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (ω e : Fin 3 → ℝ) (Qdot y : κ → ℝ) :
    HasDerivAt (fun t : ℝ => rovibKineticEnergy m a c Q (ω + t • e) (Qdot + t • y))
      (bodyAngularMomentum m a c Q ω Qdot ⬝ᵥ e + vibrationalMomentum m a c Q ω Qdot ⬝ᵥ y) 0 := by
  sorry

/-- `ωᵀ I' ω = 2 T(ω, Q̇ = −Λᵀ ω)`: the effective inertia quadratic form is twice the kinetic
energy of the motion with the vibrational velocities that cancel the Coriolis momentum. -/
theorem effectiveInertia_quadratic_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) :
    ω ⬝ᵥ (effectiveInertia m a c Q *ᵥ ω) =
      2 * rovibKineticEnergy m a c Q ω (-((coriolisMatrix m c Q)ᵀ *ᵥ ω)) := by
  sorry

/-- For nonnegative masses the effective inertia tensor is positive semidefinite. -/
theorem effectiveInertia_quadratic_nonneg [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (hMass : ∀ α, 0 ≤ m α)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) :
    0 ≤ ω ⬝ᵥ (effectiveInertia m a c Q *ᵥ ω) := by
  sorry

/-! ### Watson's factorisation of the effective inertia tensor -/

/-- First-order change of the inertia tensor, `A(d) = Σ_α m_α (2 (a_α·d_α) 1 − a_α d_αᵀ − d_α a_αᵀ)`;
for `d = Σ_k Q_k c_k` this is Watson's `Σ_k a^{(k)} Q_k`. -/
noncomputable def inertiaFirstOrder (m : ι → ℝ) (a d : ι → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ α, m α • ((2 * (a α ⬝ᵥ d α)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - vecMulVec (a α) (d α) -
    vecMulVec (d α) (a α))

/-- Watson's `I'' = I_e + ½ A(d)` at normal coordinates `Q`. -/
noncomputable def watsonHalfInertia (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  inertiaTensor m a + (1 / 2 : ℝ) • inertiaFirstOrder m a (bodyVelocity c Q)

/-- **Watson's factorisation.** If the vibrational modes together with the rigid translations
and rotations span all displacements, the reference geometry is centred and nonlinear, and the
modes satisfy the Eckart and translational conditions, then
`I' = I'' I_e⁻¹ I''` with `I'' = I_e + ½ Σ_k a^{(k)} Q_k`. -/
theorem effectiveInertia_factorization [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) :
    effectiveInertia m a c Q =
      watsonHalfInertia m a c Q * (inertiaTensor m a)⁻¹ * watsonHalfInertia m a c Q := by
  sorry

/-- `det I' · det I_e = (det I'')²`. -/
theorem effectiveInertia_det [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) :
    (effectiveInertia m a c Q).det * (inertiaTensor m a).det =
      (watsonHalfInertia m a c Q).det ^ 2 := by
  sorry

/-- Near the reference geometry the effective inertia tensor is invertible, so the hypothesis
`hDet` of `watson_classical_hamiltonian` holds for all `Q` in a neighbourhood of `0`. -/
theorem effectiveInertia_det_ne_zero_eventually [DecidableEq κ] (m : ι → ℝ)
    (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) :
    ∀ᶠ Q in nhds (0 : κ → ℝ), (effectiveInertia m a c Q).det ≠ 0 := by
  sorry

end Coelestis.VibrationRotation
