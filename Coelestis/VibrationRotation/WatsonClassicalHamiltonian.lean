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

Catalogue id: VR-13. Written by Claude Opus 5.5 medium.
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

private lemma inertia_quad (m : ι → ℝ) (r : ι → Fin 3 → ℝ) (ω : Fin 3 → ℝ) :
    ω ⬝ᵥ (inertiaTensor m r *ᵥ ω) = ∑ α, m α * ((ω ⨯₃ r α) ⬝ᵥ (ω ⨯₃ r α)) := by
  simp only [inertiaTensor, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, cross_apply, smul_eq_mul]
  simp
  ring

/-- Column `k` of the Coriolis matrix: `Σ_α m_α r_α × c_αk = Σ_j Q_j ζ_jk`, using the Eckart
condition. -/
private lemma sum_cross_mode (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (k : κ) :
    ∑ α, m α • (bodyPosition a c Q α ⨯₃ c α k) = fun i => coriolisMatrix m c Q i k := by
  have hSplit : ∀ α, bodyPosition a c Q α ⨯₃ c α k =
      a α ⨯₃ c α k + ∑ j, Q j • (c α j ⨯₃ c α k) := by
    intro α
    simp only [bodyPosition, map_add, map_sum, map_smul, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [hSplit, smul_add, Finset.sum_add_distrib, hEckart k, zero_add, Finset.smul_sum,
    smul_smul]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coriolisMatrix, coriolisZeta,
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `Σ_α m_α r_α × (Σ_l x_l c_αl) = Λ x`. -/
private lemma sum_cross_modeSum (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (x : κ → ℝ) :
    ∑ α, m α • (bodyPosition a c Q α ⨯₃ bodyVelocity c x α) = coriolisMatrix m c Q *ᵥ x := by
  have hLin : ∀ α, bodyPosition a c Q α ⨯₃ bodyVelocity c x α =
      ∑ l, x l • (bodyPosition a c Q α ⨯₃ c α l) := by
    intro α
    simp only [bodyVelocity, map_sum, map_smul]
  simp only [hLin, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hCol : ∀ l, ∑ α, (m α * x l) • (bodyPosition a c Q α ⨯₃ c α l) =
      x l • fun i => coriolisMatrix m c Q i l := by
    intro l
    rw [← sum_cross_mode m a c Q hEckart l, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [smul_smul, mul_comm]
  simp only [hCol]
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma sum3_rotate {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Mode orthonormality turns the mass-weighted product of `Σ_l x_l c_αl` and `Σ_l y_l c_αl`
into `x ⬝ y`. -/
private lemma sum_mass_modeSum_dot [DecidableEq κ] (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0) (x y : κ → ℝ) :
    ∑ α, m α * (bodyVelocity c x α ⬝ᵥ bodyVelocity c y α) = x ⬝ᵥ y := by
  simp only [bodyVelocity, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Finset.mul_sum]
  rw [sum3_rotate]
  have hk : ∀ l k, ∑ α, m α * (y l * (x k * (c α k ⬝ᵥ c α l))) =
      if k = l then x l * y l else 0 := by
    intro l k
    have hSum : ∑ α, m α * (y l * (x k * (c α k ⬝ᵥ c α l))) =
        y l * x k * ∑ α, m α * (c α k ⬝ᵥ c α l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hSum, hOrtho k l]
    split_ifs with hkl
    · subst hkl; ring
    · ring
  simp only [dotProduct] at hk ⊢
  simp only [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Kinetic energy in the Eckart frame -/

/-- **Eckart-frame kinetic energy.** `T = ½ ωᵀ I ω + ω·Λ Q̇ + ½ |Q̇|²`. -/
theorem rovibKineticEnergy_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    rovibKineticEnergy m a c Q ω Qdot =
      (1 / 2) * (ω ⬝ᵥ (inertiaTensor m (bodyPosition a c Q) *ᵥ ω)) +
        ω ⬝ᵥ (coriolisMatrix m c Q *ᵥ Qdot) + (1 / 2) * (Qdot ⬝ᵥ Qdot) := by
  have hCor : ∑ α, m α * ((ω ⨯₃ bodyPosition a c Q α) ⬝ᵥ bodyVelocity c Qdot α) =
      ω ⬝ᵥ (coriolisMatrix m c Q *ᵥ Qdot) := by
    have hTrip : ∀ α, (ω ⨯₃ bodyPosition a c Q α) ⬝ᵥ bodyVelocity c Qdot α =
        ω ⬝ᵥ (bodyPosition a c Q α ⨯₃ bodyVelocity c Qdot α) := fun α => by
      rw [dotProduct_comm, triple_product_permutation]
    simp only [hTrip, ← sum_cross_modeSum m a c Q hEckart Qdot, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
  have hExp : ∀ α, frameVelocity a c Q ω Qdot α ⬝ᵥ frameVelocity a c Q ω Qdot α =
      (ω ⨯₃ bodyPosition a c Q α) ⬝ᵥ (ω ⨯₃ bodyPosition a c Q α) +
        2 * ((ω ⨯₃ bodyPosition a c Q α) ⬝ᵥ bodyVelocity c Qdot α) +
          bodyVelocity c Qdot α ⬝ᵥ bodyVelocity c Qdot α := fun α => by
    simp only [frameVelocity, add_dotProduct, dotProduct_add,
      dotProduct_comm (bodyVelocity c Qdot α)]
    ring
  rw [rovibKineticEnergy, inertia_quad, ← hCor, ← sum_mass_modeSum_dot m c hOrtho Qdot Qdot]
  simp only [hExp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

/-! ### Conjugate momenta -/

/-- `Σ_α m_α r_α × (ω × r_α) = I ω`. -/
lemma watson_sum_cross_rotation (m : ι → ℝ) (r : ι → Fin 3 → ℝ) (ω : Fin 3 → ℝ) :
    ∑ α, m α • (r α ⨯₃ (ω ⨯₃ r α)) = inertiaTensor m r *ᵥ ω := by
  rw [inertiaTensor, sum_mulVec]
  refine Finset.sum_congr rfl fun α _ => ?_
  ext i
  fin_cases i <;>
  simp [cross_apply, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;>
  ring

/-- `J = I ω + Λ Q̇`. -/
theorem bodyAngularMomentum_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    bodyAngularMomentum m a c Q ω Qdot =
      inertiaTensor m (bodyPosition a c Q) *ᵥ ω + coriolisMatrix m c Q *ᵥ Qdot := by
  rw [← watson_sum_cross_rotation, ← sum_cross_modeSum m a c Q hEckart Qdot]
  simp only [bodyAngularMomentum, frameVelocity, map_add, smul_add, Finset.sum_add_distrib]

/-- `P = Λᵀ ω + Q̇`. -/
theorem vibrationalMomentum_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    vibrationalMomentum m a c Q ω Qdot = (coriolisMatrix m c Q)ᵀ *ᵥ ω + Qdot := by
  ext k
  have hRot : ∑ α, m α * (c α k ⬝ᵥ (ω ⨯₃ bodyPosition a c Q α)) =
      ((coriolisMatrix m c Q)ᵀ *ᵥ ω) k := by
    have hTrip : ∀ α, c α k ⬝ᵥ (ω ⨯₃ bodyPosition a c Q α) =
        ω ⬝ᵥ (bodyPosition a c Q α ⨯₃ c α k) := fun α => by
      rw [triple_product_permutation]
    simp only [hTrip]
    rw [show ∑ α, m α * (ω ⬝ᵥ (bodyPosition a c Q α ⨯₃ c α k)) =
        ω ⬝ᵥ ∑ α, m α • (bodyPosition a c Q α ⨯₃ c α k) by
      simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul],
      sum_cross_mode m a c Q hEckart k]
    simp only [mulVec, dotProduct, transpose_apply, mul_comm]
  have hVib : ∑ α, m α * (c α k ⬝ᵥ bodyVelocity c Qdot α) = Qdot k := by
    have hc : ∀ α, c α k = bodyVelocity c (Pi.single k 1) α := fun α => by
      simp [bodyVelocity, Pi.single_apply]
    simp only [hc, sum_mass_modeSum_dot m c hOrtho, single_dotProduct, one_mul]
  simp only [vibrationalMomentum, frameVelocity, dotProduct_add, mul_add, Finset.sum_add_distrib,
    hRot, hVib, Pi.add_apply]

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
  rw [bodyAngularMomentum_eq m a c hEckart, vibrationalMomentum_eq m a c hOrtho hEckart,
    effectiveInertia, sub_mulVec, ← mulVec_mulVec, mulVec_add]
  abel

/-- The angular velocity is recovered from the momenta: `ω = μ (J − π)`. -/
theorem angularVelocity_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (Q : κ → ℝ) (hDet : (effectiveInertia m a c Q).det ≠ 0) (ω : Fin 3 → ℝ) (Qdot : κ → ℝ) :
    ω = (effectiveInertia m a c Q)⁻¹ *ᵥ (bodyAngularMomentum m a c Q ω Qdot -
        coriolisMatrix m c Q *ᵥ vibrationalMomentum m a c Q ω Qdot) := by
  rw [bodyAngularMomentum_sub_vibrational_eq m a c hOrtho hEckart, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet), one_mulVec]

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
  rw [← angularVelocity_eq m a c hOrtho hEckart Q hDet, bodyAngularMomentum_sub_vibrational_eq m a c
    hOrtho hEckart, rovibHamiltonian, rovibKineticEnergy_eq m a c hOrtho hEckart,
    bodyAngularMomentum_eq m a c hEckart, vibrationalMomentum_eq m a c hOrtho hEckart, effectiveInertia]
  set Λ := coriolisMatrix m c Q
  set I := inertiaTensor m (bodyPosition a c Q)
  have hΛ : ω ⬝ᵥ (Λ *ᵥ Qdot) = (Λᵀ *ᵥ ω) ⬝ᵥ Qdot := by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hΛΛ : ω ⬝ᵥ ((Λ * Λᵀ) *ᵥ ω) = (Λᵀ *ᵥ ω) ⬝ᵥ (Λᵀ *ᵥ ω) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  simp only [add_dotProduct, dotProduct_add, sub_mulVec, sub_dotProduct]
  rw [dotProduct_comm (I *ᵥ ω) ω, dotProduct_comm (Λ *ᵥ Qdot) ω, dotProduct_comm (_ *ᵥ ω) ω,
    hΛ, hΛΛ, dotProduct_comm Qdot (Λᵀ *ᵥ ω)]
  ring

/-! ### The momenta are the velocity gradient of the kinetic energy -/

private lemma hasDerivAt_dot_line (v w : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => (v + t • w) ⬝ᵥ (v + t • w)) (2 * (v ⬝ᵥ w)) 0 := by
  have hEq : (fun t : ℝ => (v + t • w) ⬝ᵥ (v + t • w)) =
      fun t => v ⬝ᵥ v + (2 * (v ⬝ᵥ w)) * t + (w ⬝ᵥ w) * t ^ 2 := by
    funext t
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm w v]
    ring
  rw [hEq]
  have hLin : HasDerivAt (fun t : ℝ => (2 * (v ⬝ᵥ w)) * t) (2 * (v ⬝ᵥ w)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (v ⬝ᵥ w))
  have hSq : HasDerivAt (fun t : ℝ => (w ⬝ᵥ w) * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (w ⬝ᵥ w))
  have hAll := ((hasDerivAt_const (0 : ℝ) (v ⬝ᵥ v)).add hLin).add hSq
  convert hAll using 1
  ring

/-- `J` and `P` are the conjugate momenta: the derivative of `T` along any velocity direction
`(e, y)` is `J·e + P·y`. No Eckart or orthonormality hypothesis is needed. -/
theorem hasDerivAt_rovibKineticEnergy (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (ω e : Fin 3 → ℝ) (Qdot y : κ → ℝ) :
    HasDerivAt (fun t : ℝ => rovibKineticEnergy m a c Q (ω + t • e) (Qdot + t • y))
      (bodyAngularMomentum m a c Q ω Qdot ⬝ᵥ e + vibrationalMomentum m a c Q ω Qdot ⬝ᵥ y) 0 := by
  set w : ι → Fin 3 → ℝ := fun α => e ⨯₃ bodyPosition a c Q α + bodyVelocity c y α
  have hLine : ∀ (t : ℝ) α, frameVelocity a c Q (ω + t • e) (Qdot + t • y) α =
      frameVelocity a c Q ω Qdot α + t • w α := by
    intro t α
    simp only [frameVelocity, bodyVelocity, w, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib,
      smul_add, Finset.smul_sum, smul_smul, smul_eq_mul]
    abel
  have hT : (fun t : ℝ => rovibKineticEnergy m a c Q (ω + t • e) (Qdot + t • y)) =
      fun t => (1 / 2) * ∑ α, m α * ((frameVelocity a c Q ω Qdot α + t • w α) ⬝ᵥ
        (frameVelocity a c Q ω Qdot α + t • w α)) := by
    funext t
    simp only [rovibKineticEnergy, hLine]
  rw [hT]
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (x := (0 : ℝ))
    (A := fun α t => m α * ((frameVelocity a c Q ω Qdot α + t • w α) ⬝ᵥ
        (frameVelocity a c Q ω Qdot α + t • w α)))
    (fun α _ => (hasDerivAt_dot_line (frameVelocity a c Q ω Qdot α) (w α)).const_mul (m α))
  convert hSum.const_mul (1 / 2 : ℝ) using 1
  have hJ : ∀ α, (bodyPosition a c Q α ⨯₃ frameVelocity a c Q ω Qdot α) ⬝ᵥ e =
      frameVelocity a c Q ω Qdot α ⬝ᵥ (e ⨯₃ bodyPosition a c Q α) := fun α => by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation]
  have hP : vibrationalMomentum m a c Q ω Qdot ⬝ᵥ y =
      ∑ α, m α * (frameVelocity a c Q ω Qdot α ⬝ᵥ bodyVelocity c y α) := by
    have hDef : vibrationalMomentum m a c Q ω Qdot ⬝ᵥ y =
        ∑ k, (∑ α, m α * (c α k ⬝ᵥ frameVelocity a c Q ω Qdot α)) * y k := rfl
    rw [hDef]
    simp only [Finset.sum_mul, bodyVelocity, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [dotProduct_comm]; ring
  rw [hP, bodyAngularMomentum, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, hJ, w, dotProduct_add, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  ring_nf

/-- `ωᵀ I' ω = 2 T(ω, Q̇ = −Λᵀ ω)`: the effective inertia quadratic form is twice the kinetic
energy of the motion with the vibrational velocities that cancel the Coriolis momentum. -/
theorem effectiveInertia_quadratic_eq [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) :
    ω ⬝ᵥ (effectiveInertia m a c Q *ᵥ ω) =
      2 * rovibKineticEnergy m a c Q ω (-((coriolisMatrix m c Q)ᵀ *ᵥ ω)) := by
  rw [rovibKineticEnergy_eq m a c hOrtho hEckart, effectiveInertia, sub_mulVec, dotProduct_sub,
    ← mulVec_mulVec, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    dotProduct_mulVec ω (coriolisMatrix m c Q), mulVec_transpose]
  ring

/-- For nonnegative masses the effective inertia tensor is positive semidefinite. -/
theorem effectiveInertia_quadratic_nonneg [DecidableEq κ] (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (hMass : ∀ α, 0 ≤ m α)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) :
    0 ≤ ω ⬝ᵥ (effectiveInertia m a c Q *ᵥ ω) := by
  rw [effectiveInertia_quadratic_eq m a c hOrtho hEckart]
  have hT : 0 ≤ rovibKineticEnergy m a c Q ω (-((coriolisMatrix m c Q)ᵀ *ᵥ ω)) := by
    unfold rovibKineticEnergy
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun α _ => mul_nonneg (hMass α) ?_)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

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

private lemma inertia_add (m : ι → ℝ) (a d : ι → Fin 3 → ℝ) :
    inertiaTensor m (a + d) = inertiaTensor m a + inertiaFirstOrder m a d + inertiaTensor m d := by
  simp only [inertiaTensor, inertiaFirstOrder, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  ext i j
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec,
    Matrix.of_apply, dotProduct, Fin.sum_univ_three, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> ring

private lemma inertia_bilin (m : ι → ℝ) (r : ι → Fin 3 → ℝ) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (inertiaTensor m r *ᵥ v) = ∑ α, m α * ((u ⨯₃ r α) ⬝ᵥ (v ⨯₃ r α)) := by
  simp only [inertiaTensor, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [vecMulVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, cross_apply, smul_eq_mul]
  simp
  ring

private lemma matrix_eq_of_bilin (M N : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (N *ᵥ v)) : M = N := by
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using this

lemma watson_cross_cross_split (a d ω : Fin 3 → ℝ) :
    a ⨯₃ (ω ⨯₃ d) = (1 / 2 : ℝ) • (((2 * (a ⬝ᵥ d)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      vecMulVec a d - vecMulVec d a) *ᵥ ω) + (1 / 2 : ℝ) • (ω ⨯₃ (a ⨯₃ d)) := by
  ext i
  fin_cases i <;>
  simp [cross_apply, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.one_apply] <;> ring

/-- `Σ_α m_α a_α × (ω × d_α) = ½ A(d) ω` when `Σ_α m_α a_α × d_α = 0`. -/
private lemma sum_cross_rot_disp (m : ι → ℝ) (a d : ι → Fin 3 → ℝ) (ω : Fin 3 → ℝ)
    (hEck : ∑ α, m α • (a α ⨯₃ d α) = 0) :
    ∑ α, m α • (a α ⨯₃ (ω ⨯₃ d α)) = (1 / 2 : ℝ) • (inertiaFirstOrder m a d *ᵥ ω) := by
  rw [Finset.sum_congr rfl fun α _ => by rw [watson_cross_cross_split (a α) (d α) ω]]
  simp only [smul_add, Finset.sum_add_distrib]
  have h2 : ∑ α, m α • ((1 / 2 : ℝ) • (ω ⨯₃ (a α ⨯₃ d α))) =
      (1 / 2 : ℝ) • (ω ⨯₃ ∑ α, m α • (a α ⨯₃ d α)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, smul_comm]
  rw [h2, hEck, map_zero, smul_zero, add_zero, inertiaFirstOrder, sum_mulVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_mulVec, smul_comm]

private lemma inertiaFirstOrder_transpose (m : ι → ℝ) (a d : ι → Fin 3 → ℝ) :
    (inertiaFirstOrder m a d)ᵀ = inertiaFirstOrder m a d := by
  ext i j
  simp only [inertiaFirstOrder, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, vecMulVec, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hij : i = j
  · subst hij; ring
  · simp only [hij, Ne.symm hij, ite_false]; ring

/-- `Σ_α m_α c_αk · (ω × d_α) = (Λᵀ ω)_k` for the displacement `d = Σ Q c`. -/
private lemma sum_mode_dot_rot_disp (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0) (Q : κ → ℝ) (ω : Fin 3 → ℝ) (k : κ) :
    ∑ α, m α * (c α k ⬝ᵥ (ω ⨯₃ bodyVelocity c Q α)) = ((coriolisMatrix m c Q)ᵀ *ᵥ ω) k := by
  have hTrip : ∀ α, c α k ⬝ᵥ (ω ⨯₃ bodyVelocity c Q α) =
      ω ⬝ᵥ (bodyPosition a c Q α ⨯₃ c α k) - ω ⬝ᵥ (a α ⨯₃ c α k) := fun α => by
    rw [triple_product_permutation, ← dotProduct_sub, ← LinearMap.sub_apply, ← map_sub]
    simp [bodyPosition, bodyVelocity]
  simp only [hTrip, mul_sub, Finset.sum_sub_distrib]
  have hS : ∀ v : ι → Fin 3 → ℝ, ∑ α, m α * (ω ⬝ᵥ v α) = ω ⬝ᵥ ∑ α, m α • v α := fun v => by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hS, hS, sum_cross_mode m a c Q hEckart k, hEckart k, dotProduct_zero, sub_zero]
  simp only [mulVec, dotProduct, transpose_apply, mul_comm]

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
  set d := bodyVelocity c Q with hd
  set Ie := inertiaTensor m a
  set A := inertiaFirstOrder m a d
  set Λ := coriolisMatrix m c Q
  have hU : IsUnit Ie.det := isUnit_iff_ne_zero.mpr hIe
  have hPos : bodyPosition a c Q = a + d := funext fun α => rfl
  -- linear facts about modes
  have hModeSum : ∀ (z : κ → ℝ) (f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ k, ∑ α, m α • f (c α k) = 0) → ∑ α, m α • f (bodyVelocity c z α) = 0 := by
    intro z f hf
    simp only [bodyVelocity, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [smul_comm (m _) (z k), ← Finset.smul_sum, hf k, smul_zero]
  have hEckZ : ∀ z : κ → ℝ, ∑ α, m α • (a α ⨯₃ bodyVelocity c z α) = 0 := by
    intro z
    simp only [bodyVelocity, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [smul_comm (m _) (z k), ← Finset.smul_sum, hEckart k, smul_zero]
  have hEckD : ∑ α, m α • (a α ⨯₃ d α) = 0 := hEckZ Q
  have hTransD : ∑ α, m α • d α = 0 :=
    hModeSum Q LinearMap.id (fun k => by simpa using hTrans k)
  -- facts on the decomposition of a displacement field
  have hDot : ∀ (x : ι → Fin 3 → ℝ) (t : Fin 3 → ℝ),
      ∑ α, m α * (x α ⬝ᵥ t) = (∑ α, m α • x α) ⬝ᵥ t := fun x t => by
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hDotRot : ∀ (x : ι → Fin 3 → ℝ) (θ : Fin 3 → ℝ),
      ∑ α, m α * (x α ⬝ᵥ (θ ⨯₃ a α)) = θ ⬝ᵥ ∑ α, m α • (a α ⨯₃ x α) := fun x θ => by
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun α _ => by rw [triple_product_permutation]
  have hDotVib : ∀ (x : ι → Fin 3 → ℝ) (z : κ → ℝ),
      ∑ α, m α * (x α ⬝ᵥ bodyVelocity c z α) =
        ∑ k, z k * ∑ α, m α * (c α k ⬝ᵥ x α) := fun x z => by
    simp only [bodyVelocity, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => by
      rw [dotProduct_comm]; ring
  -- the decomposition of `y_α = v × d_α`
  have hRigid : ∀ v : Fin 3 → ℝ, ∃ θ : Fin 3 → ℝ, Ie *ᵥ θ = (1 / 2 : ℝ) • (A *ᵥ v) ∧
      ∀ u : Fin 3 → ℝ, ∑ α, m α * ((u ⨯₃ d α) ⬝ᵥ (v ⨯₃ d α)) =
        θ ⬝ᵥ ((1 / 2 : ℝ) • (A *ᵥ u)) + (Λᵀ *ᵥ u) ⬝ᵥ (Λᵀ *ᵥ v) := by
    intro v
    obtain ⟨t, θ, z, hx⟩ := hSpan fun α => v ⨯₃ d α
    have hy : ∀ α, v ⨯₃ d α = t + θ ⨯₃ a α + bodyVelocity c z α := hx
    -- rotational part
    have hθ : Ie *ᵥ θ = (1 / 2 : ℝ) • (A *ᵥ v) := by
      rw [← sum_cross_rot_disp m a d v hEckD]
      have hSplit : ∀ α, a α ⨯₃ (v ⨯₃ d α) =
          a α ⨯₃ t + a α ⨯₃ (θ ⨯₃ a α) + a α ⨯₃ bodyVelocity c z α := fun α => by
        rw [hy α, map_add, map_add]
      simp only [hSplit, smul_add, Finset.sum_add_distrib, hEckZ z, add_zero]
      have hTr : ∑ α, m α • (a α ⨯₃ t) = 0 := by
        have : ∑ α, m α • (a α ⨯₃ t) = (∑ α, m α • a α) ⨯₃ t := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
        rw [this, hCOM, map_zero, LinearMap.zero_apply]
      rw [hTr, zero_add, watson_sum_cross_rotation]
    -- vibrational part
    have hz : z = Λᵀ *ᵥ v := by
      funext l
      rw [← sum_mode_dot_rot_disp m a c hEckart Q v l, ← hd]
      have hSplit : ∀ α, m α * (c α l ⬝ᵥ (v ⨯₃ d α)) = m α * (c α l ⬝ᵥ t) +
          m α * (c α l ⬝ᵥ (θ ⨯₃ a α)) + m α * (c α l ⬝ᵥ bodyVelocity c z α) := fun α => by
        rw [hy α, dotProduct_add, dotProduct_add]; ring
      simp only [hSplit, Finset.sum_add_distrib]
      rw [hDot (fun α => c α l), hDotRot (fun α => c α l), hDotVib (fun α => c α l), hTrans l,
        hEckart l, zero_dotProduct, dotProduct_zero, zero_add, zero_add]
      simp only [hOrtho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    refine ⟨θ, hθ, fun u => ?_⟩
    have hSplit : ∀ α, m α * ((u ⨯₃ d α) ⬝ᵥ (v ⨯₃ d α)) = m α * ((u ⨯₃ d α) ⬝ᵥ t) +
        m α * ((u ⨯₃ d α) ⬝ᵥ (θ ⨯₃ a α)) + m α * ((u ⨯₃ d α) ⬝ᵥ bodyVelocity c z α) :=
      fun α => by rw [hy α, dotProduct_add, dotProduct_add]; ring
    have hSumU : ∑ α, m α • (u ⨯₃ d α) = 0 := by
      rw [← map_zero (crossProduct u), ← hTransD, map_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [map_smul]
    simp only [hSplit, Finset.sum_add_distrib]
    rw [hDot (fun α => u ⨯₃ d α), hDotRot (fun α => u ⨯₃ d α), hDotVib (fun α => u ⨯₃ d α),
      hSumU, zero_dotProduct, zero_add, sum_cross_rot_disp m a d u hEckD, hz]
    have hV : ∀ k, ∑ α, m α * (c α k ⬝ᵥ (u ⨯₃ d α)) = (Λᵀ *ᵥ u) k := fun k =>
      sum_mode_dot_rot_disp m a c hEckart Q u k
    simp only [hV]
    rw [dotProduct_comm (Λᵀ *ᵥ u)]
    rfl
  set B : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • A with hB
  have hBT : Bᵀ = B := by rw [hB, transpose_smul, inertiaFirstOrder_transpose]
  have hKey : inertiaTensor m d = B * Ie⁻¹ * B + Λ * Λᵀ := by
    refine matrix_eq_of_bilin _ _ fun u v => ?_
    obtain ⟨θ, hθ, hBil⟩ := hRigid v
    have hθ' : θ = Ie⁻¹ *ᵥ (B *ᵥ v) := by
      rw [hB, smul_mulVec, ← hθ, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [inertia_bilin, hBil u, hθ', add_mulVec, dotProduct_add, ← mulVec_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u B, ← mulVec_transpose, hBT,
      dotProduct_mulVec u Λ, ← mulVec_transpose, hB, smul_mulVec, dotProduct_comm]
    simp only [smul_mulVec]
  have h1 : Ie * Ie⁻¹ = 1 := mul_nonsing_inv _ hU
  have h2 : Ie⁻¹ * Ie = 1 := nonsing_inv_mul _ hU
  have hBB : B + B = A := by rw [hB, ← add_smul]; norm_num
  have hW : watsonHalfInertia m a c Q = Ie + B := rfl
  rw [effectiveInertia, hPos, inertia_add, hKey, hW]
  simp only [add_mul, mul_add, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h3 : Ie * (Ie⁻¹ * B) = B := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [h3]
  show Ie + A + (B * (Ie⁻¹ * B) + Λ * Λᵀ) - Λ * Λᵀ = Ie + B + (B + B * (Ie⁻¹ * B))
  rw [← hBB]
  abel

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
  rw [effectiveInertia_factorization m a c hCOM hTrans hOrtho hEckart hSpan hIe Q, det_mul,
    det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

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
  have hCont : Continuous fun Q : κ → ℝ => (watsonHalfInertia m a c Q).det := by
    refine Continuous.matrix_det ?_
    unfold watsonHalfInertia inertiaFirstOrder bodyVelocity
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
      vecMulVec, Matrix.of_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    fun_prop
  have hZero : (watsonHalfInertia m a c 0).det ≠ 0 := by
    have : watsonHalfInertia m a c 0 = inertiaTensor m a := by
      simp [watsonHalfInertia, inertiaFirstOrder, bodyVelocity]
    rwa [this]
  filter_upwards [hCont.continuousAt.eventually_ne hZero] with Q hQ
  intro hDet0
  have h := effectiveInertia_det m a c hCOM hTrans hOrtho hEckart hSpan hIe Q
  rw [hDet0, zero_mul] at h
  exact hQ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h.symm)

end Coelestis.VibrationRotation
