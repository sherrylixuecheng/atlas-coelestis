import Coelestis.ParticlePhysics.AxialAnomalyBlockESA

/-!
# Tests for essential self-adjointness from finite blocks (PP-10)

Witnesses.
* On `E = H = ℂ²` with `j` the identity, the Pauli matrix `σₓ` is symmetric, the standard basis is
  orthonormal and total, and a single block contains both basis vectors, so every hypothesis of
  `blocks_esa_zero_modes` holds. Known answer: `σₓ` is invertible, so the closure has no zero
  modes.
* On `ℂ ⊗ ℂ` with `D̸₁ = D̸₂ = 0`, `γ⁵₁ = 1` and the one-vector families `1 ∈ ℂ`, every hypothesis
  of `dirac4_esa_zero_modes` holds. Known answer: the zero-mode space has dimension `1 · 1 = 1`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

/-- The Pauli matrix `σₓ` acting on `ℂ²`. -/
noncomputable def pauliX : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanLin !![0, 1; 1, 0]

theorem pauliX_isSymmetric : pauliX.IsSymmetric := by
  intro x y
  simp [pauliX, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  ring

/-- `σₓ` has trivial kernel. -/
theorem pauliX_ker : LinearMap.ker pauliX = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := LinearMap.mem_ker.mp hx
  have h0 := congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 1) h
  simp [pauliX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [Submodule.mem_bot]
  ext i
  fin_cases i <;> simp [h0, h1]

/-- The standard orthonormal basis of `ℂ²`. -/
noncomputable def stdC2 : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  fun i => EuclideanSpace.basisFun (Fin 2) ℂ i

theorem stdC2_orthonormal : Orthonormal ℂ stdC2 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal

theorem stdC2_span : Submodule.span ℂ (Set.range stdC2) = ⊤ :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.span_eq

/-- Witness and known answer: `σₓ` on `ℂ²` is essentially self-adjoint and its closure has no
zero modes. -/
example : (transportOp pauliX LinearIsometry.id).IsEssentiallySelfAdjoint ∧
    Module.finrank ℂ ((LinearMap.ker pauliX).map
      (LinearIsometry.id (R := ℂ) (E := EuclideanSpace ℂ (Fin 2))).toLinearMap) = 0 := by
  have htot : (Submodule.span ℂ (Set.range
      ((LinearIsometry.id (R := ℂ) (E := EuclideanSpace ℂ (Fin 2))) ∘ stdC2))).topologicalClosure
        = ⊤ := by
    rw [eq_top_iff]
    refine le_trans ?_ (Submodule.le_topologicalClosure _)
    rw [← stdC2_span]
    rfl
  have hblock : ∀ i, pauliX (stdC2 i) ∈
      Submodule.span ℂ (stdC2 '' ((fun _ : Fin 2 => ()) ⁻¹' {(fun _ : Fin 2 => ()) i})) := by
    intro i
    have h : (fun _ : Fin 2 => ()) ⁻¹' {(fun _ : Fin 2 => ()) i} = Set.univ := by
      ext; simp
    rw [h, Set.image_univ, stdC2_span]
    trivial
  obtain ⟨h1, -, h3⟩ := blocks_esa_zero_modes pauliX pauliX_isSymmetric LinearIsometry.id stdC2
    stdC2_orthonormal htot (fun _ => ()) (fun _ => Set.toFinite _) hblock
  refine ⟨h1, ?_⟩
  rw [h3, pauliX_ker, finrank_bot]

section Tensor

set_option synthInstance.maxHeartbeats 400000

/-- The unit vector `1 ∈ ℂ` is total in the completion of `ℂ`. -/
theorem one_total : (Submodule.span ℂ (Set.range fun _ : Unit =>
    ((1 : ℂ) : UniformSpace.Completion ℂ))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro z _
  refine UniformSpace.Completion.induction_on z (Submodule.isClosed_topologicalClosure _)
    fun t => Submodule.le_topologicalClosure _ ?_
  have ht : ((t : ℂ) : UniformSpace.Completion ℂ) = t • ((1 : ℂ) : UniformSpace.Completion ℂ) := by
    rw [← UniformSpace.Completion.coe_smul, smul_eq_mul, mul_one]
  rw [ht]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

theorem one_orthonormal : Orthonormal ℂ (fun _ : Unit => (1 : ℂ)) := by
  refine ⟨fun _ => by simp, fun i k hik => absurd (Subsingleton.elim i k) hik⟩

/-- Witness and known answer: `D̸₄ = 0` on `ℂ ⊗ ℂ` (with `D̸₁ = D̸₂ = 0`, `γ⁵₁ = 1`) is
essentially self-adjoint and has a one-dimensional space of zero modes. -/
example : (transportOp (dirac4 (0 : Module.End ℂ ℂ) 1 (0 : Module.End ℂ ℂ))
      UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint ∧
    Module.finrank ℂ ((productZeroModes (0 : Module.End ℂ ℂ) (0 : Module.End ℂ ℂ)).map
      (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TensorProduct ℂ ℂ ℂ)).toLinearMap) = 1 := by
  have hz : (0 : Module.End ℂ ℂ).IsSymmetric := fun _ _ => by simp
  have hone : (1 : Module.End ℂ ℂ).IsSymmetric := LinearMap.IsSymmetric.id
  obtain ⟨h1, -, h3⟩ := dirac4_esa_zero_modes hz hone hz (by simp) (by simp)
    (fun _ : Unit => (1 : ℂ)) (fun _ : Unit => (1 : ℂ)) one_orthonormal one_orthonormal
    one_total one_total (fun _ => ()) (fun _ => ()) (fun _ => Set.toFinite _)
    (fun _ => Set.toFinite _) (fun _ => by simp) (fun _ => by simp)
    (fun _ => Submodule.mem_span_singleton_self _)
  refine ⟨h1, ?_⟩
  rw [h3, LinearMap.ker_zero, finrank_top, Module.finrank_self, mul_one]

end Tensor

end CoelestisTest.ParticlePhysics
