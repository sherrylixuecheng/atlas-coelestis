import Coelestis.Relativistic.KramersFock

/-!
# RQ-11 · Kramers doublet test

On two complex coordinates take time reversal to be `(z, w) ↦ (-conj w, conj z)` and
the Fock operator to be twice the identity. The standard basis is a Kramers pair, its
Fock matrix has diagonal blocks equal to 2 and off-diagonal blocks equal to 0, and the
eigenspace at 2 has dimension exactly 2.
-/

namespace Coelestis.Relativistic.Test

open Matrix Module
open scoped ComplexConjugate InnerProductSpace

private abbrev Doublet := EuclideanSpace ℂ (Unit ⊕ Unit)
private def left : Unit ⊕ Unit := Sum.inl ()
private def right : Unit ⊕ Unit := Sum.inr ()

private noncomputable def timeReversal : Doublet →ₗᵢ⋆[ℂ] Doublet where
  toFun v := WithLp.toLp 2 (Sum.elim (fun _ => -conj (v right)) (fun _ => conj (v left)))
  map_add' v w := by
    ext (i | i) <;> simp [add_comm]
  map_smul' c v := by
    ext (i | i) <;> simp [mul_neg]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, left, right, add_comm]

private theorem timeReversal_sq (v : Doublet) : timeReversal (timeReversal v) = -v := by
  ext (i | i) <;> cases i <;> simp [timeReversal, left, right]

private noncomputable def doubletFock : Module.End ℂ Doublet := (2 : ℂ) • LinearMap.id

private theorem doubletFock_symmetric : doubletFock.IsSymmetric := by
  intro x y
  simp [doubletFock, inner_smul_left, inner_smul_right, starRingEnd_apply]

private theorem doubletFock_commutes (v : Doublet) :
    doubletFock (timeReversal v) = timeReversal (doubletFock v) := by
  simp [doubletFock, map_smulₛₗ, starRingEnd_apply]

private noncomputable def pairedBasis : OrthonormalBasis (Unit ⊕ Unit) ℂ Doublet :=
  EuclideanSpace.basisFun (Unit ⊕ Unit) ℂ

private theorem pairedBasis_pair (i : Unit) :
    pairedBasis (Sum.inr i) = timeReversal (pairedBasis (Sum.inl i)) := by
  cases i
  ext (j | j) <;> cases j <;>
    simp [pairedBasis, EuclideanSpace.basisFun_apply,
      timeReversal, left, right]

/-- The concrete doublet satisfies every block theorem hypothesis. -/
example :
    (fun i j => ⟪pairedBasis i, doubletFock (pairedBasis j)⟫_ℂ :
      Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℂ) =
    Matrix.fromBlocks (fun _ _ : Unit => 2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 2) := by
  have hBlocks := (kramers_fock_blocks doubletFock doubletFock_symmetric timeReversal
    timeReversal_sq doubletFock_commutes pairedBasis pairedBasis_pair).1
  rw [hBlocks]
  ext (i | i) (j | j) <;> cases i <;> cases j <;>
    simp [Matrix.fromBlocks, Matrix.map, doubletFock, pairedBasis, inner_smul_right,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_ofNat]

/-- The tested eigenvalue has exactly one Kramers pair. -/
example : finrank ℂ (doubletFock.eigenspace 2) = 2 := by
  have hTop : doubletFock.eigenspace 2 = ⊤ := by
    ext v
    simp [doubletFock]
  rw [hTop, finrank_top, finrank_euclideanSpace]
  simp

/-! Non-degenerate instance on `ℂ⁴ = ℂ^(Fin 2 ⊕ Fin 2)`: time reversal pairs `inl k` with
`inr k` by `(z, w) ↦ (-conj w, conj z)` on each pair, and the Fock operator is
`diag(1, 3 | 1, 3)`, with two distinct Kramers doublets at energies `1` and `3`.
Known answers: the upper-left block is `diag(1, 3)`, the eigenspace at `1` is proper,
and the time-reversed partner of `e_{inl 0}` is an orthogonal eigenvector at `1`. -/

private abbrev Quad := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)

private def quadEnergy : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 3] ![1, 3]

private noncomputable def quadReversal : Quad →ₗᵢ⋆[ℂ] Quad where
  toFun v := WithLp.toLp 2
    (Sum.elim (fun k => -conj (v (Sum.inr k))) (fun k => conj (v (Sum.inl k))))
  map_add' v w := by
    ext (i | i) <;> simp [add_comm]
  map_smul' c v := by
    ext (i | i) <;> simp [mul_neg]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, add_comm]

private theorem quadReversal_sq (v : Quad) : quadReversal (quadReversal v) = -v := by
  ext (i | i) <;> simp [quadReversal]

private noncomputable def quadFock : Module.End ℂ Quad where
  toFun v := WithLp.toLp 2 (fun i => (quadEnergy i : ℂ) * v i)
  map_add' v w := by
    ext i
    simp [mul_add]
  map_smul' c v := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem quadFock_apply (v : Quad) (i : Fin 2 ⊕ Fin 2) :
    quadFock v i = (quadEnergy i : ℂ) * v i := rfl

private theorem quadFock_symmetric : quadFock.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, quadFock_apply, RCLike.inner_apply, map_mul,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem quadFock_commutes (v : Quad) :
    quadFock (quadReversal v) = quadReversal (quadFock v) := by
  ext (i | i) <;> simp [quadFock_apply, quadReversal, quadEnergy, map_mul, Complex.conj_ofReal]

private noncomputable def quadBasis : OrthonormalBasis (Fin 2 ⊕ Fin 2) ℂ Quad :=
  EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ

private theorem quadBasis_pair (i : Fin 2) :
    quadBasis (Sum.inr i) = quadReversal (quadBasis (Sum.inl i)) := by
  ext (j | j) <;> simp [quadBasis, EuclideanSpace.basisFun_apply, quadReversal]

private theorem quadFock_basis (i : Fin 2 ⊕ Fin 2) :
    quadFock (quadBasis i) = (quadEnergy i : ℂ) • quadBasis i := by
  ext j
  by_cases h : j = i
  · subst h; simp [quadFock_apply, quadBasis, EuclideanSpace.basisFun_apply]
  · simp [quadFock_apply, quadBasis, EuclideanSpace.basisFun_apply, h]

-- Known answer: the upper-left Kramers block is `diag(1, 3)`, and the theorem certifies it
-- Hermitian and the off-diagonal block antisymmetric.
example :
    (fun i j : Fin 2 => ⟪quadBasis (Sum.inl i), quadFock (quadBasis (Sum.inl j))⟫_ℂ) =
      Matrix.diagonal ![1, 3] := by
  ext i j
  rw [quadFock_basis, inner_smul_right, quadBasis, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  fin_cases i <;> fin_cases j <;> simp [quadEnergy, Matrix.diagonal]

example :
    Matrix.IsHermitian (fun i j : Fin 2 =>
      ⟪quadBasis (Sum.inl i), quadFock (quadBasis (Sum.inl j))⟫_ℂ : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Matrix.transpose (fun i j : Fin 2 =>
      ⟪quadBasis (Sum.inl i), quadFock (quadBasis (Sum.inr j))⟫_ℂ : Matrix (Fin 2) (Fin 2) ℂ) =
    -(fun i j : Fin 2 => ⟪quadBasis (Sum.inl i), quadFock (quadBasis (Sum.inr j))⟫_ℂ) :=
  (kramers_fock_blocks quadFock quadFock_symmetric quadReversal quadReversal_sq
    quadFock_commutes quadBasis quadBasis_pair).2

-- The two doublets are distinct: `e_{inl 1}` is not in the eigenspace at `1`.
example : quadBasis (Sum.inl 1) ∉ quadFock.eigenspace 1 := by
  rw [Module.End.mem_eigenspace_iff, quadFock_basis]
  intro h
  have := congrArg (fun v : Quad => v (Sum.inl 1)) h
  simp [quadBasis, EuclideanSpace.basisFun_apply, quadEnergy] at this

-- Kramers partner of `e_{inl 0}` at energy `1`, and even multiplicity at `3`.
example : quadReversal (quadBasis (Sum.inl 0)) ∈ quadFock.eigenspace 1 ∧
    quadReversal (quadBasis (Sum.inl 0)) ≠ 0 ∧
    ⟪quadBasis (Sum.inl 0), quadReversal (quadBasis (Sum.inl 0))⟫_ℂ = 0 := by
  have hMem : quadBasis (Sum.inl 0) ∈ quadFock.eigenspace 1 := by
    rw [Module.End.mem_eigenspace_iff, quadFock_basis]
    simp [quadEnergy]
  exact (kramers_eigenspace quadFock quadFock_symmetric quadReversal quadReversal_sq
    quadFock_commutes 1).2 _ hMem (quadBasis.orthonormal.ne_zero _)

example : Even (finrank ℂ (quadFock.eigenspace 3)) :=
  (kramers_eigenspace quadFock quadFock_symmetric quadReversal quadReversal_sq
    quadFock_commutes 3).1

end Coelestis.Relativistic.Test
