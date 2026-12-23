import CoelestisShared.Physlib.Relativity

/-!
# Commutation relations of the Lorentz algebra so(1,3) (SR-08 extension)

**Theory.** The Lie algebra of the Lorentz group is spanned by three rotation generators `J_i`
and three boost generators `K_i`, with
`[J_i, J_j] = ε_ijk J_k`, `[J_i, K_j] = ε_ijk K_k` and `[K_i, K_j] = -ε_ijk J_k`
(summation over `k`). The minus sign in the last relation is the signature of the Lorentz
algebra: two boosts in different directions compose to a rotation (Thomas–Wigner rotation at
the infinitesimal level).

**Setting and conventions.**
* The algebra is physlib's `lorentzAlgebra`, Mathlib's `so'(1,3)`: real `4 × 4` matrices indexed
  by `Fin 1 ⊕ Fin 3` with `Aᵀ η = -η A`, where `η = diag(1, -1, -1, -1)` is physlib's
  `minkowskiMatrix` (mostly-minus signature). Index `Sum.inl 0` is time and `Sum.inr i`,
  `i = 0, 1, 2`, are the spatial axes `x, y, z`. Matrices act on contravariant components `x^μ`.
* Generators are real (anti-Hermitian, mathematicians') generators with no factor `i`; the
  bracket is the matrix commutator `⁅A, B⁆ = A B - B A`.
* `ε` is `leviCivita3` with `ε_012 = 1`.
* `J_i` (`rotationGen i`) is zero outside the spatial block, with `(J_i)_{jk} = -ε_ijk`; so
  `exp (θ J_i)` rotates by `θ` about axis `i` in the right-handed sense.
* `K_i` (`boostGen i`) has `(K_i)_{0i} = (K_i)_{i0} = 1` and all other entries zero; so
  `exp (ζ K_i)` is the boost `t' = t cosh ζ + x_i sinh ζ`, `x_i' = x_i cosh ζ + t sinh ζ`.
* Physicists' Hermitian generators `𝒥_i = i J_i`, `𝒦_i = i K_i` satisfy the same relations with
  an extra factor `i` on the right-hand sides.

**Assumptions.** None beyond the definitions: all statements are identities of explicit
matrices.

**Version.** Proper Lorentz algebra in `1 + 3` dimensions, defining (vector) representation.
The file also shows that the six generators span the algebra.

**Not covered.** Linear independence of the six generators (so the dimension count 6), other
spacetime dimensions, the spinor representations and `sl(2, ℂ)` decomposition `J ± i K`, the
Poincaré algebra with translation generators, and the exponential map to the Lorentz group.

**Proof sketch.** Membership: with `η` written as a diagonal matrix, `Aᵀ η = -η A` is an
entry-wise identity, checked over the sixteen index pairs. Commutators: for each family the
matrix identity `A B - B A = ∑ₖ c_k C_k` is checked entry by entry for all nine pairs `(i, j)`,
and the statement in `lorentzAlgebra` follows because the bracket, sums, scalar multiples and
negation of the subalgebra are those of the underlying matrices. Spanning: the coefficients are
read off from the off-diagonal entries of `A`, and the remaining entries are fixed by physlib's
`diag_comp`, `time_comps` and `space_comps`.

Catalogue id: extension of SR-08. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Coelestis.SpecialRelativity

/-- The three-index Levi-Civita symbol on spatial indices, with `ε_012 = 1`:
`ε_{i,i+1,i+2} = 1`, `ε_{i,i+2,i+1} = -1` (indices mod 3), and `0` when two indices agree. -/
noncomputable def leviCivita3 (i j k : Fin 3) : ℝ :=
  if j = i + 1 ∧ k = i + 2 then 1 else if j = i + 2 ∧ k = i + 1 then -1 else 0

/-- Rotation generator `J_i`: `(J_i)_{jk} = -ε_ijk` on the spatial block, zero elsewhere. -/
noncomputable def rotationGen (i : Fin 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | Sum.inr j, Sum.inr k => -leviCivita3 i j k
    | _, _ => 0

/-- Boost generator `K_i`: `(K_i)_{0i} = (K_i)_{i0} = 1`, all other entries zero. -/
noncomputable def boostGen (i : Fin 3) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.of fun μ ν =>
    match μ, ν with
    | Sum.inl _, Sum.inr k => if k = i then 1 else 0
    | Sum.inr j, Sum.inl _ => if j = i then 1 else 0
    | _, _ => 0


/-! Entries of the generators, one simp lemma per block. -/

@[simp] private lemma rotationGen_inl (i : Fin 3) (a : Fin 1) (ν : Fin 1 ⊕ Fin 3) :
    rotationGen i (Sum.inl a) ν = 0 := by cases ν <;> rfl

@[simp] private lemma rotationGen_inr_inl (i j : Fin 3) (b : Fin 1) :
    rotationGen i (Sum.inr j) (Sum.inl b) = 0 := rfl

@[simp] private lemma rotationGen_inr_inr (i j k : Fin 3) :
    rotationGen i (Sum.inr j) (Sum.inr k) = -leviCivita3 i j k := rfl

@[simp] private lemma boostGen_inl_inl (i : Fin 3) (a b : Fin 1) :
    boostGen i (Sum.inl a) (Sum.inl b) = 0 := rfl

@[simp] private lemma boostGen_inl_inr (i : Fin 3) (a : Fin 1) (k : Fin 3) :
    boostGen i (Sum.inl a) (Sum.inr k) = if k = i then 1 else 0 := rfl

@[simp] private lemma boostGen_inr_inl (i j : Fin 3) (b : Fin 1) :
    boostGen i (Sum.inr j) (Sum.inl b) = if j = i then 1 else 0 := rfl

@[simp] private lemma boostGen_inr_inr (i j k : Fin 3) :
    boostGen i (Sum.inr j) (Sum.inr k) = 0 := rfl

/-- `[J_i, J_j] = ε_ijk J_k` for the underlying matrices. -/
private lemma rotationGen_commutator (i j : Fin 3) :
    rotationGen i * rotationGen j - rotationGen j * rotationGen i =
      ∑ k, leviCivita3 i j k • rotationGen k := by
  ext μ ν
  rcases μ with a | p <;> rcases ν with b | q <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> norm_num [leviCivita3]

/-- `[J_i, K_j] = ε_ijk K_k` for the underlying matrices. -/
private lemma rotationGen_boostGen_commutator (i j : Fin 3) :
    rotationGen i * boostGen j - boostGen j * rotationGen i =
      ∑ k, leviCivita3 i j k • boostGen k := by
  ext μ ν
  rcases μ with a | p <;> rcases ν with b | q <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;> fin_cases p <;> norm_num [leviCivita3]

/-- `[K_i, K_j] = -ε_ijk J_k` for the underlying matrices. -/
private lemma boostGen_commutator (i j : Fin 3) :
    boostGen i * boostGen j - boostGen j * boostGen i =
      -∑ k, leviCivita3 i j k • rotationGen k := by
  ext μ ν
  rcases μ with a | p <;> rcases ν with b | q <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three] <;>
    fin_cases i <;> fin_cases j <;> (try fin_cases p) <;> (try fin_cases q) <;>
    norm_num [leviCivita3]

/-- Each rotation generator lies in the Lorentz algebra. -/
theorem rotationGen_mem (i : Fin 3) : rotationGen i ∈ lorentzAlgebra := by
  rw [lorentzAlgebra.mem_iff, minkowskiMatrix.as_diagonal]
  ext μ ν
  rcases μ with a | p <;> rcases ν with b | q <;> simp
  fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [leviCivita3]

/-- Each boost generator lies in the Lorentz algebra. -/
theorem boostGen_mem (i : Fin 3) : boostGen i ∈ lorentzAlgebra := by
  rw [lorentzAlgebra.mem_iff, minkowskiMatrix.as_diagonal]
  ext μ ν
  rcases μ with a | p <;> rcases ν with b | q <;> simp
  split_ifs <;> norm_num

/-- The rotation generator `J_i` as an element of `lorentzAlgebra`. -/
noncomputable def rotation (i : Fin 3) : lorentzAlgebra :=
  ⟨rotationGen i, rotationGen_mem i⟩

/-- The boost generator `K_i` as an element of `lorentzAlgebra`. -/
noncomputable def boost (i : Fin 3) : lorentzAlgebra :=
  ⟨boostGen i, boostGen_mem i⟩

/-- A real combination of elements of `lorentzAlgebra` has the same combination of matrices as
its underlying matrix. -/
private lemma coe_sum_smul (c : Fin 3 → ℝ) (g : Fin 3 → lorentzAlgebra) :
    ((∑ k, c k • g k : lorentzAlgebra) : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) =
      ∑ k, c k • (g k : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) := by
  simp only [Fin.sum_univ_three, AddMemClass.coe_add, SetLike.val_smul]

/-- **Rotations close among themselves:** `[J_i, J_j] = ε_ijk J_k`. -/
theorem lie_rotation_rotation (i j : Fin 3) :
    ⁅rotation i, rotation j⁆ = ∑ k, leviCivita3 i j k • rotation k := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, coe_sum_smul, Ring.lie_def]
  exact rotationGen_commutator i j

/-- **Boosts transform as a vector under rotations:** `[J_i, K_j] = ε_ijk K_k`. -/
theorem lie_rotation_boost (i j : Fin 3) :
    ⁅rotation i, boost j⁆ = ∑ k, leviCivita3 i j k • boost k := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, coe_sum_smul, Ring.lie_def]
  exact rotationGen_boostGen_commutator i j

/-- **Two boosts commute to a rotation:** `[K_i, K_j] = -ε_ijk J_k`. -/
theorem lie_boost_boost (i j : Fin 3) :
    ⁅boost i, boost j⁆ = -∑ k, leviCivita3 i j k • rotation k := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, coe_sum_smul, Ring.lie_def]
  exact boostGen_commutator i j

/-- **The six generators span so(1,3):** every element of the Lorentz algebra is a real linear
combination of `J_0, J_1, J_2, K_0, K_1, K_2`. -/
theorem exists_eq_sum_rotation_boost (A : lorentzAlgebra) :
    ∃ α β : Fin 3 → ℝ, A = ∑ i, α i • rotation i + ∑ i, β i • boost i := by
  refine ⟨![A.1 (Sum.inr 2) (Sum.inr 1), A.1 (Sum.inr 0) (Sum.inr 2),
      A.1 (Sum.inr 1) (Sum.inr 0)], fun i => A.1 (Sum.inr i) (Sum.inl 0), Subtype.ext ?_⟩
  rw [AddMemClass.coe_add, coe_sum_smul, coe_sum_smul]
  ext μ ν
  have hd := lorentzAlgebra.diag_comp A
  have ht := lorentzAlgebra.time_comps A
  have hs := lorentzAlgebra.space_comps A
  simp only [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_three, smul_eq_mul]
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    norm_num [rotation, boost, rotationGen, boostGen, leviCivita3] <;>
    linarith [hd (Sum.inl 0), hd (Sum.inr 0), hd (Sum.inr 1), hd (Sum.inr 2), ht 0, ht 1, ht 2,
      hs 0 1, hs 0 2, hs 1 2]

end Coelestis.SpecialRelativity
