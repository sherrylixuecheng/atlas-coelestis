import Physlib.Relativity.LorentzAlgebra.Basic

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
Membership of the generators is shown through physlib's `lorentzAlgebra.mem_iff`. The file also
shows that the six generators span the algebra.

**Not covered.** Linear independence of the six generators (so the dimension count 6), other
spacetime dimensions, the spinor representations and `sl(2, ℂ)` decomposition `J ± i K`, the
Poincaré algebra with translation generators, and the exponential map to the Lorentz group.

**Proof sketch.** Membership: `Aᵀ η` and `-η A` are compared entry by entry. Commutators:
the fifteen brackets with explicit indices (three cyclic rotation-rotation and boost-boost
cases, all nine rotation-boost cases) are matrix identities checked entry by entry; the
remaining rotation-rotation and boost-boost cases follow by antisymmetry, and the `ε`-sums are
expanded over `k`. Lifting to `lorentzAlgebra` uses that the bracket, sums and scalar multiples
are computed on the underlying matrices. Spanning: physlib's `diag_comp`, `time_comps` and
`space_comps` give the vanishing diagonal, the symmetric time-space part and the antisymmetric
space-space part of any `A`, and the coefficients are read off from its entries.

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


/-- `[J_0, J_1] = J_2` as matrices. -/
private lemma rr01 :
    rotationGen 0 * rotationGen 1 - rotationGen 1 * rotationGen 0 = rotationGen 2 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_1, J_2] = J_0` as matrices. -/
private lemma rr12 :
    rotationGen 1 * rotationGen 2 - rotationGen 2 * rotationGen 1 = rotationGen 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_2, J_0] = J_1` as matrices. -/
private lemma rr20 :
    rotationGen 2 * rotationGen 0 - rotationGen 0 * rotationGen 2 = rotationGen 1 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[K_0, K_1] = -J_2` as matrices. -/
private lemma kk01 :
    boostGen 0 * boostGen 1 - boostGen 1 * boostGen 0 = -rotationGen 2 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[K_1, K_2] = -J_0` as matrices. -/
private lemma kk12 :
    boostGen 1 * boostGen 2 - boostGen 2 * boostGen 1 = -rotationGen 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[K_2, K_0] = -J_1` as matrices. -/
private lemma kk20 :
    boostGen 2 * boostGen 0 - boostGen 0 * boostGen 2 = -rotationGen 1 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_0, K_0]` as matrices. -/
private lemma rb00 :
    rotationGen 0 * boostGen 0 - boostGen 0 * rotationGen 0 = 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_0, K_1]` as matrices. -/
private lemma rb01 :
    rotationGen 0 * boostGen 1 - boostGen 1 * rotationGen 0 = boostGen 2 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_0, K_2]` as matrices. -/
private lemma rb02 :
    rotationGen 0 * boostGen 2 - boostGen 2 * rotationGen 0 = -boostGen 1 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_1, K_0]` as matrices. -/
private lemma rb10 :
    rotationGen 1 * boostGen 0 - boostGen 0 * rotationGen 1 = -boostGen 2 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_1, K_1]` as matrices. -/
private lemma rb11 :
    rotationGen 1 * boostGen 1 - boostGen 1 * rotationGen 1 = 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_1, K_2]` as matrices. -/
private lemma rb12 :
    rotationGen 1 * boostGen 2 - boostGen 2 * rotationGen 1 = boostGen 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_2, K_0]` as matrices. -/
private lemma rb20 :
    rotationGen 2 * boostGen 0 - boostGen 0 * rotationGen 2 = boostGen 1 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_2, K_1]` as matrices. -/
private lemma rb21 :
    rotationGen 2 * boostGen 1 - boostGen 1 * rotationGen 2 = -boostGen 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

/-- `[J_2, K_2]` as matrices. -/
private lemma rb22 :
    rotationGen 2 * boostGen 2 - boostGen 2 * rotationGen 2 = 0 := by
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, boostGen, leviCivita3, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_one]

private lemma rr10 :
    rotationGen 1 * rotationGen 0 - rotationGen 0 * rotationGen 1 = -rotationGen 2 := by
  rw [← neg_sub, rr01]

private lemma kk10 :
    boostGen 1 * boostGen 0 - boostGen 0 * boostGen 1 = rotationGen 2 := by
  rw [← neg_sub, kk01, neg_neg]

private lemma rr21 :
    rotationGen 2 * rotationGen 1 - rotationGen 1 * rotationGen 2 = -rotationGen 0 := by
  rw [← neg_sub, rr12]

private lemma kk21 :
    boostGen 2 * boostGen 1 - boostGen 1 * boostGen 2 = rotationGen 0 := by
  rw [← neg_sub, kk12, neg_neg]

private lemma rr02 :
    rotationGen 0 * rotationGen 2 - rotationGen 2 * rotationGen 0 = -rotationGen 1 := by
  rw [← neg_sub, rr20]

private lemma kk02 :
    boostGen 0 * boostGen 2 - boostGen 2 * boostGen 0 = rotationGen 1 := by
  rw [← neg_sub, kk20, neg_neg]

/-- `[J_i, J_j] = ε_ijk J_k` as matrices. -/
private lemma rotation_rotation_matrix (i j : Fin 3) :
    rotationGen i * rotationGen j - rotationGen j * rotationGen i =
      ∑ k, leviCivita3 i j k • rotationGen k := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, leviCivita3, rr01, rr02, rr10, rr12, rr20, rr21]

/-- `[J_i, K_j] = ε_ijk K_k` as matrices. -/
private lemma rotation_boost_matrix (i j : Fin 3) :
    rotationGen i * boostGen j - boostGen j * rotationGen i =
      ∑ k, leviCivita3 i j k • boostGen k := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, leviCivita3, rb00, rb01, rb02, rb10, rb11, rb12, rb20, rb21, rb22]

/-- `[K_i, K_j] = -ε_ijk J_k` as matrices. -/
private lemma boost_boost_matrix (i j : Fin 3) :
    boostGen i * boostGen j - boostGen j * boostGen i =
      -∑ k, leviCivita3 i j k • rotationGen k := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, leviCivita3, kk01, kk02, kk10, kk12, kk20, kk21]

/-- Each rotation generator lies in the Lorentz algebra. -/
theorem rotationGen_mem (i : Fin 3) : rotationGen i ∈ lorentzAlgebra := by
  rw [lorentzAlgebra.mem_iff, minkowskiMatrix.as_diagonal]
  ext μ ν
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [rotationGen, leviCivita3]

/-- Each boost generator lies in the Lorentz algebra. -/
theorem boostGen_mem (i : Fin 3) : boostGen i ∈ lorentzAlgebra := by
  rw [lorentzAlgebra.mem_iff, minkowskiMatrix.as_diagonal]
  ext μ ν
  fin_cases i <;> rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [boostGen]

/-- The rotation generator `J_i` as an element of `lorentzAlgebra`. -/
noncomputable def rotation (i : Fin 3) : lorentzAlgebra :=
  ⟨rotationGen i, rotationGen_mem i⟩

/-- The boost generator `K_i` as an element of `lorentzAlgebra`. -/
noncomputable def boost (i : Fin 3) : lorentzAlgebra :=
  ⟨boostGen i, boostGen_mem i⟩

/-- **Rotations close among themselves:** `[J_i, J_j] = ε_ijk J_k`. -/
theorem lie_rotation_rotation (i j : Fin 3) :
    ⁅rotation i, rotation j⁆ = ∑ k, leviCivita3 i j k • rotation k := by
  apply Subtype.ext
  change rotationGen i * rotationGen j - rotationGen j * rotationGen i = _
  rw [rotation_rotation_matrix]
  simp only [Fin.sum_univ_three]
  try rfl

/-- **Boosts transform as a vector under rotations:** `[J_i, K_j] = ε_ijk K_k`. -/
theorem lie_rotation_boost (i j : Fin 3) :
    ⁅rotation i, boost j⁆ = ∑ k, leviCivita3 i j k • boost k := by
  apply Subtype.ext
  change rotationGen i * boostGen j - boostGen j * rotationGen i = _
  rw [rotation_boost_matrix]
  simp only [Fin.sum_univ_three]
  try rfl

/-- **Two boosts commute to a rotation:** `[K_i, K_j] = -ε_ijk J_k`. -/
theorem lie_boost_boost (i j : Fin 3) :
    ⁅boost i, boost j⁆ = -∑ k, leviCivita3 i j k • rotation k := by
  apply Subtype.ext
  change boostGen i * boostGen j - boostGen j * boostGen i = _
  rw [boost_boost_matrix]
  simp only [Fin.sum_univ_three]
  try rfl

/-- **The six generators span so(1,3):** every element of the Lorentz algebra is a real linear
combination of `J_0, J_1, J_2, K_0, K_1, K_2`. -/
theorem exists_eq_sum_rotation_boost (A : lorentzAlgebra) :
    ∃ α β : Fin 3 → ℝ, A = ∑ i, α i • rotation i + ∑ i, β i • boost i := by
  have hdiag : ∀ μ, A.1 μ μ = 0 := lorentzAlgebra.diag_comp A
  have htime : ∀ i, A.1 (Sum.inr i) (Sum.inl 0) = A.1 (Sum.inl 0) (Sum.inr i) :=
    lorentzAlgebra.time_comps A
  have hspace : ∀ i j, A.1 (Sum.inr i) (Sum.inr j) = -A.1 (Sum.inr j) (Sum.inr i) :=
    lorentzAlgebra.space_comps A
  have hd0 : A.1 (Sum.inl 0) (Sum.inl 0) = 0 := hdiag _
  have hd1 : A.1 (Sum.inr 0) (Sum.inr 0) = 0 := hdiag _
  have hd2 : A.1 (Sum.inr 1) (Sum.inr 1) = 0 := hdiag _
  have hd3 : A.1 (Sum.inr 2) (Sum.inr 2) = 0 := hdiag _
  have ht0 : A.1 (Sum.inr 0) (Sum.inl 0) = A.1 (Sum.inl 0) (Sum.inr 0) := htime 0
  have ht1 : A.1 (Sum.inr 1) (Sum.inl 0) = A.1 (Sum.inl 0) (Sum.inr 1) := htime 1
  have ht2 : A.1 (Sum.inr 2) (Sum.inl 0) = A.1 (Sum.inl 0) (Sum.inr 2) := htime 2
  have hs10 : A.1 (Sum.inr 1) (Sum.inr 0) = -A.1 (Sum.inr 0) (Sum.inr 1) := hspace 1 0
  have hs20 : A.1 (Sum.inr 2) (Sum.inr 0) = -A.1 (Sum.inr 0) (Sum.inr 2) := hspace 2 0
  have hs21 : A.1 (Sum.inr 2) (Sum.inr 1) = -A.1 (Sum.inr 1) (Sum.inr 2) := hspace 2 1
  let α : Fin 3 → ℝ :=
    ![-A.1 (Sum.inr 1) (Sum.inr 2), A.1 (Sum.inr 0) (Sum.inr 2), -A.1 (Sum.inr 0) (Sum.inr 1)]
  let β : Fin 3 → ℝ := fun i => A.1 (Sum.inl 0) (Sum.inr i)
  have hmat : A.1 = (α 0 • rotationGen 0 + α 1 • rotationGen 1 + α 2 • rotationGen 2) +
      (β 0 • boostGen 0 + β 1 • boostGen 1 + β 2 • boostGen 2) := by
    ext μ ν
    rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
      simp [α, β, rotationGen, boostGen, leviCivita3, hd0, hd1, hd2, hd3, ht0, ht1, ht2,
        hs10, hs20, hs21]
  refine ⟨α, β, Subtype.ext ?_⟩
  simp only [Fin.sum_univ_three]
  exact hmat

end Coelestis.SpecialRelativity
