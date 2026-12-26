import QM.Schrodinger.Molecular

/-!
# QM-15 · Pair Coulomb terms after mass weighting

For particles with masses `m i` the dilation `x_i = a_i y_i`, `a_i = √(m₀ / m_i)`, turns the
kinetic energy into that of particles of common mass `m₀`, and `|x_i - x_j|` becomes
`|a_i y_i - a_j y_j|`. This file shows that `c / |a pos_i - b pos_j|` is one of the upstream
Coulomb-type terms, with scale `a² + b²`. Finite sums of such terms are therefore covered by
`coulombSumHamiltonian_isEssentiallySelfAdjoint`; moving nuclei with finite masses enter as
additional particles.

Proof idea: the three vectors `(a e_{iα} - b e_{jα}) / √(a² + b²)` are orthonormal and extend to
an orthonormal basis, exactly as for equal masses in `exists_pair_basis`.

Not covered: the unitary dilation itself and its action on the operator domain.
Catalogue id QM-15.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open QM.Schrodinger

variable {N : ℕ}

/-- Three directions of an orthonormal basis measure the mass-weighted relative position. -/
theorem exists_mass_pair_basis {i j : Fin N} (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (B : OrthonormalBasis (Fin (N * 3)) ℝ (Space (N * 3))) (S : Finset (Fin (N * 3))),
      3 ≤ S.card ∧ ∀ x, (a ^ 2 + b ^ 2) * ∑ k ∈ S, inner ℝ (B k) x ^ 2 =
        ∑ α, (a * coord i α x - b * coord j α x) ^ 2 := by
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2) with hr
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  set u : Fin 3 → Space (N * 3) := fun α =>
    (1 / r) • (a • Space.basis (idx i α) - b • Space.basis (idx j α)) with hudef
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro α β
    simp only [u, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_basis_idx, true_and, hij, hij.symm, false_and, ite_false, mul_zero, sub_zero,
      zero_sub]
    split_ifs with h
    · field_simp
      linarith [hr2]
    · simp
  obtain ⟨w, B, hvw, hB⟩ := ((orthonormal_subtype_range hu.linearIndependent.injective).mpr
    hu).exists_orthonormalBasis_extension
  have hcard : Fintype.card w = N * 3 := by
    rw [← Module.finrank_eq_card_basis B.toBasis, Space.finrank_eq_dim]
  let e : w ≃ Fin (N * 3) := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ α, u α ∈ w := fun α => hvw ⟨α, rfl⟩
  refine ⟨B.reindex e, Finset.univ.image fun α => e ⟨u α, hmem α⟩, ?_, fun x => ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro α β h
      exact hu.linearIndependent.injective (congrArg Subtype.val (e.injective h))
  · rw [Finset.sum_image fun α _ β _ h =>
      hu.linearIndependent.injective (congrArg Subtype.val (e.injective h)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply, hB]
    simp only [u, real_inner_smul_left, inner_sub_left, coord]
    rw [← hr2]
    field_simp

/-- The Coulomb term `c / |a x_i - b x_j|` with positive mass weights `a`, `b`. -/
noncomputable def massPairTerm {i j : Fin N} (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) : CoulombTerm (N * 3) where
  basis := (exists_mass_pair_basis hij ha hb).choose
  dirs := (exists_mass_pair_basis hij ha hb).choose_spec.choose
  three_le := (exists_mass_pair_basis hij ha hb).choose_spec.choose_spec.1
  center := 0
  scale := a ^ 2 + b ^ 2
  scale_pos := by positivity
  coeff := c

/-- The term is the Coulomb potential of the mass-weighted separation. -/
theorem massPairTerm_toFun {i j : Fin N} (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) (x : Space (N * 3)) :
    (massPairTerm hij ha hb c).toFun x = c / ‖a • pos i x - b • pos j x‖ := by
  simp only [CoulombTerm.toFun, CoulombTerm.weight, SchwartzMap.partialSqOf, massPairTerm,
    sub_zero]
  rw [(exists_mass_pair_basis hij ha hb).choose_spec.choose_spec.2 x, EuclideanSpace.norm_eq]
  simp [pos, Real.norm_eq_abs, sq_abs]

end Coelestis.QuantumFoundations
