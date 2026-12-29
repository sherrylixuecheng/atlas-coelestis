import QM.Schrodinger.Molecular

/-!
# QM-15 · Mass-weighted coordinates: shared definitions

Shared, fully proved definitions for the unequal-mass Kato step (`Coelestis.QuantumFoundations.
KatoMassWeighted` and its statement twin). They live here because the Coulomb-type terms
`massNucleusTerm` and `massPairTerm` embed proofs (positivity of the scales and the orthonormal
basis chosen from `exists_weighted_pair_basis`), which must be one copy on both sides.

* `massScale m x`: coordinate `(i, α)` multiplied by `√m_i` (the map `x ↦ D x`).
* `massPos m i y = y_i/√m_i`, `massWeightedPotential m R cN cE y = V(D⁻¹ y)` (molecular potential
  in mass-weighted coordinates).
* `pairScale m i j = 1/m_i + 1/m_j`; `exists_weighted_pair_basis`: an orthonormal basis containing
  `a e_iα - b e_jα` (`a² + b² = 1`).
* `massNucleusTerm` (centre `√m_i R`, scale `1/m_i`), `massPairTerm` (scale `1/m_i + 1/m_j`),
  `massWeightedTerms`: lean_dft Coulomb-type terms.

Catalogue: QM-15 extension. Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.QuantumFoundations

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger MeasureTheory SchwartzMap
  SpaceDHilbertSpace LinearPMap

variable {N K : ℕ}

/-! ### Mass-weighted coordinates -/

/-- The mass scaling `D x`: coordinate `(i, α)` multiplied by `√m_i`. -/
noncomputable def massScale (m : Fin N → ℝ) (x : Space (N * 3)) : Space (N * 3) :=
  ∑ i, ∑ α, (Real.sqrt (m i) * coord i α x) • Space.basis (idx i α)

/-- The physical position `x_i = y_i / √m_i` of particle `i` in mass-weighted coordinates. -/
noncomputable def massPos (m : Fin N → ℝ) (i : Fin N) (y : Space (N * 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (m i))⁻¹ • pos i y

/-- The molecular potential in mass-weighted coordinates,
`V_m(y) = Σ_{i,k} c_ik / |y_i/√m_i - R_k| + Σ_{i<j} c_ij / |y_i/√m_i - y_j/√m_j|`. -/
noncomputable def massWeightedPotential (m : Fin N → ℝ) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) (y : Space (N * 3)) : ℝ :=
  (∑ i, ∑ k, cN i k / ‖massPos m i y - R k‖) +
    ∑ p : {p : Fin N × Fin N // p.1 < p.2},
      cE p.1.1 p.1.2 / ‖massPos m p.1.1 y - massPos m p.1.2 y‖

/-- The electron–nucleus term `c / |y_i/√m_i - R|` in mass-weighted coordinates. -/
noncomputable def massNucleusTerm (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i : Fin N)
    (R : EuclideanSpace ℝ (Fin 3)) (c : ℝ) : CoulombTerm (N * 3) where
  basis := (nucleusTerm i (Real.sqrt (m i) • R) c).basis
  dirs := (nucleusTerm i (Real.sqrt (m i) • R) c).dirs
  three_le := (nucleusTerm i (Real.sqrt (m i) • R) c).three_le
  center := (nucleusTerm i (Real.sqrt (m i) • R) c).center
  scale := 1 / m i
  scale_pos := one_div_pos.mpr (hm i)
  coeff := c

/-- An orthonormal basis containing the three directions `a e_iα - b e_jα` (`a² + b² = 1`). -/
theorem exists_weighted_pair_basis {i j : Fin N} (hij : i ≠ j) (a b : ℝ)
    (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ (B : OrthonormalBasis (Fin (N * 3)) ℝ (Space (N * 3))) (S : Finset (Fin (N * 3))),
      3 ≤ S.card ∧ ∀ x, ∑ k ∈ S, inner ℝ (B k) x ^ 2 =
        ∑ α, (a * coord i α x - b * coord j α x) ^ 2 := by
  set u : Fin 3 → Space (N * 3) := fun α =>
    a • Space.basis (idx i α) - b • Space.basis (idx j α)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro α β
    simp only [u, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_basis_idx, true_and, hij, hij.symm, false_and, ite_false, mul_zero, sub_zero,
      zero_sub]
    split_ifs with h
    · linear_combination hab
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
      hu.linearIndependent.injective (congrArg Subtype.val (e.injective h))]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply, hB]
    simp only [u, inner_sub_left, real_inner_smul_left, coord]

/-- The reduced inverse mass `1/m_i + 1/m_j` of a pair. -/
noncomputable def pairScale (m : Fin N → ℝ) (i j : Fin N) : ℝ := 1 / m i + 1 / m j

theorem pairScale_pos (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i j : Fin N) :
    0 < pairScale m i j := by
  have := hm i; have := hm j; unfold pairScale; positivity

theorem pair_coeffs (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i j : Fin N) :
    ((Real.sqrt (m i))⁻¹ / Real.sqrt (pairScale m i j)) ^ 2 +
      ((Real.sqrt (m j))⁻¹ / Real.sqrt (pairScale m i j)) ^ 2 = 1 := by
  have hs := pairScale_pos m hm i j
  rw [div_pow, div_pow, inv_pow, inv_pow, Real.sq_sqrt (hm i).le, Real.sq_sqrt (hm j).le,
    Real.sq_sqrt hs.le, ← add_div, div_eq_one_iff_eq hs.ne', pairScale, one_div, one_div]

/-- The pair term `c / |y_i/√m_i - y_j/√m_j|` in mass-weighted coordinates. -/
noncomputable def massPairTerm (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) {i j : Fin N} (hij : i ≠ j)
    (c : ℝ) : CoulombTerm (N * 3) where
  basis := (exists_weighted_pair_basis hij _ _ (pair_coeffs m hm i j)).choose
  dirs := (exists_weighted_pair_basis hij _ _ (pair_coeffs m hm i j)).choose_spec.choose
  three_le := (exists_weighted_pair_basis hij _ _ (pair_coeffs m hm i j)).choose_spec.choose_spec.1
  center := 0
  scale := pairScale m i j
  scale_pos := pairScale_pos m hm i j
  coeff := c

/-- The Coulomb-type terms of the mass-weighted molecular potential. -/
noncomputable def massWeightedTerms (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (R : Fin K → EuclideanSpace ℝ (Fin 3)) (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) :
    (Fin N × Fin K) ⊕ {p : Fin N × Fin N // p.1 < p.2} → CoulombTerm (N * 3) :=
  Sum.elim (fun p => massNucleusTerm m hm p.1 (R p.2) (cN p.1 p.2))
    (fun p => massPairTerm m hm (ne_of_lt p.2) (cE p.1.1 p.1.2))

end Coelestis.QuantumFoundations
