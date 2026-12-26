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
  sorry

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
  sorry

end Coelestis.QuantumFoundations
