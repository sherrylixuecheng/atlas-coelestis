import Coelestis.ChemicalGraph.HuckelHeteroRing

/-! # Alternating Hückel ring: the four-site AB ring and the homonuclear totally symmetric level.

SSH ring (CG-18.4–CG-18.8): bond pattern, the two-cell ring with `t1 = 2`, `t2 = 1`, whose
level at `k = π/a` is `|t1 − t2| = 1`, the gap bound on that ring, and the one-cell ring whose
uniform vector has energy `t1 + t2` (why `hEven` is needed for the gap to be attained). -/

set_option autoImplicit false

namespace CoelestisTest.ChemicalGraph

open Coelestis.ChemicalGraph Matrix

/-- Known answer: site `1` of the four-site ring is a B site. -/
example (αA αB : ℝ) : heteroSublatticeEnergy 2 αA αB 1 = αB := by
  unfold heteroSublatticeEnergy
  rw [ZMod.val_one_eq_one_mod]
  norm_num

/-- Known answer: for equal Coulomb integrals the uniform vector has energy `α + 2β`. -/
example (α β : ℝ) :
    heteroRingHuckel 2 α α β *ᵥ heteroRingBloch 2 1 1 1 =
      ((α + 2 * β : ℝ) : ℂ) • heteroRingBloch 2 1 1 1 := by
  apply heteroRingHuckel_bloch_eigen
  · norm_num
  · push_cast
    ring
  · push_cast
    ring

/-- Witness: every hypothesis of the spectrum theorem holds for the four-site ring at `j = 1`. -/
private theorem fourSiteRing_has_level (αA αB β : ℝ) :
    ∃ E : ℝ, ∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧ heteroRingHuckel 2 αA αB β *ᵥ ψ = (E : ℂ) • ψ :=
  ⟨_, heteroRingHuckel_spectrum 2 αA αB β 1 _ (Or.inl rfl)⟩

/-- Heteroatom ring with `α_A = 1 ≠ α_B = −1`, `β = 1`, four sites, `j = 0` (`cos 0 = 1`): the
level `(α_A + α_B)/2 + √(((α_A − α_B)/2)² + 4β²) = √5` is an eigenvalue. -/
example : ∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧
    heteroRingHuckel 2 1 (-1) 1 *ᵥ ψ = ((Real.sqrt 5 : ℝ) : ℂ) • ψ :=
  heteroRingHuckel_spectrum 2 1 (-1) 1 0 _ (Or.inl (by norm_num))

/-- Known answer: the explicit Bloch eigenvector at `ω = 1` has sublattice amplitudes
`(u, v) = (2, √5 − 1)`, solving `[[1, 2], [2, −1]] (u, v) = √5 (u, v)`. -/
example : heteroRingHuckel 2 1 (-1) 1 *ᵥ heteroRingBloch 2 2 (((Real.sqrt 5 : ℝ) : ℂ) - 1) 1 =
    ((Real.sqrt 5 : ℝ) : ℂ) • heteroRingBloch 2 2 (((Real.sqrt 5 : ℝ) : ℂ) - 1) 1 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  apply heteroRingHuckel_bloch_eigen
  · norm_num
  · push_cast; ring
  · push_cast; linear_combination -h5

/-- Known answer: on the two-cell SSH ring the bond `(1, 2)` lies between cells and carries `t2`. -/
example (t1 t2 : ℝ) : sshBondHopping 2 t1 t2 1 = t2 := by
  unfold sshBondHopping
  rw [ZMod.val_one_eq_one_mod]
  norm_num

/-- Witness and known answer: on the two-cell SSH ring with `t1 = 2`, `t2 = 1`, `a = 1`, the
upper level at `j = 1` (`k = π`) is `√(4 + 1 + 4 cos π) = 1 = |t1 − t2|`. -/
example : ∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧ sshRing 2 2 1 *ᵥ ψ = ((1 : ℝ) : ℂ) • ψ := by
  refine sshRing_spectrum 2 2 1 1 one_ne_zero 1 1 (Or.inl ?_)
  have hk : 2 * Real.pi * ((1 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * 1) * 1 = Real.pi := by
    push_cast; ring
  rw [ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq, hk, Real.cos_pi]
  norm_num

/-- The gap bound on the same ring: every level satisfies `1 = |2 − 1| ≤ |E|`. -/
example (E : ℝ) (ψ : ZMod (2 * 2) → ℂ) (hNonzero : ψ ≠ 0)
    (hEigen : sshRing 2 2 1 *ᵥ ψ = (E : ℂ) • ψ) : 1 ≤ |E| := by
  have h := sshRing_gap 2 2 1 E ψ hNonzero hEigen
  norm_num at h
  exact h

/-- The gap is attained on the two-cell ring: `±1` are both levels. -/
example : (∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧ sshRing 2 2 1 *ᵥ ψ = ((|2 - 1| : ℝ) : ℂ) • ψ) ∧
    ∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧ sshRing 2 2 1 *ᵥ ψ = ((-|2 - 1| : ℝ) : ℂ) • ψ :=
  sshRing_gap_attained 2 even_two 2 1

/-- One cell (odd `n`): the uniform vector has energy `t1 + t2 = 3`, not `|t1 − t2|`; the level
`k = π/a` is not an allowed wave vector, which is why `hEven` is needed for the gap to be
attained. -/
example : sshRing 1 2 1 *ᵥ heteroRingBloch 1 1 1 1 = ((3 : ℝ) : ℂ) • heteroRingBloch 1 1 1 1 := by
  apply sshRing_bloch_eigen
  · norm_num
  · push_cast; ring
  · push_cast; ring

end CoelestisTest.ChemicalGraph
