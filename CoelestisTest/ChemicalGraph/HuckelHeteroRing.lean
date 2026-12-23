import Coelestis.ChemicalGraph.HuckelHeteroRing

/-! # Alternating Hückel ring: the four-site AB ring and the homonuclear totally symmetric level. -/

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

end CoelestisTest.ChemicalGraph
