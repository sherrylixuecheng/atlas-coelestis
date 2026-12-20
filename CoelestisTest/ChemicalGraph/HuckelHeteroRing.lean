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
theorem fourSiteRing_has_level (αA αB β : ℝ) :
    ∃ E : ℝ, ∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧ heteroRingHuckel 2 αA αB β *ᵥ ψ = (E : ℂ) • ψ :=
  ⟨_, heteroRingHuckel_spectrum 2 αA αB β 1 _ (Or.inl rfl)⟩

end CoelestisTest.ChemicalGraph
