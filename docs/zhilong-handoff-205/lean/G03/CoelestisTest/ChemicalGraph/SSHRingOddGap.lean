import Coelestis.ChemicalGraph.SSHRingOddGap

/-! # Tests: CG-18 (extension draft) · The band-edge level of the SSH ring needs an even number of cells

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.ChemicalGraph

open Coelestis.ChemicalGraph Matrix

/-- Known answer: on the three-cell ring with `t1 = t2 = 1` (benzene) zero is not a level. -/
example (ψ : ZMod (2 * 3) → ℂ) (h : sshRing 3 1 1 *ᵥ ψ = ((0 : ℝ) : ℂ) • ψ) : ψ = 0 :=
  sshRing_no_band_edge_of_odd 3 (by decide) 1 1 0 (by norm_num) (by norm_num) ψ h

/-- Known answer: on the four-site ring with `t1 = t2 = 1` (square cyclobutadiene) it is. -/
example : ∃ ψ : ZMod (2 * 2) → ℂ, ψ ≠ 0 ∧ sshRing 2 1 1 *ᵥ ψ = ((|1 - 1| : ℝ) : ℂ) • ψ :=
  (sshRing_band_edge_iff 2 1 1 (by norm_num)).mpr even_two

/-- The one-cell ring does have the level `3 = t1 + t2`, so the refutation is about a ring with a
nonempty spectrum. -/
example : sshRing 1 2 1 *ᵥ heteroRingBloch 1 1 1 1 = ((3 : ℝ) : ℂ) • heteroRingBloch 1 1 1 1 := by
  apply sshRing_bloch_eigen
  · norm_num
  · push_cast; ring
  · push_cast; ring

end CoelestisTest.ChemicalGraph
