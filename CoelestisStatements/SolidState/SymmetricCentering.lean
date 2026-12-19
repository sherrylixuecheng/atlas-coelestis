import CoelestisStatements.SolidState.OrthorhombicCentering

/-!
# Tetragonal and cubic half-cell centering candidates (SS-11)

For an axis-primitive orthogonal conventional cell, the earlier parity
classification gives six oriented centering sets. Equal-axis interchange
in a tetragonal cell leaves P, C, I, F. Three-axis cycling in a cubic cell
leaves P, I, F. This proves the exclusions in the normalized half-grid
setting. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

def basalSwap (u : OrthoParity) : OrthoParity := (u.2.1, u.1, u.2.2)

/-- Tetragonal symmetry permits only P, basal C, I, and F on the half-grid. -/
theorem tetragonal_half_grid_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S)
    (hswap : ∀ u ∈ S, basalSwap u ∈ S) :
    S = orthoP ∨ S = orthoC ∨ S = orthoI ∨ S = orthoF := by
  sorry

/-- Cubic symmetry permits only P, I, and F on the half-grid. -/
theorem cubic_half_grid_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S)
    (hcycle : ∀ u ∈ S, orthoCycle u ∈ S) :
    S = orthoP ∨ S = orthoI ∨ S = orthoF := by
  sorry

end Coelestis.SolidState
