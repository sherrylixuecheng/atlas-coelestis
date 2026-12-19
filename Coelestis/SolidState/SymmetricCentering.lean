import Coelestis.SolidState.OrthorhombicCentering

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
  rcases orthorhombic_centering_cases S h0 hadd hx hy hz with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exfalso
    subst S
    have hbad := hswap (1,0,1) (by simp)
    simp [basalSwap] at hbad
  · exfalso
    subst S
    have hbad := hswap (0,1,1) (by simp)
    simp [basalSwap] at hbad
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Cubic symmetry permits only P, I, and F on the half-grid. -/
theorem cubic_half_grid_centering (S : Set OrthoParity) (h0 : 0 ∈ S)
    (hadd : ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S)
    (hx : (1,0,0) ∉ S) (hy : (0,1,0) ∉ S) (hz : (0,0,1) ∉ S)
    (hcycle : ∀ u ∈ S, orthoCycle u ∈ S) :
    S = orthoP ∨ S = orthoI ∨ S = orthoF := by
  rcases orthorhombic_centering_cases S h0 hadd hx hy hz with h | h | h | h | h | h
  · exact Or.inl h
  · exfalso
    subst S
    have hbad := hcycle (1,1,0) (by simp [orthoC])
    simp [orthoC, orthoCycle] at hbad
  · exfalso
    subst S
    have hbad := hcycle (1,0,1) (by simp)
    simp [orthoCycle] at hbad
  · exfalso
    subst S
    have hbad := hcycle (0,1,1) (by simp)
    simp [orthoCycle] at hbad
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Coelestis.SolidState
