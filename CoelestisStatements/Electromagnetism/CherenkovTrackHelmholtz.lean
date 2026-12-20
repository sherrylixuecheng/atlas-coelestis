import CoelestisStatements.Electromagnetism.HelmholtzFundamentalSolution

/-!
# EL-45 · Weak Helmholtz equation for the axial current Green integral

A straight track along the third coordinate axis has time parameter
`s ∈ [-T,T]`, position `v s e₃`, and Fourier weight `exp(i ω s)`.
At fixed real wave number the outgoing three-dimensional fundamental
solution integrated along this segment gives the axial current potential,
before multiplying by the current and permeability constants.
Testing against a compactly supported C² function, translation and Fubini
give the negative of its Fourier-weighted track restriction.
The stationary endpoint charges, scalar potential, Lorenz gauge, Maxwell
system and Poynting flux are separate.

Catalogue parent EL-45. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Spatial location on the axial track at time `s`. -/
noncomputable def cherenkovAxialPosition (v s : ℝ) : E3 :=
  (v * s) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- Outgoing Green integral of the Fourier-transformed axial current profile. -/
noncomputable def cherenkovTrackGreenPotential (T ω κ v : ℝ) (x : E3) : ℂ :=
  ∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
    helmholtzGreen3 κ (x - cherenkovAxialPosition v s)

theorem cherenkov_track_green_weak_helmholtz (T ω κ v : ℝ) (φ : E3 → ℂ)
    (hSmooth : ContDiff ℝ 2 φ) (hSupport : HasCompactSupport φ) :
    (∫ x : E3, cherenkovTrackGreenPotential T ω κ v x *
      (coordLaplacian3 φ x + (κ : ℂ) ^ 2 * φ x)) =
      -(∫ s in -T..T, Complex.exp (((ω * s : ℝ) : ℂ) * Complex.I) *
        φ (cherenkovAxialPosition v s)) := by
  sorry

end Coelestis.Electromagnetism
