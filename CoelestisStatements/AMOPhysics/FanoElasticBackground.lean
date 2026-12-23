import CoelestisStatements.AMOPhysics.FanoLineShape

/-!
# AM-28 · Real Fano parameter from an elastic background phase

For an elastic one-channel scattering matrix, multiply the unit-modulus
background by the single Breit–Wigner factor. Divide the scattering
amplitude by its nonzero background value. Unit modulus of the background
forces the normalized pole residue to have imaginary part −1, giving
the real-parameter Fano profile. The single-resonance scattering matrix
is input. Deriving its pole, width, shift, or an inelastic excitation
amplitude from a discrete-state/continuum Hamiltonian remains open.
-/

set_option autoImplicit false
namespace Coelestis.AMOPhysics

/-- The dimensionless residue after removing the elastic background amplitude. -/
noncomputable def fanoElasticResidue (b : ℂ) : ℂ :=
  (-2 * Complex.I * b) / (b - 1)

/-- Unitarity of the background phase forces the real-parameter condition. -/
theorem fano_elastic_residue_im (b : ℂ) (hb : Complex.normSq b = 1) (hn : b ≠ 1) :
    (fanoElasticResidue b).im = -1 := by
  sorry

/-- Normalize the single elastic resonance by its nonzero direct amplitude. -/
theorem fano_elastic_background_profile (b : ℂ) (ε : ℝ)
    (hb : Complex.normSq b = 1) (hn : b ≠ 1) :
    Complex.normSq ((b * (((ε : ℂ) - Complex.I) / ((ε : ℂ) + Complex.I)) - 1) / (b - 1)) =
      ((fanoElasticResidue b).re + ε) ^ 2 / (1 + ε ^ 2) := by
  sorry

end Coelestis.AMOPhysics
