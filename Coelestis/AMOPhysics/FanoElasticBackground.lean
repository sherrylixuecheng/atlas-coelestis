import Coelestis.AMOPhysics.FanoLineShape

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
  have hd : Complex.normSq (b - 1) ≠ 0 :=
    fun h => hn (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h))
  unfold fanoElasticResidue
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.inv_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, mul_zero, zero_mul, sub_zero,
    add_zero, zero_add, neg_zero]
  norm_num only [show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, neg_zero]
  field_simp [hd]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero] at hb ⊢
  nlinarith

/-- Normalize the single elastic resonance by its nonzero direct amplitude. -/
theorem fano_elastic_background_profile (b : ℂ) (ε : ℝ)
    (hb : Complex.normSq b = 1) (hn : b ≠ 1) :
    Complex.normSq ((b * (((ε : ℂ) - Complex.I) / ((ε : ℂ) + Complex.I)) - 1) / (b - 1)) =
      ((fanoElasticResidue b).re + ε) ^ 2 / (1 + ε ^ 2) := by
  have hDen : (ε : ℂ) + Complex.I ≠ 0 := by
    intro hz
    have him := congrArg Complex.im hz
    simp at him
  have he : (b * (((ε : ℂ) - Complex.I) / ((ε : ℂ) + Complex.I)) - 1) / (b - 1) =
      fanoAmplitude ε (fanoElasticResidue b) := by
    unfold fanoAmplitude fanoElasticResidue
    field_simp [hDen, sub_ne_zero.mpr hn]
    <;> ring
  rw [he]
  exact fano_line_shape ε (fanoElasticResidue b) (fano_elastic_residue_im b hb hn)

end Coelestis.AMOPhysics
