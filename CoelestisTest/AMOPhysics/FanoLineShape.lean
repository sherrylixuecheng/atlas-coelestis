import Coelestis.AMOPhysics.FanoLineShape

/-! The residue `2 − i` realizes the real-`q` condition with `q = 2`.
At the resonance center the normalized intensity is 4, and at detuning −2 it vanishes. -/

namespace Coelestis.AMOPhysics.Test

example : ∃ r : ℂ, r.re = 2 ∧ r.im = -1 :=
  ⟨2 - Complex.I, by norm_num [Complex.sub_re, Complex.sub_im]⟩

example : fanoIntensity 0 (2 - Complex.I) = 4 := by
  norm_num [fanoIntensity, fanoAmplitude, Complex.normSq_apply, Complex.div_re,
    Complex.div_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]

example : fanoIntensity (-2) (2 - Complex.I) = 0 := by
  rw [fano_intensity_zero_iff]
  norm_num [Complex.sub_re, Complex.sub_im]

end Coelestis.AMOPhysics.Test
