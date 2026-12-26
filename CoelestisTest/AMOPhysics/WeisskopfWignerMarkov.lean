import Coelestis.AMOPhysics.WeisskopfWignerMarkov

/-!
# Tests for AM-07.7–AM-07.8 · exponential amplitude from the Markov equation

Witness: `c(t) = exp(-t - 3it)` is continuous and solves `ċ = -(Γ/2 + iω₀) c` with `Γ = 2`,
`ω₀ = 3` and `c(0) = 1`, so every hypothesis holds with nonzero decay rate and carrier
frequency. Known answers: the spectrum at resonance is `4/Γ² = 1`, at the half-width point
`ω = 4` it is `1/2`, and the mean lifetime is `1/Γ = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.Test

open Complex MeasureTheory Set

private noncomputable def markovDecay : ℝ → ℂ :=
  fun t => Complex.exp ((-1 - 3 * I) * t)

private theorem markovDecay_hasDerivAt (t : ℝ) :
    HasDerivAt markovDecay (markovDecay t * (-1 - 3 * I)) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul (-1 - 3 * I)).cexp).comp_ofReal
  unfold markovDecay
  convert h using 1 <;> simp only [id, mul_one]

private theorem markovDecay_markov (t : ℝ) (_ht : 0 ≤ t) :
    HasDerivWithinAt markovDecay
      (-(((2 : ℝ) : ℂ) / 2 + ((3 : ℝ) : ℂ) * I) * markovDecay t) (Ici t) t := by
  convert (markovDecay_hasDerivAt t).hasDerivWithinAt using 1
  push_cast
  ring

private theorem markovDecay_cont : ContinuousOn markovDecay (Ici 0) :=
  (continuous_iff_continuousAt.2 fun t => (markovDecay_hasDerivAt t).continuousAt).continuousOn

private theorem markovDecay_init : markovDecay 0 = 1 := by
  simp [markovDecay]

/-- Witness: all hypotheses hold for a nonzero decay rate and carrier frequency; known answers
for the resonance height and the mean lifetime. -/
example : weisskopfWignerSpectrum markovDecay 3 = 1 ∧
    (∫ t in Ioi (0 : ℝ), ‖markovDecay t‖ ^ 2) = 1 / 2 := by
  obtain ⟨hSpec, hLife⟩ := weisskopfWignerSpectrum_eq_of_markov markovDecay 2 3 3
    (by norm_num) markovDecay_cont markovDecay_markov markovDecay_init
  refine ⟨?_, hLife⟩
  rw [hSpec]
  norm_num

/-- Known answer: half maximum at `ω = ω₀ + Γ/2 = 4`. -/
example : weisskopfWignerSpectrum markovDecay 4 = 1 / 2 := by
  rw [(weisskopfWignerSpectrum_eq_of_markov markovDecay 2 3 4 (by norm_num) markovDecay_cont
    markovDecay_markov markovDecay_init).1]
  norm_num

/-- Known answer: the amplitude recovered at `t = 1` is `exp(-1 - 3i)`. -/
example : markovDecay 1 = Complex.exp (-((2 : ℝ) : ℂ) / 2 * ((1 : ℝ) : ℂ) -
    ((3 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * I) :=
  weisskopfWigner_amplitude_of_markov markovDecay 2 3 markovDecay_cont markovDecay_markov
    markovDecay_init 1 (by norm_num)

end Coelestis.AMOPhysics.Test
