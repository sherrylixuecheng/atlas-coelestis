import Coelestis.RateTheory.Tolman

/-!
# RT-03 · Finite-state Tolman identity tests

The two-state system has energies (0, 1) and microscopic rates (0, 1). Its positive
thermal rate is exp(-beta)/(1+exp(-beta)); reacting molecules always have energy 1,
while the canonical mean is exp(-beta)/(1+exp(-beta)). The witnesses show that the
hypotheses are consistent. The exact inverse-temperature logarithmic derivative and
the temperature derivative at kB=T=1 test the theorem against explicit known answers.
-/

namespace Coelestis.RateTheory
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

namespace Test
noncomputable def twoE (i : Fin 2) : ℝ := if i = 0 then 0 else 1
noncomputable def twoR (i : Fin 2) : ℝ := if i = 0 then 0 else 1

example : (∀ i, 0 ≤ twoR i) ∧ (∃ i, 0 < twoR i) := by
  constructor
  · intro i; simp only [twoR]; split <;> norm_num
  · exact ⟨1, by norm_num [twoR]⟩

theorem two_thermalRate (β : ℝ) : thermalRate twoE twoR β = Real.exp (-β) / (1 + Real.exp (-β)) := by
  simp [thermalRate, boltz, Z, Fin.sum_univ_two, twoE, twoR]

theorem two_meanEnergy (β : ℝ) : meanE β twoE = Real.exp (-β) / (1 + Real.exp (-β)) := by
  simp [meanE, boltz, Z, Fin.sum_univ_two, twoE]

theorem two_reactingEnergy (β : ℝ) : reactingMeanEnergy twoE twoR β = 1 := by
  have hden : 0 < 1 + Real.exp (-β) := by positivity
  simp [reactingMeanEnergy, thermalRate, boltz, Z, Fin.sum_univ_two, twoE, twoR,
    (div_pos (Real.exp_pos (-β)) hden).ne']

example : HasDerivAt (fun b => Real.log (thermalRate twoE twoR b))
    (Real.exp (-1) / (1 + Real.exp (-1)) - 1) 1 := by
  have hr : ∀ i, 0 ≤ twoR i := by intro i; simp only [twoR]; split <;> norm_num
  have hactive : ∃ i, 0 < twoR i := ⟨1, by norm_num [twoR]⟩
  have h := tolman_logRate_hasDerivAt twoE twoR hr hactive 1
  simpa only [two_meanEnergy, two_reactingEnergy] using h

example : deriv (fun t => Real.log (thermalRate twoE twoR (1 / t))) 1 =
    1 / (1 + Real.exp (-1)) := by
  have hr : ∀ i, 0 ≤ twoR i := by intro i; simp only [twoR]; split <;> norm_num
  have hactive : ∃ i, 0 < twoR i := ⟨1, by norm_num [twoR]⟩
  have h := tolman_activationEnergy twoE twoR hr hactive 1 1 (by norm_num) (by norm_num)
  simp only [one_mul, one_pow, div_one, two_reactingEnergy, two_meanEnergy] at h
  rw [h]
  have hden : 0 < 1 + Real.exp (-1) := by positivity
  field_simp [hden.ne']
  ring

/-- RT-03.4 known answer: `k(T) = 2 exp(-3/T)` (`R = 1`) has `d(log k)/dT = 3/T²`, i.e. the
constant activation energy `3`, here at `T = 1`. -/
example : HasDerivAt (fun t => Real.log (ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius 2 3 1 t))
    (3 / (1 * 1 ^ 2)) 1 :=
  (arrhenius_iff_const_activationEnergy one_pos
    (fun _ _ => ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius_pos two_pos)).2
    ⟨2, two_pos, fun _ _ => rfl⟩ 1 one_pos

/-- RT-03.4 witness: `k(T) = exp(1 - 1/T)` has `d(log k)/dT = 1/T²`, so it is of Arrhenius form
with `Ea = R = 1`; the prefactor is then forced to be `e`. -/
example : ∃ A, 0 < A ∧ ∀ T, 0 < T →
    Real.exp (1 - 1 / T) = ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius A 1 1 T := by
  refine (arrhenius_iff_const_activationEnergy one_pos (fun _ _ => Real.exp_pos _)).1 ?_
  intro T hT
  have hfun : (fun t => Real.log (Real.exp (1 - 1 / t))) = fun t => 1 - t⁻¹ := by
    funext t; rw [Real.log_exp, one_div]
  rw [hfun]
  have h := (hasDerivAt_const T (1 : ℝ)).sub (hasDerivAt_inv hT.ne')
  convert h using 1
  ring

example {A : ℝ} (hA : ∀ T, 0 < T →
    Real.exp (1 - 1 / T) = ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius A 1 1 T) :
    A = Real.exp 1 := by
  have h := hA 1 one_pos
  simp only [ChemPaperLib.Kinetics.ArrheniusLaw.arrhenius, div_one, sub_self, Real.exp_zero,
    mul_one] at h
  have h2 : A = A * Real.exp (-1) * Real.exp 1 := by
    rw [mul_assoc, ← Real.exp_add]; norm_num
  rw [h2, ← h, one_mul]

end Test

end Coelestis.RateTheory
