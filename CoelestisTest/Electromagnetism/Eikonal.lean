import Coelestis.Electromagnetism.Eikonal

/-!
# EL-15 checks for a monochromatic plane wave

A unit-amplitude plane wave in a medium of unit index satisfies the regularity and
nonvanishing assumptions, has squared phase-gradient magnitude one, and has zero
normalized Helmholtz residual at every nonzero wavenumber.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Electromagnetism

private abbrev unitAmplitude : (Fin 1 → ℝ) → ℂ := fun _ ↦ 1

private abbrev linearPhase (x : Fin 1 → ℝ) : ℝ := x 0

private abbrev unitIndex : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1

private theorem planeWave_gradient (x : Fin 1 → ℝ) :
    eikonalGradientSq linearPhase x = 1 := by
  simp [eikonalGradientSq, Function.update_self]

example (x : Fin 1 → ℝ) :
    (∀ j : Fin 1, ContDiff ℝ 2 (fun t ↦ unitAmplitude (Function.update x j t))) ∧
      (∀ j : Fin 1, ContDiff ℝ 2 (fun t ↦ linearPhase (Function.update x j t))) ∧
      unitAmplitude x ≠ 0 ∧
      Tendsto (fun k ↦ eikonalResidual unitAmplitude linearPhase unitIndex k x)
        atTop (𝓝 0) := by
  have hAmplitude (j : Fin 1) :
      ContDiff ℝ 2 (fun t ↦ unitAmplitude (Function.update x j t)) := contDiff_const
  have hPhase (j : Fin 1) :
      ContDiff ℝ 2 (fun t ↦ linearPhase (Function.update x j t)) := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hLine : (fun t ↦ linearPhase (Function.update x 0 t)) = id := by
      funext t
      simp [linearPhase]
    rw [hLine]
    exact contDiff_id
  exact ⟨hAmplitude, hPhase, one_ne_zero,
    (eikonal_of_shortWavelength_iff _ _ _ _ hAmplitude hPhase one_ne_zero).mpr
      (by simpa only [unitIndex, one_pow] using planeWave_gradient x)⟩

example (k : ℝ) (hk : k ≠ 0) (x : Fin 1 → ℝ) :
    eikonalResidual unitAmplitude linearPhase unitIndex k x = 0 := by
  set c := Complex.I * (k : ℂ) with hc
  have hDeriv (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul c).cexp
  have hFirst : deriv (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * c := funext fun t ↦ (hDeriv t).deriv
  unfold eikonalResidual eikonalWave
  simp only [Fin.sum_univ_one, Function.update_self, one_mul, Complex.ofReal_one, one_pow, ← hc]
  rw [hFirst]
  have hSecond := ((hDeriv (x 0)).mul_const c).deriv
  change deriv (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) * c) (x 0) = _ at hSecond
  rw [hSecond]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hcSq : c * c = -(k : ℂ) ^ 2 := by
    rw [← pow_two, hc, mul_pow, Complex.I_sq, neg_one_mul]
  rw [mul_assoc (Complex.exp (c * (x 0 : ℂ))) c c, hcSq]
  simp only [linearPhase, Complex.ofReal_inv]
  field_simp
  ring

end Coelestis.Electromagnetism
