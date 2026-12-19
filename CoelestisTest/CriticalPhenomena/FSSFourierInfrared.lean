import Coelestis.CriticalPhenomena.FSSFourierInfrared

/-!
# Tests for CP-18 · Fourier-space infrared bound on the periodic box

* Witness: the hypotheses of `fssTorusGibbs_fourierSecondMoment_le` hold together for a
  one-point spin space with the Dirac a priori measure, spin `1`, `β = 1`, on the box
  `(ZMod 2)^1` at the momentum `p = 1`.
* Known answers: `λ_p = 4` for `L = 4`, `d = 1`, `p = 1` (oriented bonds count each pair
  twice, so this is twice the single-direction value `2(1 - cos(π/2)) = 2`); the pairing of
  `p = (1, 1)` with `x = (1, 2)` on `(ZMod 4)^2` is `3`; the cosine mode at the origin is `1`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena.Test

/-- Hypotheses hold together: Dirac a priori measure, unit spin map, `L = 2`, `β = 1`,
momentum `p = 1`. -/
example :
    (∫ ω, ‖∑ x, Complex.exp (↑(fssFIAngle (fssFIPairing (fun _ : Fin 1 => (1 : ZMod 2)) x)) *
        Complex.I) * ((fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (ω x) 0 : ℂ)‖ ^ 2
        ∂(fssFIGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
          (fssFITorusCoupling 1))) ≤
      2 / 1 / fssFIEigenvalue (fun _ : Fin 1 => (1 : ZMod 2)) *
        Fintype.card (Fin 1 → ZMod 2) :=
  fssTorusGibbs_fourierSecondMoment_le (by decide) _ measurable_const ⟨1, fun _ _ => by simp⟩
    one_pos 0 (fun h => absurd (congrFun h 0) (by decide))

/-- The momentum `p = 1` on `(ZMod 2)^1` has a positive eigenvalue. -/
example : 0 < fssFIEigenvalue (fun _ : Fin 1 => (1 : ZMod 2)) :=
  fssFIEigenvalue_pos fun h => absurd (congrFun h 0) (by decide)

/-- Known answer: `λ_p = 4` for `L = 4`, `d = 1`, `p = 1`. -/
example : fssFIEigenvalue (fun _ : Fin 1 => (1 : ZMod 4)) = 4 := by
  rw [fssFIEigenvalue_eq_of_two_lt (by norm_num)]
  have h1 : (1 : ZMod 4).val = 1 := rfl
  simp only [h1, Finset.univ_unique, Finset.sum_singleton]
  have : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
  rw [this, Real.cos_pi_div_two]
  norm_num

/-- Known answer: `⟨(1, 1), (1, 2)⟩ = 3` in `ZMod 4`. -/
example : fssFIPairing (![1, 1] : Fin 2 → ZMod 4) ![1, 2] = 3 := by decide

/-- Known answer: the cosine mode equals `1` at the origin. -/
example (p : Fin 2 → ZMod 4) : fssFICosMode p 0 = 1 := by
  simp [fssFICosMode, fssFIPairing, fssFIAngle]

end Coelestis.CriticalPhenomena.Test
