import Coelestis.SolidElectronic.WannierFourierRegularity

set_option autoImplicit false
namespace Coelestis.SolidElectronic

example : wannierFourierTerm (d := 2) (fun _ => 1) 0 0 = 1 := by
  simp [wannierFourierTerm]

example :
    DifferentiableOn ℂ
      (fun w => ∑' n, wannierFourierTerm (d := 2) (fun _ => 0) n (fun _ => w))
      {w | |w.im| < 1} := by
  simpa using
    (wannier_exponential_fourier_holomorphic_line (d := 2) (fun _ => 0)
      (a := 2) (b := 1) (M := 1) (by norm_num) (by intros; simpa using Real.exp_nonneg _)
      (fun _ => 0) (fun _ => 1))

/-- Non-zero exponentially localized coefficients `c_n = e^{−2 |n|₁}` (every cell occupied) satisfy
the decay hypothesis with `a = 2`, `M = 1`, so their Fourier synthesis is holomorphic on the
line `w ↦ (w, w)` inside the tube `|Im w| < 1`. -/
example :
    DifferentiableOn ℂ
      (fun w => ∑' n, wannierFourierTerm (d := 2)
        (fun n => ((Real.exp (-2 * (latticeFreqSize n : ℝ)) : ℝ) : ℂ)) n (fun j => 0 + w * 1))
      {w | ∀ j : Fin 2, |((0 : Fin 2 → ℂ) j + w * (fun _ => (1 : ℂ)) j).im| < 1} :=
  wannier_exponential_fourier_holomorphic_line (d := 2) _ (a := 2) (b := 1) (M := 1)
    (by norm_num)
    (fun n => by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul])
    0 (fun _ => 1)

end Coelestis.SolidElectronic
