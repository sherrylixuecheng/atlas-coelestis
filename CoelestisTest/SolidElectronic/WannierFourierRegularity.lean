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

end Coelestis.SolidElectronic
