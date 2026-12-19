import Coelestis.Plasma.VlasovPoissonDispersion
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Coelestis.Plasma

open MeasureTheory Set

-- A synthetic compactly supported response witnesses both normalized mode
-- equations and gives the unit dispersion integral at phase speed i.
example :
    (1 : ℂ) = ∫ v : ℝ,
      (((v : ℂ) - Complex.I) * indicator (Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) v) /
        ((v : ℂ) - Complex.I) := by
  let f := indicator (Icc (0 : ℝ) 1) (fun _ => (1 : ℂ))
  have hf : (∫ v : ℝ, f v) = 1 := by
    dsimp [f]
    rw [integral_indicator_const (1 : ℂ) measurableSet_Icc]
    norm_num [Real.volume_real_Icc]
  simpa only [one_mul] using
    (vlasov_poisson_dispersion_of_nonzero_mode
      (fun v => ((v : ℂ) - Complex.I) * f v) f
      (c := Complex.I) (E := 1) (α := 1) (by simp) one_ne_zero
      (by simp) (by simpa only [one_mul] using hf.symm))

end Coelestis.Plasma
