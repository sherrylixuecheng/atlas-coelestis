import Coelestis.Plasma.VlasovPoissonSelfConsistentEnergy

/-! PL-05 · Nonzero mixed derivative for a field linear in position and time. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example (t x : ℝ) :
    HasDerivAt (fun y => fderiv ℝ (fun z : ℝ × ℝ => z.1 * z.2) (t, y) (1, 0)) 1 x := by
  let E : ℝ × ℝ → ℝ := fun z => z.1 * z.2
  let ρ : ℝ → ℝ → ℝ := fun s _ => s
  let j : ℝ → ℝ → ℝ := fun _ y => -y
  have hE : ContDiff ℝ 2 E := contDiff_fst.mul contDiff_snd
  have hGauss (s y : ℝ) : fderiv ℝ E (s, y) (0, 1) = ρ s y - 0 := by
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, y))).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, y)))
    change HasFDerivAt E _ (s, y) at hd
    rw [hd.fderiv]
    simp [ρ, ContinuousLinearMap.smul_apply]
  have hj (s y : ℝ) : deriv (j s) y = -1 := (hasDerivAt_id' y).neg.deriv
  have hCont (s y : ℝ) : HasDerivAt (fun u => ρ u y) (-deriv (j s) y) s := by
    rw [hj s y, neg_neg]
    exact hasDerivAt_id' s
  simpa only [hj, neg_neg] using vlasov_poisson_mixed_field_derivative E ρ j 0 hE hGauss hCont t x

end CoelestisTest.Plasma
