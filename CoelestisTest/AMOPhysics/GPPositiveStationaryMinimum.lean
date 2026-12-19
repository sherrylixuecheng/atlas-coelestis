import Coelestis.AMOPhysics.GPPositiveStationaryMinimum
import Coelestis.AMOPhysics.GPHarmonicLinearGround

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.AMOPhysics

-- A normalized stationary witness at g = 2 in the compensated trap
-- V(x) = x² - 2u(x)², with the sign-flipped normalized competitor.
example :
    let u := gpLinearTrapGaussian
    let V := fun x => x ^ 2 - 2 * u x ^ 2
    (∫ x, u x ^ 2) = 1 ∧
    (∫ x, gpRepulsiveDensity (V x) 2 (-u x) (x * u x) -
      gpRepulsiveDensity (V x) 2 (u x) (-x * u x)) = 0 := by
  dsimp only
  obtain ⟨_, hu, _, _, _, _, hnorm, _⟩ := gp_linear_trap_gaussian_minimizer
  refine ⟨hnorm, ?_⟩
  let u := gpLinearTrapGaussian
  let du := fun x => -x * u x
  let v := fun x => -u x
  let dv := fun x => x * u x
  let w := fun x : ℝ => -x
  let dw : ℝ → ℝ := fun _ => -1
  let V := fun x => x ^ 2 - 2 * u x ^ 2
  have hv (x : ℝ) : HasDerivAt v (dv x) x := by
    simpa [u, v, dv] using (hu x).fun_neg
  have hd (x : ℝ) : gpRepulsiveDensity (V x) 2 (v x) (dv x) -
      gpRepulsiveDensity (V x) 2 (u x) (du x) = 0 := by
    simp only [gpRepulsiveDensity, u, du, v, dv]
    ring
  have hgap := gp_positive_stationary_gap u du v dv w dw V 2 1
    (fun _ => rfl) (fun x => by dsimp [w, dw, V]; ring)
    hu hv (fun x => (hasDerivAt_id' x).fun_neg)
    (by simp [hd]) (by simp [u, v]) (by simp [u, v])
    (by simp [u, v, w, dv]) (by simp [u, v])
    (by simp [u, v]) (by simp [u, v])
  simpa [u, v, w, dv, du, V] using hgap

example : gpRepulsiveDensity 3 2 2 1 = 29 := by norm_num [gpRepulsiveDensity]

end Coelestis.AMOPhysics
