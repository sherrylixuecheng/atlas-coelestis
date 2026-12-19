import Mathlib
import CoelestisStatements.Microstructure.SurfaceDiffusionGroove

/-!
# MK-22 · Recover a Mullins groove from the biharmonic heat kernel

For a normalized even kernel K the slope is twice its upper tail times
the prescribed root slope. Integrate once more with the far-field value
fixed to zero. The kernel equation 4 K''' = x K gives the similarity
ODE, while the first absolute moment controls the tail at infinity.
Only the half-mass and zero derivative at the origin are needed from parity.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace Coelestis.Microstructure

noncomputable def grooveTail (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, g y

noncomputable def grooveProfile (K : ℝ → ℝ) (s x : ℝ) : ℝ :=
  (2*s) * (x * grooveTail K x - grooveTail (fun y => y * K y) x)

theorem groove_tail_deriv {g : ℝ → ℝ} (hc : Continuous g) (hi : Integrable g) (x : ℝ) :
    HasDerivAt (grooveTail g) (-g x) x := by
  sorry

theorem groove_profile_decay {K : ℝ → ℝ} (hi : Integrable K)
    (hm : Integrable (fun y => y * K y)) (s : ℝ) :
    Tendsto (grooveProfile K s) atTop (𝓝 0) := by
  sorry

theorem groove_profile_deriv {K : ℝ → ℝ} (hc : Continuous K) (hi : Integrable K)
    (hm : Integrable (fun y => y * K y)) (s x : ℝ) :
    HasDerivAt (grooveProfile K s) (2*s * grooveTail K x) x := by
  sorry

theorem groove_profile_ode {K : ℝ → ℝ} (hc : ContDiff ℝ 2 K) (hi : Integrable K)
    (hm : Integrable (fun y => y * K y)) (hzero : deriv K 0 = 0)
    (hmass : grooveTail K 0 = 1/2)
    (hode : ∀ x, HasDerivAt (deriv (deriv K)) (x * K x / 4) x)
    (hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0)) (s : ℝ) :
    ContDiff ℝ 4 (grooveProfile K s) ∧ deriv (grooveProfile K s) 0 = s ∧
      iteratedDeriv 3 (grooveProfile K s) 0 = 0 ∧
      ∀ x, 4 * iteratedDeriv 4 (grooveProfile K s) x + grooveProfile K s x -
        x * deriv (grooveProfile K s) x = 0 := by
  sorry

end Coelestis.Microstructure
