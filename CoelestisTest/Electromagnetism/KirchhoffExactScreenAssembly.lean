import Coelestis.Electromagnetism.KirchhoffExactScreenAssembly

set_option autoImplicit false
namespace Coelestis.Electromagnetism
open MeasureTheory Set
open scoped Topology
local notation "E3" => EuclideanSpace ℝ (Fin 3)

example (k z : ℝ) (hz : 0 < z)
    (u : E3 → ℂ) (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hZero : ∀ i c, c = a i ∨ c = b i →
      kirchhoffFaceTraceBound k u (screenPoint3 (a 2 + z) x) a b i c = 0) :
    u (screenPoint3 (a 2 + z) x) = kirchhoffField k z (screenRect a b)
      (fun r => u (screenPoint3 (a 2) r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x := by
  exact kirchhoff_exact_screen_of_zero_omitted_trace k z hz u x a b hu hx0 hx1 hzb
    hHelmholtz hZero

end Coelestis.Electromagnetism

example : True := by
  trivial
