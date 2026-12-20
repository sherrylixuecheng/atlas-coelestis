import Coelestis.Electromagnetism.KirchhoffFaceTraceBound

/-! EL-10 · Exact screen representation when omitted face traces vanish. -/
set_option autoImplicit false
namespace Coelestis.Electromagnetism
open MeasureTheory Set
open scoped Topology
local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem kirchhoff_exact_screen_of_zero_omitted_trace (k z : ℝ) (hz : 0 < z)
    (u : E3 → ℂ) (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0)
    (hZero : ∀ i c, c = a i ∨ c = b i → kirchhoffFaceTraceBound k u (screenPoint3 (a 2 + z) x) a b i c = 0) :
    u (screenPoint3 (a 2 + z) x) = kirchhoffField k z (screenRect a b)
      (fun r => u (screenPoint3 (a 2) r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x := by
  have h := kirchhoff_box_screen_error_le_traceBound k z hz u x a b hu hx0 hx1 hzb hHelmholtz
  dsimp at h
  rw [hZero 0 (b 0) (Or.inr rfl), hZero 0 (a 0) (Or.inl rfl),
      hZero 1 (b 1) (Or.inr rfl), hZero 1 (a 1) (Or.inl rfl),
      hZero 2 (b 2) (Or.inr rfl)] at h
  norm_num at h
  exact sub_eq_zero.mp h
end Coelestis.Electromagnetism
