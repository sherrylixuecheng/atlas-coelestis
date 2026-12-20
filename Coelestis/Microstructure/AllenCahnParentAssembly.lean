import Coelestis.Microstructure.AllenCahnIntervalComparison
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.Microstructure
/-- Human reference: Allen and Cahn, Acta Metallurgica 27 (1979), 1085,
https://doi.org/10.1016/0001-6160(79)90196-2.  This is the stated finite
interval parabolic comparison principle under explicit regularity and boundary
hypotheses. -/
theorem allen_cahn_parent_comparison (f : ℝ × ℝ → ℝ) (T a b D L : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : 0 ≤ D)
    (hCont : Continuous f)
    (hTime : ∀ x, Differentiable ℝ (fun t => f (t, x)))
    (hSpace : ∀ t, Differentiable ℝ (fun x => f (t, x)))
    (hSecond : ∀ t, Differentiable ℝ (deriv (fun x => f (t, x))))
    (hInitial : ∀ x ∈ Icc a b, f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, f (t, a) ≤ 0 ∧ f (t, b) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b, 0 < f (t, x) →
      deriv (fun s => f (s, x)) t ≤
        D * deriv (deriv (fun y => f (t, y))) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, f (t, x) ≤ 0 :=
  allenCahn_interval_comparison f T a b D L hT hab hD hCont hTime hSpace hSecond hInitial hBoundary hPDE
end Coelestis.Microstructure
