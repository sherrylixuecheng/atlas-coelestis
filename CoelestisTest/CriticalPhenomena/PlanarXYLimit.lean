import Coelestis.CriticalPhenomena.PlanarXYLimit

/-! CP-22 · A zero-inverse-temperature partition sum and diagonal witnesses.
The inverse temperature β = 0 gives the uniform law. -/

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (n : ℕ) : (∫ θ, planarXYWeight n 0 θ ∂planarXYReference n) = 1 := by
  simp [planarXYWeight, integral_const, Measure.real, planarXYReference_univ]

example : planarXYCorrelation 0 12 0 0 = 1 := planarXYCorrelation_self _ _ _

example (β : ℝ) (x : ℤ × ℤ) :
    ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n β x x) atTop (𝓝 r) :=
  planarXY_limit_of_growth β x x (by intros; simp [planarXYCorrelation_self])

example (β : ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ r : ℝ, |r| ≤ 1 ∧ Tendsto (fun k => planarXYCorrelation (φ k) β 0 (1, 0)) atTop (𝓝 r) := by
  obtain ⟨φ, hφ, G, hlim, hb, _, _⟩ := planarXY_subsequence β
  exact ⟨φ, hφ, G 0 (1, 0), hb _ _, hlim _ _⟩

example (n : ℕ) : Tendsto (fun β => planarXYCorrelation n β 0 (0, 1))
    (𝓝 0) (𝓝 (planarXYCorrelation n 0 0 (0, 1))) :=
  (planarXYCorrelation_continuous n 0 (0, 1)).continuousAt

end Coelestis.CriticalPhenomena
