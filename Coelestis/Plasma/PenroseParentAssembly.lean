import Coelestis.Plasma.PenroseWaterbagMixture
set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.Plasma
/-- Human reference: Penrose, Phys. Fluids 3 (1960), 258,
https://doi.org/10.1063/1.1705994.  This is the symmetric finite waterbag
mixture version with the displayed threshold assumptions. -/
theorem penrose_parent_waterbag_assembly {ι : Type*} [Fintype ι]
    (a b h : ι → ℝ) (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hh : ∀ i, 0 ≤ h i)
    (hbound : ∀ i, b i ≤ B)
    (hThreshold : k ^ 2 < ∑ i, 2 * h i * (1 / a i - 1 / b i)) :
    ∃ η : ℝ, 0 < η ∧ η < B ∧
      (∑ i, waterbagDielectricResponse (a i) (b i) (h i) ((η : ℂ) * Complex.I)) =
        (k : ℂ) ^ 2 :=
  penrose_waterbag_mixture_growing_mode a b h B k hB hk ha hab hh hbound hThreshold
end Coelestis.Plasma
