import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# GR-09 · Quantitative retarded stress-source approximations

For an observer at radius `r` in a unit direction and sources in a compact
spatial set of Euclidean radius at most `R < r`, compare the exact flat
retarded kernel with two leading approximations. A uniform source amplitude
bound controls geometric dilution. A uniform time Lipschitz bound controls
the time-argument error, of size at most `R` for the common retarded time and
`R² / (2(r − R))` when the directional delay is retained.

The volume is coordinate Lebesgue measure and the observation distance is
Euclidean. The field equation and radiative flux law are outside this kernel
estimate. For the leading-term expansion see David Tong, *General Relativity*,
§5.3.1, (5.240)–(5.241).
Catalogue id: GR-09.
-/

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Coelestis.GeneralRelativity

/-- Exact source-to-observer distance in the flat retarded kernel. -/
noncomputable def quadrupoleRetardedDistance (n : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  ‖r • n - WithLp.toLp 2 x‖

/-- The directional delay obtained by keeping the linear source offset. -/
noncomputable def quadrupoleDirectionalDelay (n : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  r - ⟪n, WithLp.toLp 2 x⟫_ℝ

/-- Error of the common-time approximation to one component of the retarded
stress source, with independent geometric and time-variation terms. -/
theorem quadrupole_retarded_kernel_common_time_bound
    (S : ℝ → (Fin 3 → ℝ) → ℝ) (hS : Continuous (Function.uncurry S))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (R r B t : ℝ) (L : ℝ≥0) (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ x ∈ K, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ R)
    (hAmplitude : ∀ s x, x ∈ K → |S s x| ≤ B)
    (hTime : ∀ x ∈ K, LipschitzWith L (fun s => S s x)) :
    |r * (∫ x in K, S (t - quadrupoleRetardedDistance n r x) x /
      quadrupoleRetardedDistance n r x) - ∫ x in K, S (t - r) x| ≤
      (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R) := by
  sorry

/-- Keeping the directional delay gives a time-argument error that decays
with distance, under the same amplitude and uniform time Lipschitz bounds. -/
theorem quadrupole_retarded_kernel_directional_bound
    (S : ℝ → (Fin 3 → ℝ) → ℝ) (hS : Continuous (Function.uncurry S))
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (R r B t : ℝ) (L : ℝ≥0) (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ x ∈ K, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ≤ R)
    (hAmplitude : ∀ s x, x ∈ K → |S s x| ≤ B)
    (hTime : ∀ x ∈ K, LipschitzWith L (fun s => S s x)) :
    |r * (∫ x in K, S (t - quadrupoleRetardedDistance n r x) x /
      quadrupoleRetardedDistance n r x) - ∫ x in K, S (t - quadrupoleDirectionalDelay n r x) x| ≤
      (volume K).toReal * (B * R / (r - R) + (L : ℝ) * (R ^ 2 / (2 * (r - R)))) := by
  sorry

end Coelestis.GeneralRelativity
