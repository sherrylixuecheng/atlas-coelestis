import CoelestisStatements.SoftMatter.FrankFrameBoundary
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Frank saddle-splay under compactly supported variations (PS-15)

Two globally C² fields that agree off a compact set have the same
saddle-splay flux on the faces of any box enclosing that set strictly.
The density difference also vanishes off the compact set, so its integral
over any region containing the set is zero. This gives interior
variation invariance for the saddle-splay term of the Frank energy with a
constant coefficient. This comparison does not require boundary
regularity, and it does not identify the flux on a curved boundary.
-/

set_option autoImplicit false
open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.SoftMatter

/-- The Cartesian director gradient, with row i and column j equal to ∂ⱼnᵢ. -/
noncomputable def frankDirectorGradient (n : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun y => n y i) x (Pi.single j 1)

/-- A compactly supported change of the director has zero integrated
saddle-splay density difference on any region containing the support. -/
theorem frank_saddleSplay_compactVariation
    (D K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (hKD : K ⊆ D)
    (n m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) (hAgree : EqOn n m Kᶜ) :
    (∫ x in D, frankSaddleDensity (frankDirectorGradient n x) -
      frankSaddleDensity (frankDirectorGradient m x)) = 0 := by
  sorry

/-- When the two saddle-splay densities are integrable on the region,
an interior compactly supported variation preserves the saddle-splay energy. -/
theorem frank_saddleSplay_integral_eq_of_compactVariation
    (D K : Set (Fin 3 → ℝ)) (hK : IsCompact K) (hKD : K ⊆ D)
    (n m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (hm : ContDiff ℝ 2 m) (hAgree : EqOn n m Kᶜ)
    (hnInt : IntegrableOn (fun x => frankSaddleDensity (frankDirectorGradient n x)) D)
    (hmInt : IntegrableOn (fun x => frankSaddleDensity (frankDirectorGradient m x)) D) :
    (∫ x in D, frankSaddleDensity (frankDirectorGradient n x)) =
      ∫ x in D, frankSaddleDensity (frankDirectorGradient m x) := by
  sorry

end Coelestis.SoftMatter
