import CoelestisStatements.CondensedMatter.HaldaneInteriorChern
import Mathlib.Analysis.Complex.RealDeriv

/-!
# CD-14 · Berry curvature of the differentiated Haldane projector

In the phase-angle convention of `HaldaneInteriorChern`, write the occupied
projector as `(1 - n·σ)/2` for the normalized Bloch texture `n`. Differentiate
the matrix entries along the two real momentum coordinates before taking the
projector commutator. The derivatives are exactly the Pauli tangents in the
existing texture-curvature formula. The gap criterion gives differentiability
of the normalized Haldane texture, so its established flux equals the integral
of this projector curvature. The real-space net flux and Hall conductance are
separate results. Catalogue: CD-14.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.CondensedMatter

/-- The real Berry curvature with momentum derivatives of the actual projector entries. -/
noncomputable def haldaneProjectorBerryCurvature
    (X Y Z : ℝ × ℝ → ℝ) (k : ℝ × ℝ) : ℝ :=
  let P (p : ℝ × ℝ) := haldaneOccupiedProjector (X p) (Y p) (Z p)
  let d₁ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => P (t, k.2) i j) k.1
  let d₂ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => P (k.1, t) i j) k.2
  (Complex.I * Matrix.trace (P k * (d₁ * d₂ - d₂ * d₁))).re

/-- Matrix-entry derivatives give exactly the Pauli tangents of the texture formula. -/
theorem haldane_projector_berry_eq_texture (X Y Z : ℝ × ℝ → ℝ) (k : ℝ × ℝ)
    (hX : DifferentiableAt ℝ X k) (hY : DifferentiableAt ℝ Y k)
    (hZ : DifferentiableAt ℝ Z k) :
    haldaneProjectorBerryCurvature X Y Z k = haldaneTextureCurvature X Y Z k := by
  sorry

/-- The occupied-projector Chern integral equals the signed valley index at every gapped parameter. -/
theorem haldane_projector_chern_eq_valley_index (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    (1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneProjectorBerryCurvature
          (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) =
      haldaneNorthValleyIndex m c := by
  sorry

end Coelestis.CondensedMatter
