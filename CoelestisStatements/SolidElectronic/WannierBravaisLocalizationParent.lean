import CoelestisStatements.SolidElectronic.WannierL2BravaisOrdinalLocalization
import CoelestisStatements.SolidElectronic.WannierBravaisDifferentialIdentity
import CoelestisStatements.SolidElectronic.WannierBravaisPhysicalBand
import CoelestisStatements.SolidElectronic.WannierBlochGaugeFlux

/-!
# BS-15 · Bravais localization dichotomy for real L² cell potentials

An isolated ordinal band cluster yields the original covariant Riesz
projector in the normalized reciprocal coordinates. Its curvature flux
agrees on every fundamental face with the flux in the periodic phase
convention. The inverse Bloch transform and direct-cell Jacobian then
produce orthonormal basis generators with actual Bravais translates.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, Eqs. (1), (2), and (4)–(6).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set UnitAddTorus
open scoped Classical Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance bravaisParentCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance bravaisParentCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance bravaisParentCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

/-- For a planar Bravais crystal with a real square-integrable periodic
potential, the original Riesz curvature flux vanishes exactly when the
isolated ordinal cluster has exponentially localized orthonormal Wannier
basis generators on physical space. -/
theorem wannier_bravais_planar_l2_localization_dichotomy
    (A B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (hAB : WannierBravaisDualPair A B)
    (V : WannierL2BlochCell 2)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 2
    let hd : 2 ≤ 3 := by norm_num
    let C := (2 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : ℂ × ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B ![z.1,z.2])
    ∀ (hGap : ∀ x : ℝ × ℝ, (∃ a, WannierOrdinalGap J (H (x.1,x.2)) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (H (x.1,x.2)) n₂ b)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ) (Q : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ))
      (U : ℂ × ℂ → E →L[ℂ] E)
      (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2))
      (P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2))),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1,x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1,x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ (k : Fin 2 → ℂ) (n : Fin 2 → ℤ) (x : Fin 2 → ℝ),
        wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (wannierBravaisPlaneWave n) x =
          wannierBravaisSymbol B k n * wannierBravaisPlaneWave n x) ∧
      (∀ u, e u =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict (wannierPhysicalCell 0)]
        fun x => u (fun j => (x j : UnitAddCircle))) ∧
      (∀ x y : ℝ, P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (x,y))) ∧
      (let a (p : ℝ × ℝ) := (2 * Real.pi * p.1, 2 * Real.pi * p.2)
       let R (p : ℝ × ℝ) := wannierGraphRiesz J (H ((a p).1,(a p).2))
         (wannierGapCircleCenter (α (a p)) (β (a p))) (wannierGapCircleRadius (α (a p)) (β (a p)))
       (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature R (1,0) (0,1) p) = 0 ↔
        WannierBravaisPhysicalBandLocalization A (r + 1) P) := by
  sorry

/-- The three original Riesz face fluxes classify exponential
localization of orthonormal Wannier basis generators in the direct
Bravais lattice with an L² real cell potential. -/
theorem wannier_bravais_three_l2_localization_dichotomy
    (A B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hAB : WannierBravaisDualPair A B)
    (V : WannierL2BlochCell 3)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 3
    let hd : 3 ≤ 3 := le_rfl
    let C := (3 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : Fin 3 → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let Hreal (x : Fin 3 → ℝ) := H (fun j => (x j : ℂ))
    ∀ (hGap : ∀ x : Fin 3 → ℝ, (∃ a, WannierOrdinalGap J (Hreal x) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (Hreal x) n₂ b)),
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
      (U : (Fin 3 → ℂ) → E →L[ℂ] E)
      (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3))
      (P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3))),
      Continuous α ∧ Continuous β ∧
      (∀ x, WannierOrdinalGap J (Hreal x) n₁ (α x) ∧
        WannierOrdinalGap J (Hreal x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ (k : Fin 3 → ℂ) (n : Fin 3 → ℤ) (x : Fin 3 → ℝ),
        wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (wannierBravaisPlaneWave n) x =
          wannierBravaisSymbol B k n * wannierBravaisPlaneWave n x) ∧
      (∀ u, e u =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (wannierPhysicalCell 0)]
        fun x => u (fun j => (x j : UnitAddCircle))) ∧
      (∀ x : Fin 3 → ℝ, P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (fun j => (x j : ℂ)))) ∧
      (let R (p : ℝ × (ℝ × ℝ)) :=
        let z := wannierGappedMomentum p
        let x := fun j => (z j).re
        wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))
       WannierHilbertThreeFaceFluxZero R ↔ WannierBravaisPhysicalBandLocalization A (r + 1) P) := by
  sorry

end Coelestis.SolidElectronic
