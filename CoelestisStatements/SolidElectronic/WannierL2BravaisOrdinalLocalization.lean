import CoelestisStatements.SolidElectronic.WannierL2BlochSpectralData
import CoelestisStatements.SolidElectronic.WannierPlanarOrdinalLocalization
import CoelestisStatements.SolidElectronic.WannierCompositePhysicalLocalization

/-!
# BS-15 · Ordinal-gap localization for L² Bravais potentials

The common weighted Fourier chart supplies the graph required by local
Riesz contours. The angular reparametrization fixes the reciprocal periods,
and the physical Bloch phase supplies the periodic gauge.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, Eqs. (1) and (4)–(6). Catalogue
parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Classical InnerProduct Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance l2OrdinalCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance l2OrdinalCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance l2OrdinalCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)


/-- The actual planar Bravais Schrödinger graph with an L² real potential
and an isolated ordinal cluster has the intrinsic localization dichotomy. -/
theorem wannier_l2_bravais_planar_ordinal_localization_with_rank
    (B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (V : WannierL2BlochCell 2)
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
      (U : ℂ × ℂ → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1,x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1,x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ (z : Fin 3 → ℂ) j, let y := Function.update z j (z j + 2 * Real.pi)
        U (y 0,y 1) * (T j).toContinuousLinearMap = U (z 0,z 1)) ∧
      (∀ x y : ℝ, Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
        Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        star (U z) = Ring.inverse (U z)) ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        Module.finrank ℂ (wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))).toLinearMap.range = n₂ - n₁) ∧
      n₂ - n₁ = r + 1 ∧
      (∀ (x : ℝ × ℝ) (u : E), let z : ℂ × ℂ := (x.1,x.2)
        U z u =ᵐ[volume] fun t => Complex.exp (Complex.I * ∑ j : Fin 2, ((![x.1, x.2] : Fin 2 → ℝ) j : ℂ) *
          (((UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q s) := by
  sorry

/-- The ordinal localization criterion with an existential generator count. -/
theorem wannier_l2_bravais_planar_ordinal_localization
    (B : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ)) (V : WannierL2BlochCell 2)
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
      (U : ℂ × ℂ → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1,x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1,x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : ℝ × ℝ, let z : ℂ × ℂ := (x.1,x.2)
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x,y)) (2 * Real.pi : ℂ)) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ (z : Fin 3 → ℂ) j, let y := Function.update z j (z j + 2 * Real.pi)
        U (y 0,y 1) * (T j).toContinuousLinearMap = U (z 0,z 1)) ∧
      (∀ x y : ℝ, Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
        Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q s) := by
  sorry

/-- Three-dimensional Bravais Schrödinger fibers with real L² potential
and an isolated ordinal cluster admit periodic analytic Riesz projections.
Their intrinsic three-face fluxes classify analytic Wannier localization. -/
theorem wannier_l2_bravais_three_ordinal_localization_with_rank
    (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (V : WannierL2BlochCell 3)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 3
    let hd : 3 ≤ 3 := le_rfl
    let C := (3 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : Fin 3 → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin 3 → ℝ) := H (fun j => (x j : ℂ))
    ∀ (hGap : ∀ x : Fin 3 → ℝ, (∃ a, WannierOrdinalGap J (A x) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (A x) n₂ b)),
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
      (U : (Fin 3 → ℂ) → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧
        WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ z j, Q (Function.update z j (z j + 2 * Real.pi)) = Q z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        star (U z) = Ring.inverse (U z)) ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        Module.finrank ℂ (wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x))
          (wannierGapCircleRadius (α x) (β x))).toLinearMap.range = n₂ - n₁) ∧
      n₂ - n₁ = r + 1 ∧
      (∀ (x : Fin 3 → ℝ) (u : E), let z : Fin 3 → ℂ := fun j => (x j : ℂ)
        U z u =ᵐ[volume] fun t => Complex.exp (Complex.I * ∑ j : Fin 3, (x j : ℂ) *
          (((UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ) t).val j : ℝ) : ℂ)) * u t) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q s) := by
  sorry

/-- The ordinal localization criterion with an existential generator count. -/
theorem wannier_l2_bravais_three_ordinal_localization
    (B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (V : WannierL2BlochCell 3)
    (hV : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 3))), star (V x) = V x)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierL2BlochCell 3
    let hd : 3 ≤ 3 := le_rfl
    let C := (3 : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let J := wannierL2BlochInclusion hd
    let H (z : Fin 3 → ℂ) := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V (wannierBravaisAngularMomentum B z)
    let A (x : Fin 3 → ℝ) := H (fun j => (x j : ℂ))
    ∀ (hGap : ∀ x : Fin 3 → ℝ, (∃ a, WannierOrdinalGap J (A x) n₁ a) ∧
        (∃ b, WannierOrdinalGap J (A x) n₂ b)),
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
      (U : (Fin 3 → ℂ) → E →L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      Continuous α ∧ Continuous β ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧
        WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen s ∧ AnalyticOnNhd ℂ Q s ∧
      (∀ x : Fin 3 → ℝ, let z : Fin 3 → ℂ := fun j => x j
        z ∈ s ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ z j, Q (Function.update z j (z j + 2 * Real.pi)) = Q z) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) * (T j).toContinuousLinearMap = U z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q s) := by
  sorry

end Coelestis.SolidElectronic
