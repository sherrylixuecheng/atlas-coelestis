import CoelestisStatements.SolidElectronic.WannierFermiGapContours
import CoelestisStatements.SolidElectronic.WannierLocalSpectralContours

/-!
# BS-15 · Localization of a composite periodic Schrödinger cluster

Two continuous reciprocal-periodic energy thresholds in fiber spectral gaps
select all bands between them. A circle with endpoints at the two thresholds
can be frozen locally. Local analytic projections agree on their real overlaps,
their common finite rank is constant, and the periodic Bloch trivialization
identifies translated contours. The resulting projection satisfies the intrinsic
three-face localization criterion.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

/-- Moving reciprocal-periodic endpoints identify the same Riesz cut at
translated momenta. Local resolvent circles glue and give a positive constant
cluster rank from nonemptiness at one real momentum. -/
theorem wannier_periodic_window_contours_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ z j v,
      H (Function.update z j (z j + 2 * Real.pi)) (S j v) = T j (H z v))
    (hTriv : ∀ z j, U (Function.update z j (z j + 2 * Real.pi)) *
      (T j).toContinuousLinearMap = U z)
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
      star (U z) = Ring.inverse (U z))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ) (C : (Fin 3 → ℝ) → Finset ι)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (α β : (Fin 3 → ℝ) → ℝ)
    (hαper : ∀ j, Function.Periodic α (Pi.single j (2 * Real.pi)))
    (hβper : ∀ j, Function.Periodic β (Pi.single j (2 * Real.pi)))
    (hOrder : ∀ x, α x < β x) (x₀ : Fin 3 → ℝ) (hNonempty : (C x₀).Nonempty)
    (hLocal : ∀ x : Fin 3 → ℝ,
      let c := wannierGapCircleCenter (α x) (β x)
      let R := wannierGapCircleRadius (α x) (β x)
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H (fun i => (y i : ℂ)))) ∧
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R) :
    let p (x : Fin 3 → ℝ) :=
      let z := fun i => (x i : ℂ)
      U z * wannierRealOccupiedProjector (b x) (C x) * Ring.inverse (U z)
    ∃ (r : ℕ) (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t ∧ Q (fun j => (x j : ℂ)) = p x) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  sorry

/-- For the actual three-dimensional periodic Schrödinger graph, the bands
strictly between two continuous reciprocal-periodic thresholds in spectral
gaps satisfy the intrinsic localization dichotomy. Nonemptiness is required
at one real fiber. The real projection is the gauged Riesz projection around
that fiber's interval. -/
theorem wannier_real_periodic_schrodinger_composite_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (α β : (Fin 3 → ℝ) → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (hαper : ∀ j, Function.Periodic α (Pi.single j (2 * Real.pi)))
    (hβper : ∀ j, Function.Periodic β (Pi.single j (2 * Real.pi)))
    (hOrder : ∀ x, α x < β x) (x₀ : Fin 3 → ℝ) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hGap : ∀ x v, J v ≠ 0 →
          A x v ≠ (α x : ℂ) • J v ∧ A x v ≠ (β x : ℂ) • J v)
      (hOccupied : ∃ (e : ℝ) (v : D),
          α x₀ < e ∧ e < β x₀ ∧ J v ≠ 0 ∧ A x₀ v = (e : ℂ) • J v),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    ∃ (r : ℕ) (Q : (Fin 3 → ℂ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : Set (Fin 3 → ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  sorry

end Coelestis.SolidElectronic
