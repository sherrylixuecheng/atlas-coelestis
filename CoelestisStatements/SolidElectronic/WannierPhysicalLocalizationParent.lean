import CoelestisStatements.SolidElectronic.WannierPhysicalBlochFourier
import CoelestisStatements.SolidElectronic.WannierAngularBlochCoefficients
import CoelestisStatements.SolidElectronic.WannierPlanarOrdinalLocalization
import CoelestisStatements.SolidElectronic.WannierCompositeGapSelection
import CoelestisStatements.SolidElectronic.WannierBlochGaugeFlux
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# BS-15 · Physical Wannier generators and Bloch frames

Absolute convergence of the Fourier series follows from exponential localization of
its cell restrictions. The orthogonality relations for all translates fix every
Fourier coefficient of the Gram matrix of the resulting continuous sections.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
Phys. Rev. Lett. 98 (2007), 046402, Eq. (1), doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Set MeasureTheory UnitAddTorus Filter Complex
open scoped Classical ENNReal InnerProduct Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance physicalParentCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance physicalParentCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance physicalParentCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A Bloch transform with the positive physical Fourier sign. -/
noncomputable abbrev WannierPhysicalTransform (d : Type*) [Fintype d] :=
  Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
    Lp ℂ 2 (volume : Measure (d → ℝ))

/-- The actual spatial localization of a single Wannier function. -/
def WannierPhysicalExponentialWeight (f : Lp ℂ 2 (volume : Measure (d → ℝ))) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * ‖f x‖ₑ ^ 2 ∂volume) < ∞

/-- A Hilbert-valued continuous mode with the forward Bloch phase. -/
noncomputable def wannierPhysicalFourierTerm (R : d → ℤ) (y : WannierReferenceCellL2 d) :
    C(UnitAddTorus d, WannierReferenceCellL2 d) :=
  ⟨fun t => mFourier (-R) t • y, (mFourier (-R)).continuous.smul continuous_const⟩

/-- An exponentially localized spatial generator has a continuous Bloch
representative. Its Fourier expansion converges in the supremum norm. -/
theorem wannier_physical_decay_continuous_bloch_section
    (T : WannierPhysicalTransform d)
    (hT : ∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R))
    (f : Lp ℂ 2 (volume : Measure (d → ℝ))) (hf : WannierPhysicalExponentialWeight f) :
    ∃ v : C(UnitAddTorus d, WannierReferenceCellL2 d),
      T (wannierBlochSectionTranslate 0 v) = f ∧
      HasSum (fun R : d → ℤ =>
        wannierPhysicalFourierTerm R (wannierPhysicalCellRestriction R f)) v := by
  sorry

/-- Physical generators whose lattice translates are an orthonormal basis
of the Bloch band in the normalized inverse Bloch transform. -/
def WannierPhysicalBandLocalization (r : ℕ)
    (P : C(UnitAddTorus d, WannierReferenceCellL2 d →L[ℂ] WannierReferenceCellL2 d)) : Prop :=
  ∃ (T : WannierPhysicalTransform d) (w : (d → ℤ) × Fin r → Lp ℂ 2 (volume : Measure (d → ℝ))),
    (∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R)) ∧
    Orthonormal ℂ w ∧
    (∀ A i R, wannierPhysicalCellRestriction R (w (A,i)) =
      wannierPhysicalCellRestriction (R - A) (w (0,i))) ∧
    (∀ F : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)),
      (∀ᵐ t ∂(volume : Measure (UnitAddTorus d)), F t ∈ (P t).toLinearMap.range) ↔
      T F ∈ (Submodule.span ℂ (range w)).topologicalClosure) ∧
    ∀ i, WannierPhysicalExponentialWeight (w (0,i))

/-- Orthonormality of the translates is equivalent to pointwise
orthonormality of continuous Bloch representatives. -/
theorem wannier_physical_translates_pointwise_orthonormal {r : ℕ}
    (v : Fin r → C(UnitAddTorus d, WannierReferenceCellL2 d))
    (h : Orthonormal ℂ (fun p : (d → ℤ) × Fin r => wannierBlochSectionTranslate p.1 (v p.2))) :
    ∀ t, Orthonormal ℂ (fun i => v i t) := by
  sorry

/-- Exponentially localized physical generators with orthonormal and
complete translates recover a continuous pointwise Bloch frame. -/
theorem wannier_physical_band_localization_continuous_frame {r : ℕ}
    (P : C(UnitAddTorus d, WannierReferenceCellL2 d →L[ℂ] WannierReferenceCellL2 d))
    (hRank : ∀ t, Module.finrank ℂ (P t).toLinearMap.range = r)
    (hr : 0 < r) (hIdem : ∀ t, P t * P t = P t)
    (hLoc : WannierPhysicalBandLocalization r P) :
    ∃ v : Fin r → C(UnitAddTorus d, WannierReferenceCellL2 d),
      (∀ i, ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ R : d → ℤ,
        ‖mFourierCoeff (v i) (-R)‖ ≤ M * Real.exp (-b * wannierLatticeRadius R)) ∧
      ∀ t, Orthonormal ℂ (fun i => v i t) ∧
        Submodule.span ℂ (range (fun i => v i t)) = (P t).toLinearMap.range := by
  sorry

/-- A continuous orthonormal band frame whose Fourier coefficients decay
exponentially produces exponentially localized physical generators with
orthonormal and complete translates. -/
theorem wannier_physical_band_localization_of_frame {r : ℕ}
    (P : C(UnitAddTorus d, WannierReferenceCellL2 d →L[ℂ] WannierReferenceCellL2 d))
    (v : Fin r → C(UnitAddTorus d, WannierReferenceCellL2 d))
    (hFrame : ∀ t, Orthonormal ℂ (fun i => v i t) ∧
      Submodule.span ℂ (range (fun i => v i t)) = (P t).toLinearMap.range)
    (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hDecay : ∀ i (R : d → ℤ), ‖mFourierCoeff (wannierBlochSectionTranslate 0 (v i)) (-R)‖ ≤
      M * Real.exp (-a * wannierLatticeRadius R)) :
    WannierPhysicalBandLocalization r P := by
  sorry

/-- The analytic forward phase in the angular momentum coordinates. -/
noncomputable def wannierPhysicalAngularSlope (n : d → ℤ) : (d → ℂ) →L[ℂ] ℂ :=
  Complex.I • (∑ j : d, (n j : ℂ) • ContinuousLinearMap.proj j)

/-- Exponentially bounded cell sequences give jointly complex differentiable
Hilbert-valued Bloch series on every smaller tube. -/
theorem wannier_physical_hilbert_fourier_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : (d → ℤ) → E) {a b M : ℝ} (hb : b < a) (hM : 0 ≤ M)
    (hc : ∀ n, ‖c n‖ ≤ M * Real.exp (-a * wannierLatticeRadius n)) :
    DifferentiableOn ℂ (fun z => ∑' n, Complex.exp (wannierPhysicalAngularSlope n z) • c n)
      {z : d → ℂ | ∀ j, |(z j).im| < b} := by
  sorry

/-- A continuous torus Bloch section with exponentially decaying coefficients
has a periodic jointly holomorphic angular extension. -/
theorem wannier_torus_exponential_coefficients_holomorphic
    (v : C(UnitAddTorus d, WannierReferenceCellL2 d)) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hDecay : ∀ R : d → ℤ, ‖mFourierCoeff v (-R)‖ ≤ M * Real.exp (-a * wannierLatticeRadius R)) :
    ∃ U : (d → ℂ) → WannierReferenceCellL2 d,
      DifferentiableOn ℂ U {z | ∀ j, |(z j).im| < a / 2} ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) = U z) ∧
      ∀ x : d → ℝ, U (fun j => (x j : ℂ)) =
        v (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  sorry

/-- Three-dimensional analytic localization is equivalent to genuine
Euclidean exponential localization of orthonormal band generators. The
projection in angular coordinates and on the torus are identified by the
normalization (k = 2πt). -/
theorem wannier_physical_three_dimensional_localization_iff {r : ℕ} (hr : 0 < r)
    (P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3)))
    (Q : (Fin 3 → ℂ) → WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3))
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : ∀ x : Fin 3 → ℝ, Q (fun j => (x j : ℂ)) =
      P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)))
    (hRank : ∀ t, Module.finrank ℂ (P t).toLinearMap.range = r)
    (hIdem : ∀ t, P t * P t = P t) :
    WannierHilbertThreeDimensionalLocalization r Q s ↔ WannierPhysicalBandLocalization r P := by
  sorry

/-- In dimension two, the angular analytic localization criterion is
equivalent to Euclidean exponential localization of the band generators. -/
theorem wannier_physical_two_dimensional_localization_iff {r : ℕ} (hr : 0 < r)
    (P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2)))
    (Q : ℂ × ℂ → WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2))
    (s : Set (ℂ × ℂ)) (hs : IsOpen s) (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hP : ∀ x y : ℝ, Q (x, y) =
      P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)])
    (hRank : ∀ t, Module.finrank ℂ (P t).toLinearMap.range = r)
    (hIdem : ∀ t, P t * P t = P t) :
    WannierHilbertTwoDimensionalLocalization r Q s ↔ WannierPhysicalBandLocalization r P := by
  sorry

/-- The geometric half-open reference cell has the same normalized (L²)
realization as the position torus. The equivalence is evaluation on the
canonical representatives almost everywhere. -/
theorem wannier_reference_cell_position_torus :
    ∃ e : WannierReferenceCellL2 d ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus d)),
      (∀ u : WannierReferenceCellL2 d, e u =ᵐ[volume]
        fun t => u (UnitAddTorus.measurableEquivPiIoc (0 : d → ℝ) t).val) ∧
      ∀ u : Lp ℂ 2 (volume : Measure (UnitAddTorus d)),
        e.symm u =ᵐ[(volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0)]
          fun x => u (fun j => (x j : UnitAddCircle)) := by
  sorry

/-- The planar Hamiltonian Fourier coordinates and the geometric reference
cell are identified by the actual position-torus Fourier equivalence. -/
theorem wannier_planar_fourier_reference_cell :
    ∃ e : WannierPlanarFourierCoefficients ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2),
      ∀ u, e (wannierPlanarFourierTransform u) =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict
        (wannierPhysicalCell 0)] fun x => u (fun j => (x j : UnitAddCircle)) := by
  sorry

/-- The closed-cube Schrödinger cell measure and the half-open physical cell
have the same (L²) realization, through the position torus. -/
theorem wannier_three_cube_reference_cell :
    ∃ e : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3),
      ∃ A : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))),
        (∀ u, A u =ᵐ[volume] fun t => u (wannierFourierCubeRepresentative t)) ∧
        (∀ u, e u =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (wannierPhysicalCell 0)]
          fun x => A u (fun j => (x j : UnitAddCircle))) := by
  sorry

/-- The three occupied-band trace fluxes classify real-space exponential
localization after the physical cell unitary. -/
theorem wannier_three_dimensional_intrinsic_physical_localization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3))
    (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ Q s)
    (hPer : ∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) :
    ∃ P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3)),
      (∀ x : Fin 3 → ℝ, P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (fun j => (x j : ℂ)))) ∧
      (WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierPhysicalBandLocalization (r + 1) P) := by
  sorry

/-- The single planar occupied-band trace flux classifies real-space
exponential localization after the physical cell unitary. -/
theorem wannier_two_dimensional_intrinsic_physical_localization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2))
    (Q : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s) (hHol : AnalyticOnNhd ℂ Q s)
    (hX : ∀ y, Function.Periodic (fun x => Q (x,y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => Q (x,y)) (2 * Real.pi : ℂ))
    (hFiber : ∀ x y : ℝ, Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
      Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) :
    ∃ P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2)),
      (∀ x y : ℝ, P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (x,y))) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierPhysicalBandLocalization (r + 1) P) := by
  sorry

/-- A planar isolated ordinal cluster of the periodic Schrödinger operator
has exponentially localized orthonormal generators on Euclidean space
exactly when the trace flux of the original Riesz projector vanishes. -/
theorem wannier_planar_schrodinger_physical_ordinal_localization
    (V : C(UnitAddTorus (Fin 2), ℝ)) (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierPlanarFourierCoefficients
    let m : ℝ := ‖wannierPlanarFourierPotential V‖ + 1
    let hm : 0 < m := by dsimp [m]; positivity
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm
    let U := wannierPlanarFourierPhase
    ∀ (hIsolated : ∀ x : ℝ × ℝ, (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₂ c)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ)
      (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1, x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1, x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ (x : ℝ × ℝ), let z : ℂ × ℂ := (x.1, x.2)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      ∃ (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2))
        (P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2))),
        (∀ u, e (wannierPlanarFourierTransform u) =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict
          (wannierPhysicalCell 0)] fun x => u (fun j => (x j : UnitAddCircle))) ∧
        (∀ x y : ℝ, P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
          e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (x,y))) ∧
        n₂ - n₁ = r + 1 ∧
        (let A (p : ℝ × ℝ) := (2 * Real.pi * p.1, 2 * Real.pi * p.2)
         let R (p : ℝ × ℝ) := wannierGraphRiesz J (H ((A p).1, (A p).2))
          (wannierGapCircleCenter (α (A p)) (β (A p)))
          (wannierGapCircleRadius (α (A p)) (β (A p)))
         (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature R (1,0) (0,1) p) = 0 ↔
          WannierPhysicalBandLocalization (r + 1) P) := by
  sorry

/-- A three-dimensional isolated ordinal cluster of the periodic
Schrödinger operator has real-space exponentially localized Wannier
basis generators exactly when all three fluxes of the original Riesz projector vanish. -/
theorem wannier_real_periodic_schrodinger_physical_ordinal_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hIsolated : ∀ x, (∃ c, WannierOrdinalGap J (A x) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (A x) n₂ c)),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ)
      (Q : (Fin 3 → ℂ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : Set (Fin 3 → ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ j, Function.Periodic α (Pi.single j (2 * Real.pi))) ∧
      (∀ j, Function.Periodic β (Pi.single j (2 * Real.pi))) ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧ WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      ∃ (e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3))
        (F : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
        (P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3))),
        (∀ u, F u =ᵐ[volume] fun t => u (wannierFourierCubeRepresentative t)) ∧
        (∀ u, e u =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (wannierPhysicalCell 0)]
          fun x => F u (fun j => (x j : UnitAddCircle))) ∧
        (∀ x : Fin 3 → ℝ, P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
          e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (fun j => (x j : ℂ)))) ∧
        n₂ - n₁ = r + 1 ∧
        (let R (p : ℝ × (ℝ × ℝ)) :=
          let z := wannierGappedMomentum p
          let x := fun j => (z j).re
          wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
            (wannierGapCircleRadius (α x) (β x))
         WannierHilbertThreeFaceFluxZero R ↔ WannierPhysicalBandLocalization (r + 1) P) := by
  sorry

end Coelestis.SolidElectronic
