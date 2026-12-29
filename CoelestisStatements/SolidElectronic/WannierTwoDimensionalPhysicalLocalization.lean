import CoelestisStatements.SolidElectronic.WannierCompositePhysicalLocalization
import CoelestisShared.WannierPlanarFourierData

/-!
# BS-15 · Two-dimensional intrinsic localization of periodic fibers

The single two-dimensional face flux is the intrinsic occupied trace.
The constant auxiliary momentum extension relates its compression to the
existing three-face comparison, while the Hilbert-valued Fourier bound
uses precisely the two physical coordinates.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/physrevlett.98.046402, equations (4)–(6).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Filter
open scoped Classical InnerProduct Topology ENNReal

namespace Coelestis.SolidElectronic

-- Use the normalized measure carried by Mathlib's torus Fourier basis.
noncomputable local instance planarFourierMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance planarFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The intrinsic occupied trace flux in the two angular coordinates. -/
def WannierHilbertTwoFaceFluxZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℂ × ℂ → E →L[ℂ] E) : Prop :=
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun q : ℝ × ℝ => P (↑(2 * Real.pi * q.1), ↑(2 * Real.pi * q.2))) (1, 0) (0, 1) k) = 0

/-- The intrinsic trace flux of the two-dimensional Hilbert projector
vanishes exactly when it has exponential Wannier localization. -/
theorem wannier_hilbert_two_dimensional_intrinsic_localization {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) (2 * Real.pi : ℂ))
    (hFiber : ∀ x y : ℝ, P (x, y) * P (x, y) = P (x, y) ∧ IsSelfAdjoint (P (x, y)) ∧
      Module.finrank ℂ (P (x, y)).toLinearMap.range = r + 1) :
    WannierHilbertTwoFaceFluxZero P ↔ WannierHilbertTwoDimensionalLocalization (r + 1) P s := sorry

/-- The two-dimensional part of a family occupying only the first two
momenta inherits periodic analyticity and its intrinsic Wannier criterion. -/
theorem wannier_hilbert_periodic_projection_slice {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (hs : IsOpen s) (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧ Module.finrank ℂ (P z).toLinearMap.range = r + 1) :
    let Q (p : ℂ × ℂ) := P ![p.1, p.2, 0]
    let t := {p : ℂ × ℂ | ![p.1, p.2, 0] ∈ s}
    IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
    (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
    (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := sorry

/-- Restriction of the three-dimensional free resolvent to its zero
transverse mode is exactly the planar free multiplier. -/
noncomputable def wannierPlanarFreeInclusion (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  let I := wannierPlanarFourierZeroExtension.toContinuousLinearMap
  I† ∘L (wannierPeriodicFreeInclusion ![k.1, k.2, 0] m hm ∘L I)

/-- The planar free reference resolvent is compact by restriction of
the three-dimensional compact inverse. -/
theorem wannier_planar_free_inclusion_compact (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    IsCompactOperator (wannierPlanarFreeInclusion k m hm) := sorry

/-- The planar reference resolvent has the two-dimensional kinetic
dispersion, with no contribution from transverse eigenmodes. -/
theorem wannier_planar_free_inclusion_apply (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (f : WannierPlanarFourierCoefficients) (n : Fin 2 → ℤ) :
    wannierPlanarFreeInclusion k m hm f n =
      (((m + ((2 * Real.pi * n 0 + k.1)^2 + (2 * Real.pi * n 1 + k.2)^2))⁻¹ : ℝ) : ℂ) * f n := sorry

/-- For a two-momentum graph family, a nonempty isolated composite
cluster selected by locally fixed contours has the intrinsic planar
localization criterion. The extra coordinate in the gluing construction
is constant. -/
theorem wannier_planar_graph_window_intrinsic_localization {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : ℂ × ℂ → D →L[ℂ] E) (U : ℂ × ℂ → E →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ j v, J (S j v) = T j (J v))
    (hCov : ∀ (z : Fin 3 → ℂ) j v,
      let y := Function.update z j (z j + 2 * Real.pi)
      H (y 0, y 1) (S j v) = T j (H (z 0, z 1) v))
    (hTriv : ∀ (z : Fin 3 → ℂ) j,
      let y := Function.update z j (z j + 2 * Real.pi)
      U (y 0, y 1) * (T j).toContinuousLinearMap = U (z 0, z 1))
    (hH : ∀ z, AnalyticAt ℂ H z) (hU : ∀ z, AnalyticAt ℂ U z) (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x y : ℝ, star (U (x, y)) = Ring.inverse (U (x, y)))
    (b : ℝ × ℝ → HilbertBasis ι ℂ E) (u : ℝ × ℝ → ι → D)
    (eig : ℝ × ℝ → ι → ℝ) (C : ℝ × ℝ → Finset ι)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ (x : ℝ × ℝ) i, H (x.1, x.2) (u x i) = (eig x i : ℂ) • b x i)
    (α β : ℝ × ℝ → ℝ)
    (hαper : ∀ (j : Fin 3), Function.Periodic (fun x : Fin 3 → ℝ => α (x 0, x 1))
      (Pi.single j (2 * Real.pi)))
    (hβper : ∀ (j : Fin 3), Function.Periodic (fun x : Fin 3 → ℝ => β (x 0, x 1))
      (Pi.single j (2 * Real.pi)))
    (hOrder : ∀ x, α x < β x) (x₀ : ℝ × ℝ) (hNonempty : (C x₀).Nonempty)
    (hLocal : ∀ x : ℝ × ℝ,
      let c := wannierGapCircleCenter (α x) (β x)
      let R := wannierGapCircleRadius (α x) (β x)
      ∀ᶠ (y : ℝ × ℝ) in 𝓝 x,
        (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H (y.1, y.2))) ∧
        ∀ i, i ∈ C y ↔ (eig y i : ℂ) ∈ ball c R) :
    ∃ (r : ℕ) (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ (x : ℝ × ℝ), ((x.1 : ℂ), (x.2 : ℂ)) ∈ t ∧
        Q (x.1, x.2) = U (x.1, x.2) * wannierRealOccupiedProjector (b x) (C x) *
          Ring.inverse (U (x.1, x.2))) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := sorry

/-- The planar free inclusion is an injective symmetric compact operator,
with the same resolvent norm bound as the parent free diagonal. -/
theorem wannier_planar_free_inclusion_properties (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    let J := wannierPlanarFreeInclusion k m hm
    IsCompactOperator J ∧ Function.Injective J ∧ J.IsSymmetric ∧ ‖J‖ ≤ m⁻¹ := sorry

/-- At each real momentum, the free diagonal graph fiber plus a bounded
symmetric perturbation has a compact resolvent and a complete eigenbasis.
The domain is parametrized by the reference free resolvent. -/
theorem wannier_planar_fourier_fiber_compact_resolvent_and_eigenbasis
    (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (V : WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients)
    (hV : V.IsSymmetric) (hmV : ‖V‖ < m) :
    let J := wannierPlanarFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (∃ B, B ∘L ((-((m : ℝ) : ℂ)) • J - H) = 1 ∧ ((-((m : ℝ) : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B)) ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WannierPlanarFourierCoefficients))
      (u : ι → WannierPlanarFourierCoefficients) (eig : ι → ℝ),
      (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := sorry

/-- The two-dimensional torus position space. -/
noncomputable abbrev WannierPlanarCellL2 :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- The unitary Fourier transform on the physical two-dimensional torus. -/
noncomputable def wannierPlanarFourierTransform :=
  (UnitAddTorus.mFourierBasis (d := Fin 2)).repr

/-- Multiplication by the real periodic potential in position space. -/
noncomputable def wannierPlanarPotential (V : C(UnitAddTorus (Fin 2), ℝ)) :
    WannierPlanarCellL2 →L[ℂ] WannierPlanarCellL2 :=
  wannierCellMultiplier volume ⟨fun x => (V x : ℂ), Complex.continuous_ofReal.comp V.continuous⟩

/-- Real multiplication is symmetric in the cell Hilbert space. -/
theorem wannier_planar_potential_symmetric (V : C(UnitAddTorus (Fin 2), ℝ)) :
    (wannierPlanarPotential V).IsSymmetric := sorry

set_option maxHeartbeats 1500000 in
/-- The actual potential on the planar Fourier coefficients. -/
noncomputable def wannierPlanarFourierPotential (V : C(UnitAddTorus (Fin 2), ℝ)) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarFourierTransform.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierPlanarPotential V)

/-- Fourier transport preserves the symmetry of the physical potential. -/
theorem wannier_planar_fourier_potential_symmetric (V : C(UnitAddTorus (Fin 2), ℝ)) :
    (wannierPlanarFourierPotential V).IsSymmetric := sorry

/-- Cartesian momentum bounded from the common free graph norm. -/
noncomputable def wannierPlanarGraphMomentum (m : ℝ) (hm : 0 < m) (j : Fin 2) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  wannierFourierDiagonal (fun n => ((2 * Real.pi * (n j : ℝ) /
    (m + wannierPlanarEnergy (0, 0) n) : ℝ) : ℂ))
    (1 + m⁻¹) (by positivity) (WannierPlanarFourier.momentum_weight_bound m hm j)

/-- The periodic Schrödinger polynomial on the common Fourier graph,
in the free resolvent coordinates at zero momentum. -/
noncomputable def wannierPlanarSchrodingerGraph (V : C(UnitAddTorus (Fin 2), ℝ))
    (m : ℝ) (hm : 0 < m) (z : ℂ × ℂ) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  let J := wannierPlanarFreeInclusion (0, 0) m hm
  1 - (m : ℂ) • J + wannierPlanarFourierPotential V ∘L J +
    ((2 * z.1) • wannierPlanarGraphMomentum m hm 0 + z.1^2 • J) +
    ((2 * z.2) • wannierPlanarGraphMomentum m hm 1 + z.2^2 • J)

/-- The planar graph polynomial is entire in both complex momenta. -/
theorem wannier_planar_schrodinger_graph_analytic (V : C(UnitAddTorus (Fin 2), ℝ))
    (m : ℝ) (hm : 0 < m) (z : ℂ × ℂ) :
    AnalyticAt ℂ (wannierPlanarSchrodingerGraph V m hm) z := sorry

/-- Every planar momentum has the same common Fourier graph domain.
The change from zero-momentum graph coordinates to the free-resolvent
coordinates at `k` intertwines both the inclusion and the Hamiltonian. -/
theorem wannier_planar_common_graph_resolvent_coordinates
    (V : C(UnitAddTorus (Fin 2), ℝ)) (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    let E := WannierPlanarFourierCoefficients
    let J₀ := wannierPlanarFreeInclusion (0, 0) m hm
    let Jk := wannierPlanarFreeInclusion k m hm
    let H := wannierPlanarSchrodingerGraph V m hm ((k.1 : ℂ), (k.2 : ℂ))
    let Hk := 1 - (m : ℂ) • Jk + wannierPlanarFourierPotential V ∘L Jk
    ∃ S : E ≃L[ℂ] E, ∀ f : E, J₀ f = Jk (S f) ∧ H f = Hk (S f) := sorry

/-- Half-open representatives of a two-dimensional torus point in the
closed unit square. -/
noncomputable def wannierPlanarCubeRepresentative (t : UnitAddTorus (Fin 2)) :
    Fin 2 → unitInterval :=
  let y := UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t
  fun j => ⟨y.val j, ⟨(y.property j).1.le, by simpa using (y.property j).2⟩⟩

/-- Unit-cell measure on the square obtained from normalized Haar measure. -/
noncomputable def wannierPlanarCubeMeasure : Measure (Fin 2 → unitInterval) :=
  Measure.map wannierPlanarCubeRepresentative volume

/-- Pullback from the square is unitary on the physical torus space. -/
theorem wannier_planar_cube_torus_equiv :
    ∃ T : Lp ℂ 2 wannierPlanarCubeMeasure ≃ₗᵢ[ℂ] WannierPlanarCellL2,
      ∀ f : Lp ℂ 2 wannierPlanarCubeMeasure,
        T f =ᵐ[volume] fun t => f (wannierPlanarCubeRepresentative t) := by
  let X := UnitAddTorus (Fin 2)
  let Y := Fin 2 → unitInterval
  let A := WannierPlanarCellL2
  let B := Lp ℂ 2 wannierPlanarCubeMeasure
  let r := wannierPlanarCubeRepresentative
  let q (x : Y) : X := fun j => (x j : ℝ)
  have hr : Measurable r := by
    apply measurable_pi_lambda
    intro j
    apply Measurable.subtype_mk
    exact (measurable_pi_apply j).comp
      (measurable_subtypeVal.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).measurable)
  have hq : Measurable q := Measurable.of_eval fun j : Fin 2 =>
    AddCircle.measurable_mk'.comp (measurable_subtypeVal.comp (measurable_pi_apply j))
  have hRep : MeasurePreserving r (volume : Measure X) wannierPlanarCubeMeasure := ⟨hr, rfl⟩
  have hComp : q ∘ r = id := by
    funext t
    change (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).symm
      (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ) t) = t
    exact (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).symm_apply_apply t
  have hQ : MeasurePreserving q wannierPlanarCubeMeasure (volume : Measure X) := by
    refine ⟨hq, ?_⟩
    change Measure.map q (Measure.map r (volume : Measure X)) = volume
    rw [Measure.map_map hq hRep.measurable, hComp, Measure.map_id]
  let F : B →ₗᵢ[ℂ] A := Lp.compMeasurePreservingₗᵢ ℂ r hRep
  have hSurj : Function.Surjective F := by
    intro u
    refine ⟨Lp.compMeasurePreserving q hQ u, ?_⟩
    change Lp.compMeasurePreserving r hRep (Lp.compMeasurePreserving q hQ u) = u
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving q hQ u) hRep,
      hRep.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hQ)] with t ht hu
    change Lp.compMeasurePreserving r hRep (Lp.compMeasurePreserving q hQ u) t = u t
    rw [ht]
    change Lp.compMeasurePreserving q hQ u (r t) = u t
    change Lp.compMeasurePreserving q hQ u (r t) = u (q (r t)) at hu
    rw [hu, show q (r t) = t from congrFun hComp t]
  exact ⟨LinearIsometryEquiv.ofSurjective F hSurj, fun f => Lp.coeFn_compMeasurePreserving f hRep⟩

/-- Planar coordinates padded with a constant zero auxiliary coordinate. -/
def wannierPlanarCellCoordinates : Fin 3 → C(Fin 2 → unitInterval, ℝ) :=
  ![⟨fun x => (x 0 : ℝ), continuous_subtype_val.comp (continuous_apply 0)⟩,
    ⟨fun x => (x 1 : ℝ), continuous_subtype_val.comp (continuous_apply 1)⟩, 0]

/-- Entire Bloch phase on the actual two-dimensional position square. -/
noncomputable def wannierPlanarCellPhase (z : ℂ × ℂ) :
    Lp ℂ 2 wannierPlanarCubeMeasure →L[ℂ] Lp ℂ 2 wannierPlanarCubeMeasure :=
  wannierCellBlochPhase wannierPlanarCubeMeasure wannierPlanarCellCoordinates ![z.1, z.2, 0]

/-- The actual planar cell phase is entire. -/
theorem wannier_planar_cell_phase_analytic (z : ℂ × ℂ) :
    AnalyticAt ℂ wannierPlanarCellPhase z :=
  sorry

/-- The planar phase is unitary for real momentum. -/
theorem wannier_planar_cell_phase_unitary (x y : ℝ) :
    star (wannierPlanarCellPhase (x, y)) = Ring.inverse (wannierPlanarCellPhase (x, y)) := sorry

/-- The reciprocal translation multipliers trivialize both actual
planar momentum periods on the position square. -/
theorem wannier_planar_cell_phase_trivializes (z : ℂ × ℂ) :
    wannierPlanarCellPhase (z.1 + 2 * Real.pi, z.2) *
      (wannierCellBlochTranslation wannierPlanarCubeMeasure wannierPlanarCellCoordinates 0).toContinuousLinearMap =
      wannierPlanarCellPhase z ∧
    wannierPlanarCellPhase (z.1, z.2 + 2 * Real.pi) *
      (wannierCellBlochTranslation wannierPlanarCubeMeasure wannierPlanarCellCoordinates 1).toContinuousLinearMap =
      wannierPlanarCellPhase z := sorry

/-- The quadratic lower bound of the Fourier Schrödinger fiber is the
negative norm of the bounded potential, uniformly in the real momentum. -/
theorem wannier_planar_fourier_fiber_uniform_lower_bound
    (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (V : WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients)
    (f : WannierPlanarFourierCoefficients) :
    let J := wannierPlanarFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (-‖V‖ * ‖J f‖^2 ≤ (inner ℂ (J f) (H f)).re) := sorry

/-- The physical planar graph has a symmetric real fiber, a compact
reference resolvent, and a complete lifted eigenbasis with the uniform
lower bound of the real potential. The graph domain is fixed in momentum. -/
theorem wannier_planar_schrodinger_spectral_data
    (V : C(UnitAddTorus (Fin 2), ℝ)) (m : ℝ) (hm : 0 < m)
    (hmV : ‖wannierPlanarFourierPotential V‖ < m) (k : ℝ × ℝ) :
    let E := WannierPlanarFourierCoefficients
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm ((k.1 : ℂ), (k.2 : ℂ))
    Function.Injective J ∧
      (∀ f g : E, inner ℂ (H f) (J g) = inner ℂ (J f) (H g)) ∧
      ∃ B : E →L[ℂ] E, B ∘L ((-(m : ℂ)) • J - H) = 1 ∧
        ((-(m : ℂ)) • J - H) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
        ∃ (b : HilbertBasis ℕ ℂ E) (u : ℕ → E) (eig : ℕ → ℝ),
          (∀ i, J (u i) = b i) ∧ (∀ i, H (u i) = (eig i : ℂ) • b i) ∧
          ∀ i, -‖wannierPlanarFourierPotential V‖ ≤ eig i := sorry

private noncomputable def planarKineticSymbol (z : ℂ × ℂ) (n : Fin 2 → ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * n 0 + z.1)^2 + (2 * (Real.pi : ℂ) * n 1 + z.2)^2

/-- A reciprocal Fourier translation commuting with the periodic potential
lifts to the fixed graph domain and intertwines the shifted complex fibers. -/
theorem wannier_planar_graph_reciprocal_translation
    (V : C(UnitAddTorus (Fin 2), ℝ)) (m : ℝ) (hm : 0 < m) (j : Fin 2)
    (T : WannierPlanarFourierCoefficients ≃L[ℂ] WannierPlanarFourierCoefficients)
    (hT : ∀ f n, T f n = f (n + Pi.single j 1))
    (hW : ∀ f, wannierPlanarFourierPotential V (T f) = T (wannierPlanarFourierPotential V f)) :
    let E := WannierPlanarFourierCoefficients
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm
    let g : ℝ × ℝ := if j = 0 then (2 * Real.pi, 0) else (0, 2 * Real.pi)
    ∃ S : E ≃L[ℂ] E, (∀ f, J (S f) = T (J f)) ∧
      ∀ (z : ℂ × ℂ) f, H (z.1 + g.1, z.2 + g.2) (S f) = T (H z f) := sorry

private noncomputable abbrev PlanarCubeL2 := Lp ℂ 2 wannierPlanarCubeMeasure

/-- The unitary pullback from the square to the planar torus. -/
noncomputable def wannierPlanarCubeToTorus :
    Lp ℂ 2 wannierPlanarCubeMeasure ≃ₗᵢ[ℂ] WannierPlanarCellL2 :=
  Classical.choose wannier_planar_cube_torus_equiv

private noncomputable def planarCubeReciprocal (j : Fin 2) : PlanarCubeL2 ≃L[ℂ] PlanarCubeL2 :=
  wannierCellBlochTranslation wannierPlanarCubeMeasure wannierPlanarCellCoordinates j.castSucc

private noncomputable def planarTorusReciprocal (j : Fin 2) :
    WannierPlanarCellL2 ≃L[ℂ] WannierPlanarCellL2 :=
  wannierPlanarCubeToTorus.symm.toContinuousLinearEquiv.trans
    ((planarCubeReciprocal j).trans wannierPlanarCubeToTorus.toContinuousLinearEquiv)

set_option maxHeartbeats 1500000 in
/-- The actual cell reciprocal multiplier, expressed in planar
Fourier coefficients. -/
noncomputable def wannierPlanarFourierReciprocal (j : Fin 2) :
    WannierPlanarFourierCoefficients ≃L[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarFourierTransform.symm.toContinuousLinearEquiv.trans
    ((planarTorusReciprocal j).trans wannierPlanarFourierTransform.toContinuousLinearEquiv)

/-- The physical reciprocal phase shifts the planar Fourier index. -/
theorem wannier_planar_fourier_reciprocal_apply (j : Fin 2)
    (f : WannierPlanarFourierCoefficients) (n : Fin 2 → ℤ) :
    wannierPlanarFourierReciprocal j f n = f (n + Pi.single j 1) := sorry

/-- The reciprocal phase commutes with the actual periodic potential. -/
theorem wannier_planar_fourier_potential_commutes_reciprocal
    (V : C(UnitAddTorus (Fin 2), ℝ)) (j : Fin 2) (f : WannierPlanarFourierCoefficients) :
    wannierPlanarFourierPotential V (wannierPlanarFourierReciprocal j f) =
      wannierPlanarFourierReciprocal j (wannierPlanarFourierPotential V f) := sorry

set_option maxHeartbeats 1500000 in
/-- The unitary Fourier map from square representatives to planar coefficients. -/
noncomputable def wannierPlanarCubeFourier :
    Lp ℂ 2 wannierPlanarCubeMeasure ≃ₗᵢ[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarCubeToTorus.trans wannierPlanarFourierTransform

/-- The prescribed planar cell phase in the coefficient Hilbert space. -/
noncomputable def wannierPlanarFourierPhase (z : ℂ × ℂ) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarCubeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierPlanarCellPhase z)

/-- All analytic phase and reciprocal graph data for the actual planar
periodic Schrödinger fiber, in the common Fourier domain. -/
theorem wannier_planar_schrodinger_bloch_covariance
    (V : C(UnitAddTorus (Fin 2), ℝ)) (m : ℝ) (hm : 0 < m) :
    let E := WannierPlanarFourierCoefficients
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm
    let U := wannierPlanarFourierPhase
    ∃ (S : Fin 3 → E ≃L[ℂ] E) (T : Fin 3 → E ≃L[ℂ] E),
      (∀ j f, J (S j f) = T j (J f)) ∧
      (∀ (z : Fin 3 → ℂ) j f,
        let y := Function.update z j (z j + 2 * Real.pi)
        H (y 0, y 1) (S j f) = T j (H (z 0, z 1) f)) ∧
      (∀ (z : Fin 3 → ℂ) j,
        let y := Function.update z j (z j + 2 * Real.pi)
        U (y 0, y 1) * (T j).toContinuousLinearMap = U (z 0, z 1)) ∧
      (∀ z, AnalyticAt ℂ U z) ∧ (∀ z, IsUnit (U z)) ∧
      (∀ x y : ℝ, star (U (x, y)) = Ring.inverse (U (x, y))) := sorry

end Coelestis.SolidElectronic
