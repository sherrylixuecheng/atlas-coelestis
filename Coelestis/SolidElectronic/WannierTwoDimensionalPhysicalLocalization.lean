import Coelestis.SolidElectronic.WannierCompositePhysicalLocalization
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

private def physicalAngularDrop (z : Fin 3 → ℂ) : ℂ × ℂ := (z 0, z 1)

private def physicalAngularSlice (p : ℂ × ℂ) : Fin 3 → ℂ := ![p.1, p.2, 0]

private lemma analytic_physicalAngularDrop (z : Fin 3 → ℂ) : AnalyticAt ℂ physicalAngularDrop z :=
  ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z).prod
    ((ContinuousLinearMap.proj (R := ℂ) 1).analyticAt z)

private lemma differentiable_physicalAngularDrop : Differentiable ℂ physicalAngularDrop :=
  fun z => (analytic_physicalAngularDrop z).differentiableAt

private lemma differentiable_physicalAngularSlice : Differentiable ℂ physicalAngularSlice := by
  intro p
  apply differentiableAt_pi.mpr
  intro j
  fin_cases j
  · exact differentiableAt_fst
  · exact differentiableAt_snd
  · exact differentiableAt_const _

private lemma physicalAngularDrop_periodic {E : Type*} (F : ℂ × ℂ → E)
    (hX : ∀ y, Function.Periodic (fun x => F (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => F (x, y)) (2 * Real.pi : ℂ))
    (z : Fin 3 → ℂ) (j : Fin 3) :
    F (physicalAngularDrop (Function.update z j (z j + 2 * Real.pi))) = F (physicalAngularDrop z) := by
  fin_cases j
  · simpa [physicalAngularDrop] using hX (z 1) (z 0)
  · simpa [physicalAngularDrop] using hY (z 0) (z 1)
  · simp [physicalAngularDrop]

private lemma physical_fderiv_ignores_second {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ℝ → Y) (k : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => g p.1) k (0, 1) = 0 := by
  let f (p : ℝ × ℝ) := g p.1
  change fderiv ℝ f k (0, 1) = 0
  by_cases hf : DifferentiableAt ℝ f k
  · let l (t : ℝ) : ℝ × ℝ := (k.1, k.2 + t)
    have hl : HasDerivAt l (0, 1) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) k.1).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add k.2)
    have hd : HasFDerivAt f (fderiv ℝ f k) (l 0) := by
      simpa only [l, add_zero, Prod.eta] using hf.hasFDerivAt
    have he := (hd.comp_hasDerivAt 0 hl).deriv
    change deriv (fun _ : ℝ => g k.1) 0 = fderiv ℝ f k (0, 1) at he
    simpa only [deriv_const] using he.symm
  · simp only [fderiv_zero_of_not_differentiableAt hf, ContinuousLinearMap.zero_apply]

private lemma physical_matrix_flux_ignores_second {ι : Type*} [Fintype ι]
    (G : ℝ → Matrix ι ι ℂ) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (fun p : ℝ × ℝ => G p.1) (1, 0) (0, 1) k) = 0 := by
  have hd (k : ℝ × ℝ) :
      wannierProjectorDerivative (fun p : ℝ × ℝ => G p.1) k (0, 1) = 0 := by
    ext i j
    exact physical_fderiv_ignores_second (fun x => G x i j) k
  simp only [wannierProjectorTraceCurvature, hd, Matrix.mul_zero, Matrix.zero_mul, sub_self,
    Matrix.trace_zero, Complex.zero_im, integral_zero]

private lemma physical_constant_matrix_flux_iff {ι : Type*} [Fintype ι] (P : ℝ × ℝ → Matrix ι ι ℂ) :
    let Q (p : ℝ × (ℝ × ℝ)) := P (p.1, p.2.1)
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 := by
  constructor
  · exact fun h => h.2.1
  · exact fun h => ⟨physical_matrix_flux_ignores_second (fun a => P (0, a)),
      h, physical_matrix_flux_ignores_second (fun a => P (a, 0))⟩

private lemma physical_hilbert_flux_ignores_second {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℝ → E →L[ℂ] E) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierHilbertTraceCurvature (fun p : ℝ × ℝ => F p.1) (1, 0) (0, 1) k) = 0 := by
  have hd (k : ℝ × ℝ) :
      fderiv ℝ (fun p : ℝ × ℝ => F p.1) k ((0, 1) : ℝ × ℝ) = 0 :=
    physical_fderiv_ignores_second F k
  simp only [wannierHilbertTraceCurvature, hd, mul_zero, zero_mul, sub_self,
    wannierOccupiedTrace, ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_comp,
    LinearMap.comp_zero, map_zero, Complex.zero_im, integral_zero]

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
    WannierHilbertTwoFaceFluxZero P ↔ WannierHilbertTwoDimensionalLocalization (r + 1) P s := by
  let P₃ := P ∘ physicalAngularDrop
  let t := physicalAngularDrop ⁻¹' s
  have htReal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ t := hReal (x 0) (x 1)
  have hQ : AnalyticOnNhd ℂ P₃ t := fun z hz =>
    (hHol (physicalAngularDrop z) hz).comp (analytic_physicalAngularDrop z)
  obtain ⟨W, hW, b, hD, hLoc⟩ :=
    wannier_hilbert_two_dimensional_finite_flux_criterion P s hs hReal hHol hX hY hFiber
  letI : FiniteDimensional ℂ W := hW
  have hComp := wannier_hilbert_intrinsic_flux_zero_iff_compressed P₃ t htReal hQ
    (physicalAngularDrop_periodic P hX hY)
    (fun x : Fin 3 → ℝ => ⟨(hFiber (x 0) (x 1)).1, (hFiber (x 0) (x 1)).2.2⟩)
    W b (fun x : Fin 3 → ℝ => hD (x 0) (x 1))
  have hIntrinsic :
      WannierHilbertTwoFaceFluxZero P ↔
        WannierHilbertThreeFaceFluxZero (fun v => P₃ (wannierGappedMomentum v)) := by
    constructor
    · intro h
      unfold WannierHilbertThreeFaceFluxZero
      refine ⟨?_, ?_, ?_⟩
      · simpa [P₃, physicalAngularDrop, wannierGappedMomentum] using
          physical_hilbert_flux_ignores_second (fun q => P (0, ↑(2 * Real.pi * q)))
      · simpa [P₃, physicalAngularDrop, wannierGappedMomentum, WannierHilbertTwoFaceFluxZero] using h
      · simpa [P₃, physicalAngularDrop, wannierGappedMomentum] using
          physical_hilbert_flux_ignores_second (fun q => P (↑(2 * Real.pi * q), 0))
    · intro h
      simpa [P₃, physicalAngularDrop, wannierGappedMomentum, WannierHilbertTwoFaceFluxZero] using h.2.1
  let F (p : ℝ × ℝ) := wannierHilbertCompressedMatrix W b (P (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2)))
  have hComp' : WannierThreeFaceFluxZero
      (fun v => wannierHilbertCompressedMatrix W b (P₃ (wannierGappedMomentum v))) ↔
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature F (1, 0) (0, 1) k) = 0 := by
    simpa [P₃, physicalAngularDrop, wannierGappedMomentum, WannierThreeFaceFluxZero, F] using
      physical_constant_matrix_flux_iff F
  exact hIntrinsic.trans (hComp.trans (hComp'.trans hLoc))

private lemma analytic_physicalAngularSlice (p : ℂ × ℂ) : AnalyticAt ℂ physicalAngularSlice p := by
  apply analyticAt_pi_iff.mpr
  intro j
  fin_cases j
  · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p
  · exact (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p
  · exact analyticAt_const

private lemma slice_unitary_projector {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P U : E →L[ℂ] E) (hP : P * P = P) (hAdj : IsSelfAdjoint P)
    (hU : IsUnit U) (hStar : star U = Ring.inverse U) :
    let Q := U * P * Ring.inverse U
    Q * Q = Q ∧ IsSelfAdjoint Q := by
  let K := Ring.inverse U
  have hUInv : K * U = 1 := Ring.inverse_mul_cancel U hU
  have hKStar : star K = U := by change star (Ring.inverse U) = U; rw [← hStar, star_star]
  constructor
  · change (U * P * K) * (U * P * K) = U * P * K
    calc
      _ = U * P * (K * U) * P * K := by noncomm_ring
      _ = _ := by rw [hUInv, mul_one, mul_assoc U P P, hP]
  · change star (U * P * K) = U * P * K
    simp only [star_mul, hKStar, hAdj.star_eq, hStar, K, mul_assoc]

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
    (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := by
  let Q := P ∘ physicalAngularSlice
  let t := physicalAngularSlice ⁻¹' s
  have ht : IsOpen t := hs.preimage differentiable_physicalAngularSlice.continuous
  have hQ : AnalyticOnNhd ℂ Q t := fun p hp =>
    (hHol (physicalAngularSlice p) hp).comp (analytic_physicalAngularSlice p)
  have hX (y : ℂ) : Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ) := by
    intro x
    have he : physicalAngularSlice (x + 2 * Real.pi, y) =
        Function.update (physicalAngularSlice (x, y)) 0 (x + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [physicalAngularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg P he).trans (hPer _ _)
  have hY (x : ℂ) : Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ) := by
    intro y
    have he : physicalAngularSlice (x, y + 2 * Real.pi) =
        Function.update (physicalAngularSlice (x, y)) 1 (y + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [physicalAngularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg P he).trans (hPer _ _)
  have hSlice (x y : ℝ) : physicalAngularSlice ((x : ℂ), (y : ℂ)) =
      fun j => (![x, y, 0] j : ℂ) := by
    funext j
    fin_cases j <;> simp [physicalAngularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have htReal (x y : ℝ) : ((x : ℂ), (y : ℂ)) ∈ t := by
    change physicalAngularSlice ((x : ℂ), (y : ℂ)) ∈ s
    rw [hSlice]
    exact hReal ![x, y, 0]
  have htFiber (x y : ℝ) : Q (x, y) * Q (x, y) = Q (x, y) ∧ IsSelfAdjoint (Q (x, y)) ∧
      Module.finrank ℂ (Q (x, y)).toLinearMap.range = r + 1 := by
    let good (z : Fin 3 → ℂ) :=
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧ Module.finrank ℂ (P z).toLinearMap.range = r + 1
    change good (physicalAngularSlice ((x : ℂ), (y : ℂ)))
    exact (hSlice x y).symm ▸ (show good (fun j => (![x, y, 0] j : ℂ)) from hFiber ![x, y, 0])
  exact ⟨ht, hQ, hX, hY, wannier_hilbert_two_dimensional_intrinsic_localization Q t ht htReal hQ hX hY htFiber⟩

/-- Restriction of the three-dimensional free resolvent to its zero
transverse mode is exactly the planar free multiplier. -/
noncomputable def wannierPlanarFreeInclusion (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  let I := wannierPlanarFourierZeroExtension.toContinuousLinearMap
  I† ∘L (wannierPeriodicFreeInclusion ![k.1, k.2, 0] m hm ∘L I)

/-- The planar free reference resolvent is compact by restriction of
the three-dimensional compact inverse. -/
theorem wannier_planar_free_inclusion_compact (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    IsCompactOperator (wannierPlanarFreeInclusion k m hm) := by
  let I := wannierPlanarFourierZeroExtension.toContinuousLinearMap
  have hC := (wannier_periodic_free_inclusion_properties ![k.1, k.2, 0] m hm).1
  exact (hC.comp_clm I).clm_comp (I†)

/-- The planar reference resolvent has the two-dimensional kinetic
dispersion, with no contribution from transverse eigenmodes. -/
theorem wannier_planar_free_inclusion_apply (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (f : WannierPlanarFourierCoefficients) (n : Fin 2 → ℤ) :
    wannierPlanarFreeInclusion k m hm f n =
      (((m + ((2 * Real.pi * n 0 + k.1)^2 + (2 * Real.pi * n 1 + k.2)^2))⁻¹ : ℝ) : ℂ) * f n := by
  let I := wannierPlanarFourierZeroExtension.toContinuousLinearMap
  let k₃ : Fin 3 → ℝ := ![k.1, k.2, 0]
  let J := wannierPeriodicFreeInclusion k₃ m hm
  let a (j : Fin 2 → ℤ) : ℂ := (((m + ((2 * Real.pi * j 0 + k.1)^2 +
    (2 * Real.pi * j 1 + k.2)^2))⁻¹ : ℝ) : ℂ)
  have hDiag (u : WannierFiberCoefficients) (v : Fin 3 → ℤ) :
      J u v = (((m + wannierPeriodicFreeEnergy k₃ v)⁻¹ : ℝ) : ℂ) * u v :=
    wannier_fourier_diagonal_apply _ _ _ _ u v
  have hWeight (j : Fin 2 → ℤ) :
      (((m + wannierPeriodicFreeEnergy k₃ (wannierPlanarMode j))⁻¹ : ℝ) : ℂ) = a j := by
    simp [a, k₃, wannierPlanarMode, wannierPeriodicFreeEnergy, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hBound (j : Fin 2 → ℤ) : ‖a j‖ ≤ m⁻¹ := by
    have hd : 0 ≤ (2 * Real.pi * j 0 + k.1)^2 + (2 * Real.pi * j 1 + k.2)^2 := by positivity
    have hp : 0 < m + ((2 * Real.pi * j 0 + k.1)^2 + (2 * Real.pi * j 1 + k.2)^2) := by linarith
    rw [show a j = _ from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_anti₀ hm (by linarith)
  let J₂ := wannierFourierDiagonal a m⁻¹ (inv_nonneg.mpr hm.le) hBound
  have hComp : J (I f) = I (J₂ f) := by
    apply lp.ext
    funext v
    rw [hDiag]
    change _ * WannierPlanarFourier.extendCoefficient f v = WannierPlanarFourier.extendCoefficient (J₂ f) v
    by_cases h : v 2 = 0
    · have he : wannierPlanarMode ![v 0, v 1] = v := by
        funext i
        fin_cases i <;> simp [wannierPlanarMode, h, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two]
      have hw : (((m + wannierPeriodicFreeEnergy k₃ v)⁻¹ : ℝ) : ℂ) = a ![v 0, v 1] := by
        exact (congrArg (fun q => (((m + wannierPeriodicFreeEnergy k₃ q)⁻¹ : ℝ) : ℂ)) he.symm)
          |>.trans (hWeight ![v 0, v 1])
      simp only [WannierPlanarFourier.extendCoefficient, h, if_true, hw, J₂, wannier_fourier_diagonal_apply]
    · simp [WannierPlanarFourier.extendCoefficient, h]
  have hLeft (u : WannierPlanarFourierCoefficients) : (I†) (I u) = u := by
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact wannierPlanarFourierZeroExtension.inner_map_map u z
  change ((I†) (J (I f))) n = _
  rw [hComp, hLeft]
  exact wannier_fourier_diagonal_apply _ _ _ _ f n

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
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierHilbertTwoDimensionalLocalization (r + 1) Q t) := by
  let d (x : Fin 3 → ℝ) : ℝ × ℝ := (x 0, x 1)
  let H₃ := H ∘ physicalAngularDrop
  let U₃ := U ∘ physicalAngularDrop
  have hd : Continuous d := (continuous_apply 0).prodMk (continuous_apply 1)
  have hLoc₃ (x : Fin 3 → ℝ) :
      let c := wannierGapCircleCenter (α (d x)) (β (d x))
      let R := wannierGapCircleRadius (α (d x)) (β (d x))
      ∀ᶠ y in 𝓝 x,
        (∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H₃ (fun i => (y i : ℂ)))) ∧
        ∀ i, i ∈ C (d y) ↔ (eig (d y) i : ℂ) ∈ ball c R :=
    hd.continuousAt (hLocal (d x))
  obtain ⟨r, P, s, hs, hHol, hPer, hReal, hRank, _⟩ :=
    wannier_periodic_window_contours_intrinsic_localization J H₃ U₃ S T
      hInc hCov hTriv (fun z => (hH _).comp (analytic_physicalAngularDrop z))
      (fun z => (hU _).comp (analytic_physicalAngularDrop z))
      (fun z => hUnit _) (fun x => hUnitary (x 0) (x 1))
      (b ∘ d) (u ∘ d) (eig ∘ d) (C ∘ d)
      (fun x i => hJ (d x) i) (fun x i => hEig (d x) i)
      (α ∘ d) (β ∘ d) hαper hβper (fun x => hOrder (d x)) ![x₀.1, x₀.2, 0]
      (by simpa [d] using hNonempty) hLoc₃
  have hFiber (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧ Module.finrank ℂ (P z).toLinearMap.range = r + 1 := by
    let z : Fin 3 → ℂ := fun j => x j
    let W := Submodule.span ℂ (range (fun i : C (d x) => b (d x) i))
    letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hEq : P z = U₃ z * W.starProjection * Ring.inverse (U₃ z) := (hReal x).2
    have hB := slice_unitary_projector W.starProjection (U₃ z)
      W.isIdempotentElem_starProjection (isSelfAdjoint_starProjection W) (hUnit _) (hUnitary (x 0) (x 1))
    exact ⟨by rw [hEq]; exact hB.1, by rw [hEq]; exact hB.2, hRank x⟩
  let Q (p : ℂ × ℂ) := P (physicalAngularSlice p)
  let t := physicalAngularSlice ⁻¹' s
  obtain ⟨ht, hQ, hX, hY, hLoc⟩ :=
    wannier_hilbert_periodic_projection_slice P s hs hHol hPer (fun x => (hReal x).1) hFiber
  refine ⟨r, Q, t, ht, hQ, hX, hY, fun x => ?_, hLoc⟩
  have hS : physicalAngularSlice ((x.1 : ℂ), (x.2 : ℂ)) =
      fun j => (![x.1, x.2, 0] j : ℂ) := by
    funext j
    fin_cases j <;> simp [physicalAngularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have he := hReal ![x.1, x.2, 0]
  exact ⟨by simpa only [t, mem_preimage, hS] using he.1,
    by simpa [Q, hS, U₃, physicalAngularDrop, d, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] using he.2⟩

private lemma planar_free_intertwines (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (f : WannierPlanarFourierCoefficients) :
    wannierPlanarFourierZeroExtension (wannierPlanarFreeInclusion k m hm f) =
      wannierPeriodicFreeInclusion ![k.1, k.2, 0] m hm (wannierPlanarFourierZeroExtension f) := by
  apply lp.ext
  funext n
  have he : wannierPeriodicFreeInclusion ![k.1, k.2, 0] m hm
      (wannierPlanarFourierZeroExtension f) n =
    (((m + wannierPeriodicFreeEnergy ![k.1, k.2, 0] n)⁻¹ : ℝ) : ℂ) *
      WannierPlanarFourier.extendCoefficient f n := rfl
  change WannierPlanarFourier.extendCoefficient (wannierPlanarFreeInclusion k m hm f) n = _
  rw [he]
  by_cases h : n 2 = 0
  · simp only [WannierPlanarFourier.extendCoefficient, h, if_true, wannier_planar_free_inclusion_apply]
    have hE : wannierPeriodicFreeEnergy ![k.1, k.2, 0] n =
        (2 * Real.pi * (n 0 : ℝ) + k.1)^2 + (2 * Real.pi * (n 1 : ℝ) + k.2)^2 := by
      simp [wannierPeriodicFreeEnergy, Fin.sum_univ_three, h, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
    simpa only [hE, Matrix.cons_val_zero, Matrix.cons_val_one]
  · simp [WannierPlanarFourier.extendCoefficient, h]

/-- The planar free inclusion is an injective symmetric compact operator,
with the same resolvent norm bound as the parent free diagonal. -/
theorem wannier_planar_free_inclusion_properties (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :
    let J := wannierPlanarFreeInclusion k m hm
    IsCompactOperator J ∧ Function.Injective J ∧ J.IsSymmetric ∧ ‖J‖ ≤ m⁻¹ := by
  let J := wannierPlanarFreeInclusion k m hm
  let J₃ := wannierPeriodicFreeInclusion ![k.1, k.2, 0] m hm
  let I := wannierPlanarFourierZeroExtension
  obtain ⟨_, hInj, hSym, hNorm⟩ := wannier_periodic_free_inclusion_properties ![k.1, k.2, 0] m hm
  have hInt (f : WannierPlanarFourierCoefficients) : I (J f) = J₃ (I f) :=
    planar_free_intertwines k m hm f
  refine ⟨wannier_planar_free_inclusion_compact k m hm, ?_, ?_, ?_⟩
  · intro f g he
    apply I.injective
    apply hInj
    rw [← hInt f, ← hInt g, he]
  · intro f g
    change inner ℂ (J f) g = inner ℂ f (J g)
    rw [← I.inner_map_map (J f) g, ← I.inner_map_map f (J g), hInt, hInt]
    exact hSym (I f) (I g)
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
    intro f
    calc
      _ = ‖I (J f)‖ := (I.norm_map _).symm
      _ = ‖J₃ (I f)‖ := by rw [hInt]
      _ ≤ ‖J₃‖ * ‖I f‖ := J₃.le_opNorm _
      _ ≤ _ := by rw [I.norm_map]; exact mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)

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
      (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  let E := WannierPlanarFourierCoefficients
  let J := wannierPlanarFreeInclusion k m hm
  let H := 1 - (m : ℂ) • J + V ∘L J
  obtain ⟨hC, hInj, hSym, hNorm⟩ := wannier_planar_free_inclusion_properties k m hm
  have hSmall : ‖V‖ * ‖J ∘L (-(1 : E →L[ℂ] E))‖ < 1 := by
    have hS : J ∘L (-(1 : E →L[ℂ] E)) = -J := by ext x; simp
    rw [hS, norm_neg]
    exact (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)).trans_lt
      (by simpa [div_eq_mul_inv] using (div_lt_one hm).mpr hmV)
  have hNeg : (-(1 : E →L[ℂ] E)) ∘L (-(1 : E →L[ℂ] E)) = 1 := by
    ext x
    simp
  have hC' : IsCompactOperator (J ∘L (-(1 : E →L[ℂ] E))) := hC.comp_clm _
  obtain ⟨B, hL, hR, hCompact⟩ := wannier_graph_compact_resolvent_bounded_perturbation
    J (-(1 : E →L[ℂ] E)) (-(1 : E →L[ℂ] E)) V hNeg hNeg hC' hSmall
  have hG : ((-m : ℂ) • J - H) = -(1 : E →L[ℂ] E) - V ∘L J := by
    dsimp only [H]
    have hNegSmul : ((-m : ℂ) • J) = -((m : ℂ) • J) := by
      simpa only [Complex.ofReal_neg] using (neg_smul (m : ℂ) J)
    rw [hNegSmul]
    abel
  have hL' : B ∘L ((-m : ℂ) • J - H) = 1 := by rw [hG]; exact hL
  have hR' : ((-m : ℂ) • J - H) ∘L B = 1 := by rw [hG]; exact hR
  have hHSym (u v : E) : inner ℂ (H u) (J v) = inner ℂ (J u) (H v) := by
    change inner ℂ (u - (m : ℂ) • J u + V (J u)) (J v) =
      inner ℂ (J u) (v - (m : ℂ) • J v + V (J v))
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hJu : inner ℂ (J u) v = inner ℂ u (J v) := hSym u v
    have hVu : inner ℂ (V (J u)) (J v) = inner ℂ (J u) (V (J v)) := hV (J u) (J v)
    rw [hJu, hVu]
  exact ⟨⟨B, hL', hR', hCompact⟩,
    wannier_compact_graph_resolvent_real_eigenbasis J H hInj hHSym (-m) B
      (by simpa only [Complex.ofReal_neg] using hL') (by simpa only [Complex.ofReal_neg] using hR') hCompact⟩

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

private lemma planarPotential_ae (V : C(UnitAddTorus (Fin 2), ℝ)) (u : WannierPlanarCellL2) :
    wannierPlanarPotential V u =ᵐ[volume] fun x => (V x : ℂ) * u x := by
  let a : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun x => (V x : ℂ), Complex.continuous_ofReal.comp V.continuous⟩
  have hMem : MemLp (fun x => a x * u x) 2 volume :=
    (Lp.memLp u).of_le_mul
      (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))
  exact MemLp.coeFn_toLp hMem

/-- Real multiplication is symmetric in the cell Hilbert space. -/
theorem wannier_planar_potential_symmetric (V : C(UnitAddTorus (Fin 2), ℝ)) :
    (wannierPlanarPotential V).IsSymmetric := by
  let W := wannierPlanarPotential V
  intro f g
  change inner ℂ (W f) g = inner ℂ f (W g)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planarPotential_ae V f, planarPotential_ae V g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

set_option maxHeartbeats 1500000 in
/-- The actual potential on the planar Fourier coefficients. -/
noncomputable def wannierPlanarFourierPotential (V : C(UnitAddTorus (Fin 2), ℝ)) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarFourierTransform.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierPlanarPotential V)

/-- Fourier transport preserves the symmetry of the physical potential. -/
theorem wannier_planar_fourier_potential_symmetric (V : C(UnitAddTorus (Fin 2), ℝ)) :
    (wannierPlanarFourierPotential V).IsSymmetric := by
  let T := wannierPlanarFourierTransform
  intro f g
  change inner ℂ (T (wannierPlanarPotential V (T.symm f))) g =
    inner ℂ f (T (wannierPlanarPotential V (T.symm g)))
  calc
    _ = inner ℂ (wannierPlanarPotential V (T.symm f)) (T.symm g) := by
      simpa only [T.apply_symm_apply] using T.inner_map_map (wannierPlanarPotential V (T.symm f)) (T.symm g)
    _ = inner ℂ (T.symm f) (wannierPlanarPotential V (T.symm g)) :=
      wannier_planar_potential_symmetric V (T.symm f) (T.symm g)
    _ = _ := by
      simpa only [T.apply_symm_apply] using
        (T.inner_map_map (T.symm f) (wannierPlanarPotential V (T.symm g))).symm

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
    AnalyticAt ℂ (wannierPlanarSchrodingerGraph V m hm) z := by
  have hX := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z
  have hY := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z
  unfold wannierPlanarSchrodingerGraph
  exact (analyticAt_const.add
    (((analyticAt_const.mul hX).smul analyticAt_const).add ((hX.pow 2).smul analyticAt_const))).add
    (((analyticAt_const.mul hY).smul analyticAt_const).add ((hY.pow 2).smul analyticAt_const))

private lemma planar_energy_compare (k : ℝ × ℝ) (n : Fin 2 → ℤ) :
    wannierPlanarEnergy k n ≤ 2 * wannierPlanarEnergy (0, 0) n + 2 * (k.1^2 + k.2^2) ∧
    wannierPlanarEnergy (0, 0) n ≤ 2 * wannierPlanarEnergy k n + 2 * (k.1^2 + k.2^2) := by
  unfold wannierPlanarEnergy
  simp only [add_zero]
  constructor
  · nlinarith [sq_nonneg (2 * Real.pi * (n 0 : ℝ) - k.1), sq_nonneg (2 * Real.pi * (n 1 : ℝ) - k.2)]
  · nlinarith [sq_nonneg (2 * Real.pi * (n 0 : ℝ) + 2*k.1), sq_nonneg (2 * Real.pi * (n 1 : ℝ) + 2*k.2)]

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
    ∃ S : E ≃L[ℂ] E, ∀ f : E, J₀ f = Jk (S f) ∧ H f = Hk (S f) := by
  let E := WannierPlanarFourierCoefficients
  let d₀ (n : Fin 2 → ℤ) := m + wannierPlanarEnergy (0, 0) n
  let dk (n : Fin 2 → ℤ) := m + wannierPlanarEnergy k n
  let K := 2 * (k.1^2 + k.2^2)
  let C := 2 + K / m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h₀ (n : Fin 2 → ℤ) : m ≤ d₀ n := le_add_of_nonneg_right (WannierPlanarFourier.energy_nonneg _ _)
  have hk (n : Fin 2 → ℤ) : m ≤ dk n := le_add_of_nonneg_right (WannierPlanarFourier.energy_nonneg _ _)
  have h0 (n : Fin 2 → ℤ) : d₀ n ≠ 0 := (hm.trans_le (h₀ n)).ne'
  have hkn (n : Fin 2 → ℤ) : dk n ≠ 0 := (hm.trans_le (hk n)).ne'
  have bound (a b : ℝ) (ha : m ≤ a) (hb : m ≤ b) (hab : a ≤ 2*b + K) :
      ‖((a / b : ℝ) : ℂ)‖ ≤ C := by
    have hb' := hm.trans_le hb
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hm.trans_le ha).le hb'.le)]
    apply (div_le_iff₀ hb').mpr
    have hKm : K ≤ K / m * b := by
      calc
        _ = K / m * m := (div_mul_cancel₀ K hm.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (div_nonneg hK hm.le)
    dsimp [C]
    nlinarith
  let a (n : Fin 2 → ℤ) : ℂ := ((dk n / d₀ n : ℝ) : ℂ)
  let b (n : Fin 2 → ℤ) : ℂ := ((d₀ n / dk n : ℝ) : ℂ)
  have ha (n : Fin 2 → ℤ) : ‖a n‖ ≤ C := by
    apply bound _ _ (hk n) (h₀ n)
    have he := (planar_energy_compare k n).1
    dsimp [dk, d₀, K]
    linarith
  have hb (n : Fin 2 → ℤ) : ‖b n‖ ≤ C := by
    apply bound _ _ (h₀ n) (hk n)
    have he := (planar_energy_compare k n).2
    dsimp [dk, d₀, K]
    linarith
  let A := wannierFourierDiagonal a C hC ha
  let B := wannierFourierDiagonal b C hC hb
  have hAB (n : Fin 2 → ℤ) : a n * b n = 1 := by
    dsimp [a, b]
    push_cast
    have h₁ : (d₀ n : ℂ) ≠ 0 := by exact_mod_cast h0 n
    have h₂ : (dk n : ℂ) ≠ 0 := by exact_mod_cast hkn n
    field_simp
  let S : E ≃L[ℂ] E :=
    { toFun := A
      invFun := B
      map_add' := map_add A
      map_smul' := map_smul A
      left_inv := by
        intro f
        apply lp.ext
        funext n
        change b n * (a n * f n) = f n
        rw [← mul_assoc, mul_comm (b n) (a n), hAB, one_mul]
      right_inv := by
        intro f
        apply lp.ext
        funext n
        simp only [A, B, wannier_fourier_diagonal_apply, ← mul_assoc, hAB, one_mul]
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  let J₀ := wannierPlanarFreeInclusion (0, 0) m hm
  let Jk := wannierPlanarFreeInclusion k m hm
  refine ⟨S, fun f => ?_⟩
  have hJ : J₀ f = Jk (S f) := by
    apply lp.ext
    funext n
    simp only [J₀, Jk, wannier_planar_free_inclusion_apply]
    change (↑((d₀ n)⁻¹) : ℂ) * f n = (↑((dk n)⁻¹) : ℂ) * A f n
    rw [show A f n = a n * f n from wannier_fourier_diagonal_apply _ _ _ _ f n]
    dsimp [a]
    push_cast
    have h₁ : (d₀ n : ℂ) ≠ 0 := by exact_mod_cast h0 n
    have h₂ : (dk n : ℂ) ≠ 0 := by exact_mod_cast hkn n
    field_simp
  refine ⟨hJ, ?_⟩
  apply lp.ext
  funext n
  simp only [wannierPlanarSchrodingerGraph, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change _ = A f n - (m : ℂ) * Jk (S f) n + _
  rw [← hJ]
  let p (j : Fin 2) : ℝ := 2 * Real.pi * (n j : ℝ)
  have hAt : A f n = ((dk n / d₀ n : ℝ) : ℂ) * f n := rfl
  have hAtZero : wannierPlanarFreeInclusion (0, 0) m hm f n = (((d₀ n)⁻¹ : ℝ) : ℂ) * f n :=
    wannier_planar_free_inclusion_apply (0, 0) m hm f n
  have hAtMoment (j : Fin 2) :
      wannierPlanarGraphMomentum m hm j f n = ((p j / d₀ n : ℝ) : ℂ) * f n := rfl
  have hPoly : (dk n : ℂ) = (d₀ n : ℂ) +
      2 * (k.1 : ℂ) * (p 0 : ℂ) + (k.1 : ℂ)^2 +
      2 * (k.2 : ℂ) * (p 1 : ℂ) + (k.2 : ℂ)^2 := by
    dsimp only [d₀, dk, wannierPlanarEnergy, p]
    push_cast
    ring
  have h₁ : (d₀ n : ℂ) ≠ 0 := by exact_mod_cast h0 n
  simp only [J₀, hAt, hAtZero, hAtMoment, Complex.ofReal_inv, Complex.ofReal_div, hPoly]
  field_simp [h₁] <;> ring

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
  (wannier_cell_bloch_phase_analytic wannierPlanarCubeMeasure wannierPlanarCellCoordinates _).comp
    (analytic_physicalAngularSlice z)

/-- The planar phase is unitary for real momentum. -/
theorem wannier_planar_cell_phase_unitary (x y : ℝ) :
    star (wannierPlanarCellPhase (x, y)) = Ring.inverse (wannierPlanarCellPhase (x, y)) := by
  have he : (![↑x, ↑y, 0] : Fin 3 → ℂ) = fun j => (![x, y, 0] j : ℂ) := by
    funext j
    fin_cases j <;> simp
  unfold wannierPlanarCellPhase
  rw [he]
  exact wannier_cell_bloch_phase_unitary wannierPlanarCubeMeasure wannierPlanarCellCoordinates ![x, y, 0]

/-- The reciprocal translation multipliers trivialize both actual
planar momentum periods on the position square. -/
theorem wannier_planar_cell_phase_trivializes (z : ℂ × ℂ) :
    wannierPlanarCellPhase (z.1 + 2 * Real.pi, z.2) *
      (wannierCellBlochTranslation wannierPlanarCubeMeasure wannierPlanarCellCoordinates 0).toContinuousLinearMap =
      wannierPlanarCellPhase z ∧
    wannierPlanarCellPhase (z.1, z.2 + 2 * Real.pi) *
      (wannierCellBlochTranslation wannierPlanarCubeMeasure wannierPlanarCellCoordinates 1).toContinuousLinearMap =
      wannierPlanarCellPhase z := by
  constructor
  · have he : (![z.1 + 2 * Real.pi, z.2, 0] : Fin 3 → ℂ) =
        Function.update (![z.1, z.2, 0] : Fin 3 → ℂ) 0 (z.1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp
    unfold wannierPlanarCellPhase
    rw [he]
    exact wannier_cell_bloch_phase_trivializes wannierPlanarCubeMeasure wannierPlanarCellCoordinates _ 0
  · have he : (![z.1, z.2 + 2 * Real.pi, 0] : Fin 3 → ℂ) =
        Function.update (![z.1, z.2, 0] : Fin 3 → ℂ) 1 (z.2 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp
    unfold wannierPlanarCellPhase
    rw [he]
    exact wannier_cell_bloch_phase_trivializes wannierPlanarCubeMeasure wannierPlanarCellCoordinates _ 1

/-- The quadratic lower bound of the Fourier Schrödinger fiber is the
negative norm of the bounded potential, uniformly in the real momentum. -/
theorem wannier_planar_fourier_fiber_uniform_lower_bound
    (k : ℝ × ℝ) (m : ℝ) (hm : 0 < m)
    (V : WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients)
    (f : WannierPlanarFourierCoefficients) :
    let J := wannierPlanarFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (-‖V‖ * ‖J f‖^2 ≤ (inner ℂ (J f) (H f)).re) := by
  let J := wannierPlanarFreeInclusion k m hm
  let x := J f
  let g := f - (m : ℂ) • x
  have hFree : 0 ≤ (inner ℂ x g).re := by
    rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner x g)]
    apply tsum_nonneg
    intro n
    let d := wannierPlanarEnergy k n
    let a := (m + d)⁻¹
    have hd : 0 ≤ d := WannierPlanarFourier.energy_nonneg k n
    have hmD : 0 < m + d := by linarith
    have ha : 0 ≤ a := (inv_pos.mpr hmD).le
    have hma : m * a ≤ 1 := by
      calc
        _ ≤ (m + d) * a := mul_le_mul_of_nonneg_right (by linarith) ha
        _ = 1 := mul_inv_cancel₀ hmD.ne'
    have hX : x n = (a : ℂ) • f n := by
      exact wannier_planar_free_inclusion_apply k m hm f n
    have hG : g n = ((1 - m * a : ℝ) : ℂ) • f n := by
      change f n - (m : ℂ) * x n = _
      rw [hX, smul_eq_mul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    rw [hX, hG, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((a : ℂ) * (((1 - m * a : ℝ) : ℂ) * (‖f n‖ : ℂ)^2)).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have hPot : -‖V‖ * ‖x‖^2 ≤ (inner ℂ x (V x)).re := by
    have hn : ‖inner ℂ x (V x)‖ ≤ ‖V‖ * ‖x‖^2 := by
      calc
        _ ≤ ‖x‖ * ‖V x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖V‖ * ‖x‖) := mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg _)
        _ = _ := by ring
    have hr := (abs_le.mp (Complex.abs_re_le_norm (inner ℂ x (V x)))).1
    linarith
  change -‖V‖ * ‖x‖^2 ≤ (inner ℂ x (g + V x)).re
  rw [inner_add_right, Complex.add_re]
  linarith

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
          ∀ i, -‖wannierPlanarFourierPotential V‖ ≤ eig i := by
  let E := WannierPlanarFourierCoefficients
  let W := wannierPlanarFourierPotential V
  let J := wannierPlanarFreeInclusion (0, 0) m hm
  let Jk := wannierPlanarFreeInclusion k m hm
  let H := wannierPlanarSchrodingerGraph V m hm ((k.1 : ℂ), (k.2 : ℂ))
  let Hk := 1 - (m : ℂ) • Jk + W ∘L Jk
  obtain ⟨S, hS⟩ := wannier_planar_common_graph_resolvent_coordinates V k m hm
  have hW : W.IsSymmetric := wannier_planar_fourier_potential_symmetric V
  have hJk := (wannier_planar_free_inclusion_properties k m hm).2.2.1
  have hHSym (f g : E) : inner ℂ (Hk f) (Jk g) = inner ℂ (Jk f) (Hk g) := by
    change inner ℂ (f - (m : ℂ) • Jk f + W (Jk f)) (Jk g) =
      inner ℂ (Jk f) (g - (m : ℂ) • Jk g + W (Jk g))
    have hJinner : inner ℂ f (Jk g) = inner ℂ (Jk f) g := (hJk f g).symm
    have hWinner : inner ℂ (W (Jk f)) (Jk g) = inner ℂ (Jk f) (W (Jk g)) :=
      hW (Jk f) (Jk g)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hJinner, hWinner]
  refine ⟨(wannier_planar_free_inclusion_properties (0, 0) m hm).2.1, ?_, ?_⟩
  · intro f g
    rw [(hS f).2, (hS g).1, (hS f).1, (hS g).2]
    exact hHSym (S f) (S g)
  obtain ⟨⟨Bk, hLk, hRk, hCk⟩, ι, bk, uk, eigk, hJbk, hEbk⟩ :=
    wannier_planar_fourier_fiber_compact_resolvent_and_eigenbasis k m hm W hW hmV
  have hLow (i : ι) : -‖W‖ ≤ eigk i := by
    have he := wannier_planar_fourier_fiber_uniform_lower_bound k m hm W (uk i)
    change -‖W‖ * ‖Jk (uk i)‖^2 ≤ (inner ℂ (Jk (uk i)) (Hk (uk i))).re at he
    rw [hJbk, hEbk, inner_smul_right, inner_self_eq_norm_sq_to_K, bk.orthonormal.norm_eq_one] at he
    simpa using he
  obtain ⟨⟨B, hL, hR, hC⟩, b, u, hLift, hEig⟩ :=
    wannier_graph_spectral_data_transport J H Jk Hk S (LinearIsometryEquiv.refl ℂ E)
      (fun f => (hS f).1) (fun f => (hS f).2) (-(m : ℂ)) Bk hLk hRk hCk bk uk eigk hJbk hEbk
  let bInfinite : HilbertBasis (Fin 2 → ℤ) ℂ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ E)
  letI : Infinite (Fin 2 → ℤ) := Infinite.of_surjective (fun n : Fin 2 → ℤ => n 0)
    (fun n => ⟨fun _ => n, rfl⟩)
  obtain ⟨b', u', e', hJ', hE', hLo', _⟩ := wannier_graph_eigenbasis_reindex_nat J H (-(m : ℂ))
    B hL hC bInfinite b u eigk hLift hEig (-‖W‖) hLow
  exact ⟨B, hL, hR, hC, b', u', e', hJ', hE', hLo'⟩

private noncomputable def planarKineticSymbol (z : ℂ × ℂ) (n : Fin 2 → ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * n 0 + z.1)^2 + (2 * (Real.pi : ℂ) * n 1 + z.2)^2

private lemma planar_graph_apply (V : C(UnitAddTorus (Fin 2), ℝ))
    (m : ℝ) (hm : 0 < m) (z : ℂ × ℂ) (f : WannierPlanarFourierCoefficients) (n : Fin 2 → ℤ) :
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    wannierPlanarSchrodingerGraph V m hm z f n =
      planarKineticSymbol z n * J f n + (wannierPlanarFourierPotential V (J f)) n := by
  have hd : (m + wannierPlanarEnergy (0, 0) n) ≠ 0 :=
    (hm.trans_le (le_add_of_nonneg_right (WannierPlanarFourier.energy_nonneg _ _))).ne'
  have hd' : (m : ℂ) + (wannierPlanarEnergy (0, 0) n : ℂ) ≠ 0 := by exact_mod_cast hd
  have hEnergyDef :
      (2 * Real.pi * (n 0 : ℝ) + 0)^2 + (2 * Real.pi * (n 1 : ℝ) + 0)^2 =
        wannierPlanarEnergy (0, 0) n := rfl
  have hEnergyCast : (wannierPlanarEnergy (0, 0) n : ℂ) =
      (2 * (Real.pi : ℂ) * n 0)^2 + (2 * (Real.pi : ℂ) * n 1)^2 := by
    simp [wannierPlanarEnergy]
  simp only [wannierPlanarSchrodingerGraph, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wannierPlanarGraphMomentum,
    wannier_fourier_diagonal_apply, wannier_planar_free_inclusion_apply]
  unfold planarKineticSymbol
  simp only [hEnergyDef, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  field_simp [hd']
  rw [hEnergyCast]
  ring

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
      ∀ (z : ℂ × ℂ) f, H (z.1 + g.1, z.2 + g.2) (S f) = T (H z f) := by
  let g : ℝ × ℝ := if j = 0 then (2 * Real.pi, 0) else (0, 2 * Real.pi)
  let J := wannierPlanarFreeInclusion (0, 0) m hm
  let H := wannierPlanarSchrodingerGraph V m hm
  obtain ⟨R, hR⟩ := wannier_planar_common_graph_resolvent_coordinates V g m hm
  let S := T.trans R.symm
  have hE (n : Fin 2 → ℤ) : wannierPlanarEnergy g n = wannierPlanarEnergy (0, 0) (n + Pi.single j 1) := by
    fin_cases j <;> simp [g, wannierPlanarEnergy, Pi.add_apply] <;> ring
  have hJ (f : WannierPlanarFourierCoefficients) : J (S f) = T (J f) := by
    have he := (hR (S f)).1
    have hRS : R (S f) = T f := R.apply_symm_apply (T f)
    rw [hRS] at he
    change J (S f) = _ at he
    rw [he]
    apply lp.ext
    funext n
    rw [wannier_planar_free_inclusion_apply, hT, hT]
    rw [show J f (n + Pi.single j 1) =
      wannierPlanarFreeInclusion (0, 0) m hm f (n + Pi.single j 1) from rfl,
      wannier_planar_free_inclusion_apply]
    exact congrArg (fun x : ℝ => (((m + x)⁻¹ : ℝ) : ℂ) * f (n + Pi.single j 1)) (hE n)
  refine ⟨S, hJ, ?_⟩
  intro z f
  apply lp.ext
  funext n
  rw [show H (z.1 + g.1, z.2 + g.2) (S f) n = _ from planar_graph_apply V m hm _ _ _,
    hJ, hW, hT, hT, hT]
  rw [show H z f (n + Pi.single j 1) = _ from planar_graph_apply V m hm _ _ _]
  have hE' : planarKineticSymbol (z.1 + g.1, z.2 + g.2) n =
      planarKineticSymbol z (n + Pi.single j 1) := by
    fin_cases j <;> simp [g, planarKineticSymbol, Pi.add_apply] <;> ring
  rw [hE']

private noncomputable abbrev PlanarCubeL2 := Lp ℂ 2 wannierPlanarCubeMeasure

/-- The unitary pullback from the square to the planar torus. -/
noncomputable def wannierPlanarCubeToTorus :
    Lp ℂ 2 wannierPlanarCubeMeasure ≃ₗᵢ[ℂ] WannierPlanarCellL2 :=
  Classical.choose wannier_planar_cube_torus_equiv

private lemma planarCubeToTorus_ae (f : PlanarCubeL2) :
    wannierPlanarCubeToTorus f =ᵐ[volume] fun t => f (wannierPlanarCubeRepresentative t) :=
  Classical.choose_spec wannier_planar_cube_torus_equiv f

private noncomputable def planarCubeReciprocal (j : Fin 2) : PlanarCubeL2 ≃L[ℂ] PlanarCubeL2 :=
  wannierCellBlochTranslation wannierPlanarCubeMeasure wannierPlanarCellCoordinates j.castSucc

private lemma planarCubeReciprocal_ae (j : Fin 2) (f : PlanarCubeL2) :
    planarCubeReciprocal j f =ᵐ[wannierPlanarCubeMeasure] fun x =>
      Complex.exp (-(2 * (Real.pi : ℂ)) * I * (x j : ℝ)) * f x := by
  have he := wannier_cell_bloch_phase_ae wannierPlanarCubeMeasure wannierPlanarCellCoordinates
    (-Pi.single j.castSucc (2 * (Real.pi : ℂ))) f
  filter_upwards [he] with x hx
  change wannierCellBlochPhase wannierPlanarCubeMeasure wannierPlanarCellCoordinates
    (-Pi.single j.castSucc (2 * (Real.pi : ℂ))) f x = _
  rw [hx]
  congr 2
  rw [Finset.sum_eq_single j.castSucc]
  · fin_cases j <;> simp [wannierPlanarCellCoordinates, mul_assoc] <;> ring
  · intro q _ hq
    simp [Pi.single_eq_of_ne hq]
  · simp

private noncomputable def planarTorusReciprocal (j : Fin 2) :
    WannierPlanarCellL2 ≃L[ℂ] WannierPlanarCellL2 :=
  wannierPlanarCubeToTorus.symm.toContinuousLinearEquiv.trans
    ((planarCubeReciprocal j).trans wannierPlanarCubeToTorus.toContinuousLinearEquiv)

private lemma planar_reciprocal_character (j : Fin 2) (x : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier (-Pi.single j 1) x =
      Complex.exp (-(2 * (Real.pi : ℂ)) * I * (wannierPlanarCubeRepresentative x j : ℝ)) := by
  let q (y : Fin 2 → unitInterval) : UnitAddTorus (Fin 2) := fun i => (y i : ℝ)
  have hq : q (wannierPlanarCubeRepresentative x) = x :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).symm_apply_apply x
  nth_rw 1 [← hq]
  -- Evaluate the monomial before simplifying the chosen representative.
  change UnitAddTorus.mFourier (-Pi.single j 1) (q (wannierPlanarCubeRepresentative x)) =
    Complex.exp (-(2 * (Real.pi : ℂ)) * I * (wannierPlanarCubeRepresentative x j : ℝ))
  unfold UnitAddTorus.mFourier
  simp only [ContinuousMap.coe_mk, Fin.prod_univ_two]
  have hIndex (k : Fin 2) : (-Pi.single j 1 : Fin 2 → ℤ) k =
      if k = j then -1 else 0 := by
    change -(Pi.single j (1 : ℤ) : Fin 2 → ℤ) k = _
    by_cases hk : k = j
    · subst k
      rw [Pi.single_eq_same, if_pos rfl]
    · rw [Pi.single_eq_of_ne hk, neg_zero, if_neg hk]
  change AddCircle.fourier ((-Pi.single j 1 : Fin 2 → ℤ) 0)
      (q (wannierPlanarCubeRepresentative x) 0) *
    AddCircle.fourier ((-Pi.single j 1 : Fin 2 → ℤ) 1)
      (q (wannierPlanarCubeRepresentative x) 1) = _
  rw [hIndex 0, hIndex 1]
  have hj : j = 0 ∨ j = 1 := by
    have hval : j.val = 0 ∨ j.val = 1 := by omega
    rcases hval with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hj with rfl | rfl
  · rw [if_pos (show (0 : Fin 2) = 0 from rfl), if_neg (show (1 : Fin 2) ≠ 0 by decide),
      AddCircle.fourier_zero, mul_one]
    change AddCircle.fourier (-1) ((wannierPlanarCubeRepresentative x 0 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast <;> ring
  · rw [if_neg (show (0 : Fin 2) ≠ 1 by decide), if_pos (show (1 : Fin 2) = 1 from rfl),
      AddCircle.fourier_zero, one_mul]
    change AddCircle.fourier (-1) ((wannierPlanarCubeRepresentative x 1 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast <;> ring

private lemma planarTorusReciprocal_ae (j : Fin 2) (u : WannierPlanarCellL2) :
    planarTorusReciprocal j u =ᵐ[volume]
      fun x => UnitAddTorus.mFourier (-Pi.single j 1) x * u x := by
  let f := wannierPlanarCubeToTorus.symm u
  have hRep : MeasurePreserving wannierPlanarCubeRepresentative volume wannierPlanarCubeMeasure := by
    refine ⟨?_, rfl⟩
    apply measurable_pi_lambda
    intro i
    apply Measurable.subtype_mk
    exact (measurable_pi_apply i).comp
      (measurable_subtypeVal.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin 2 → ℝ)).measurable)
  filter_upwards [planarCubeToTorus_ae (planarCubeReciprocal j f), planarCubeToTorus_ae f,
    hRep.quasiMeasurePreserving.ae_eq_comp (planarCubeReciprocal_ae j f)] with x h₁ h₂ h₃
  change wannierPlanarCubeToTorus (planarCubeReciprocal j f) x = _
  have hu : wannierPlanarCubeToTorus f = u := wannierPlanarCubeToTorus.apply_symm_apply u
  rw [hu] at h₂
  change planarCubeReciprocal j f (wannierPlanarCubeRepresentative x) =
    Complex.exp (-(2 * (Real.pi : ℂ)) * I * (wannierPlanarCubeRepresentative x j : ℝ)) *
      f (wannierPlanarCubeRepresentative x) at h₃
  rw [h₁, h₃, ← h₂, planar_reciprocal_character]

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
    wannierPlanarFourierReciprocal j f n = f (n + Pi.single j 1) := by
  let u := wannierPlanarFourierTransform.symm f
  have hu : wannierPlanarFourierTransform u = f := wannierPlanarFourierTransform.apply_symm_apply f
  change wannierPlanarFourierTransform (planarTorusReciprocal j u) n = _
  rw [← hu]
  change (UnitAddTorus.mFourierBasis (d := Fin 2)).repr (planarTorusReciprocal j u) n =
    (UnitAddTorus.mFourierBasis (d := Fin 2)).repr u (n + Pi.single j 1)
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [planarTorusReciprocal_ae j u] with x hx
  change UnitAddTorus.mFourier (-n) x * planarTorusReciprocal j u x = _
  rw [hx, ← mul_assoc, ← UnitAddTorus.mFourier_add, ← neg_add] <;> rfl

/-- The reciprocal phase commutes with the actual periodic potential. -/
theorem wannier_planar_fourier_potential_commutes_reciprocal
    (V : C(UnitAddTorus (Fin 2), ℝ)) (j : Fin 2) (f : WannierPlanarFourierCoefficients) :
    wannierPlanarFourierPotential V (wannierPlanarFourierReciprocal j f) =
      wannierPlanarFourierReciprocal j (wannierPlanarFourierPotential V f) := by
  let u := wannierPlanarFourierTransform.symm f
  let W := wannierPlanarPotential V
  let T := planarTorusReciprocal j
  have hW (v : WannierPlanarCellL2) : W v =ᵐ[volume] fun x => (V x : ℂ) * v x :=
    planarPotential_ae V v
  have hComm : W (T u) = T (W u) := by
    apply Lp.ext
    filter_upwards [hW (T u), hW u, planarTorusReciprocal_ae j u,
      planarTorusReciprocal_ae j (W u)] with x h₁ h₂ h₃ h₄
    change W (T u) x = T (W u) x
    rw [h₁, h₄, h₂, h₃]
    ring
  change wannierPlanarFourierTransform (W (wannierPlanarFourierTransform.symm
    (wannierPlanarFourierTransform (T u)))) =
    wannierPlanarFourierTransform (T (wannierPlanarFourierTransform.symm
      (wannierPlanarFourierTransform (W u))))
  rw [wannierPlanarFourierTransform.symm_apply_apply, wannierPlanarFourierTransform.symm_apply_apply, hComm]

set_option maxHeartbeats 1500000 in
/-- The unitary Fourier map from square representatives to planar coefficients. -/
noncomputable def wannierPlanarCubeFourier :
    Lp ℂ 2 wannierPlanarCubeMeasure ≃ₗᵢ[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarCubeToTorus.trans wannierPlanarFourierTransform

/-- The prescribed planar cell phase in the coefficient Hilbert space. -/
noncomputable def wannierPlanarFourierPhase (z : ℂ × ℂ) :
    WannierPlanarFourierCoefficients →L[ℂ] WannierPlanarFourierCoefficients :=
  wannierPlanarCubeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierPlanarCellPhase z)

private lemma planar_phase_unit (z : ℂ × ℂ) : IsUnit (wannierPlanarCellPhase z) := by
  have hMul (w : ℂ × ℂ) : wannierPlanarCellPhase w * wannierPlanarCellPhase (-w) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    let a : Fin 3 → ℂ := ![w.1, w.2, 0]
    have hNeg : (![-w.1, -w.2, 0] : Fin 3 → ℂ) = -a := by
      funext j
      fin_cases j <;> simp [a]
    let C := wannierCellBlochPhase wannierPlanarCubeMeasure wannierPlanarCellCoordinates
    change C a (C ![-w.1, -w.2, 0] u) =ᵐ[wannierPlanarCubeMeasure] u
    rw [hNeg]
    filter_upwards [wannier_cell_bloch_phase_ae wannierPlanarCubeMeasure wannierPlanarCellCoordinates a (C (-a) u),
      wannier_cell_bloch_phase_ae wannierPlanarCubeMeasure wannierPlanarCellCoordinates (-a) u] with x h₁ h₂
    rw [h₁, h₂, ← mul_assoc, ← Complex.exp_add]
    simp [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact ⟨⟨wannierPlanarCellPhase z, wannierPlanarCellPhase (-z), hMul z,
    by simpa only [neg_neg] using hMul (-z)⟩, rfl⟩

private lemma planar_fourier_rec_conj (j : Fin 2) :
    (wannierPlanarFourierReciprocal j).toContinuousLinearMap =
      wannierPlanarCubeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (planarCubeReciprocal j).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  rfl

private lemma planar_phase_adjoint_conj (A : PlanarCubeL2 →L[ℂ] PlanarCubeL2) :
    star (wannierPlanarCubeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv A) =
      wannierPlanarCubeFourier.toContinuousLinearEquiv.conjContinuousAlgEquiv (star A) := by
  let e := wannierPlanarCubeFourier
  let C := e.toContinuousLinearEquiv.conjContinuousAlgEquiv
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ x (e (A (e.symm y))) = inner ℂ (e ((star A) (e.symm x))) y
  calc
    _ = inner ℂ (e.symm x) (A (e.symm y)) := by
      simpa only [e.apply_symm_apply] using e.inner_map_map (e.symm x) (A (e.symm y))
    _ = inner ℂ ((star A) (e.symm x)) (e.symm y) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by
      simpa only [e.apply_symm_apply] using (e.inner_map_map ((star A) (e.symm x)) (e.symm y)).symm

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
      (∀ x y : ℝ, star (U (x, y)) = Ring.inverse (U (x, y))) := by
  let E := WannierPlanarFourierCoefficients
  let e := wannierPlanarCubeFourier.toContinuousLinearEquiv
  let C := e.conjContinuousAlgEquiv
  let T₀ := wannierPlanarFourierReciprocal 0
  let T₁ := wannierPlanarFourierReciprocal 1
  obtain ⟨S₀, hJ₀, hH₀⟩ := wannier_planar_graph_reciprocal_translation V m hm 0 T₀
    (wannier_planar_fourier_reciprocal_apply 0) (wannier_planar_fourier_potential_commutes_reciprocal V 0)
  obtain ⟨S₁, hJ₁, hH₁⟩ := wannier_planar_graph_reciprocal_translation V m hm 1 T₁
    (wannier_planar_fourier_reciprocal_apply 1) (wannier_planar_fourier_potential_commutes_reciprocal V 1)
  let S : Fin 3 → E ≃L[ℂ] E := ![S₀, S₁, ContinuousLinearEquiv.refl ℂ E]
  let T : Fin 3 → E ≃L[ℂ] E := ![T₀, T₁, ContinuousLinearEquiv.refl ℂ E]
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    fin_cases j
    · exact hJ₀ f
    · exact hJ₁ f
    · rfl
  · intro z j f
    fin_cases j
    · simpa [S, T] using hH₀ (z 0, z 1) f
    · simpa [S, T] using hH₁ (z 0, z 1) f
    · simp [S, T] <;> rfl
  · intro z j
    have hp := wannier_planar_cell_phase_trivializes (z 0, z 1)
    fin_cases j
    · simpa [T, T₀, wannierPlanarFourierPhase, planar_fourier_rec_conj, planarCubeReciprocal, C] using
        congrArg C hp.1
    · simpa [T, T₁, wannierPlanarFourierPhase, planar_fourier_rec_conj, planarCubeReciprocal, C] using
        congrArg C hp.2
    · simp [T] <;>
        change wannierPlanarFourierPhase (z 0, z 1) * 1 = _ <;>
        exact mul_one _
  · intro z
    exact ((e.arrowCongr e).analyticAt _).comp (wannier_planar_cell_phase_analytic z)
  · exact fun z => (planar_phase_unit z).map C
  · intro x y
    let z : ℂ × ℂ := (x, y)
    change star (C (wannierPlanarCellPhase z)) = Ring.inverse (C (wannierPlanarCellPhase z))
    rw [planar_phase_adjoint_conj, wannier_planar_cell_phase_unitary x y]
    exact (planar_phase_unit z).map_ringInverse C

end Coelestis.SolidElectronic
