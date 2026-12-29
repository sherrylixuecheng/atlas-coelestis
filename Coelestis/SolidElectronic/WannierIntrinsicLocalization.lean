import Coelestis.SolidElectronic.WannierIntrinsicFlux
import Coelestis.SolidElectronic.WannierHilbertLocalization
import Coelestis.SolidElectronic.WannierBlochSchrodinger

/-!
# BS-15 · Intrinsic Hilbert-space Wannier localization criterion

The two compression maps intertwine the original and compressed ranges.
The three fluxes can therefore be computed in the original Hilbert space.
For the relation of the three first Chern numbers to exponential
Wannier localization, see Brouder et al., Phys. Rev. Lett. 98 (2007),
046402, doi:10.1103/physrevlett.98.046402, equations (4)–(6).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Metric Set
open scoped Classical ContDiff InnerProduct

namespace Coelestis.SolidElectronic

/-- Vanishing of the occupied trace flux on each of the three unit
coordinate faces of a Hilbert projector in unit-period coordinates. -/
def WannierHilbertThreeFaceFluxZero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℝ × (ℝ × ℝ) → E →L[ℂ] E) : Prop :=
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
  (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
    (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0

private lemma intrinsic_fiber_maps {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (P : E →L[ℂ] E)
    (hIdem : P * P = P) (hDefect : ‖P * (1 - W.starProjection) * P‖ < 1) :
    let A := W.orthogonalProjectionOnto ∘L P
    let B := wannierHilbertInverseCompression W P
    B ∘L A = P ∧ A ∘L P = A ∧ P ∘L B = B := by
  let π := W.starProjection
  let T := 1 - P * (1 - π) * P
  let C := Ring.inverse T
  let A := W.orthogonalProjectionOnto ∘L P
  let B := wannierHilbertInverseCompression W P
  have hUnit : IsUnit T := (Units.oneSub _ hDefect).isUnit
  have hTP : T * P = P * π * P := by
    calc
      T * P = P - (P * (1 - π)) * (P * P) := by dsimp only [T]; noncomm_ring
      _ = _ := by rw [hIdem, mul_sub, mul_one, sub_mul, hIdem]; abel
  have hPT : P * T = P * π * P := by
    calc
      P * T = P - (P * P) * (1 - π) * P := by dsimp only [T]; noncomm_ring
      _ = _ := by rw [hIdem, mul_sub, mul_one, sub_mul, hIdem]; abel
  have hPC : P * C = C * P := by
    calc
      _ = C * (T * (P * C)) := (Ring.inverse_mul_cancel_left T (P * C) hUnit).symm
      _ = C * ((T * P) * C) := by rw [mul_assoc]
      _ = C * ((P * T) * C) := by rw [hTP, hPT]
      _ = _ := by rw [mul_assoc P, Ring.mul_inverse_cancel T hUnit, mul_one]
  have hBA : B ∘L A = P := by
    change (C ∘L (P ∘L W.subtypeL)) ∘L (W.orthogonalProjectionOnto ∘L P) = P
    have hComp : (P ∘L W.subtypeL) ∘L (W.orthogonalProjectionOnto ∘L P) = T * P := by
      rw [hTP]
      simp only [π, Submodule.starProjection, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [ContinuousLinearMap.comp_assoc C, hComp, ← ContinuousLinearMap.mul_def]
    exact Ring.inverse_mul_cancel_left T P hUnit
  have hAP : A ∘L P = A := by
    change (W.orthogonalProjectionOnto ∘L P) ∘L P = W.orthogonalProjectionOnto ∘L P
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, hIdem]
  have hPB : P ∘L B = B := by
    change P ∘L (C ∘L (P ∘L W.subtypeL)) = C ∘L (P ∘L W.subtypeL)
    calc
      _ = (P * C * P) ∘L W.subtypeL := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (C * P * P) ∘L W.subtypeL := by rw [hPC]
      _ = _ := by
        rw [mul_assoc, hIdem]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  exact ⟨hBA, hAP, hPB⟩

private lemma intrinsic_compression_smooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (hHol : AnalyticOnNhd ℂ P s) :
    let t := s ∩ {z | ‖P z * (1 - W.starProjection) * P z‖ < 1}
    (ContDiffOn ℂ 2 (fun z => W.orthogonalProjectionOnto ∘L P z) t) ∧
    ContDiffOn ℂ 2 (fun z => wannierHilbertInverseCompression W (P z)) t := by
  let D (z : Fin 3 → ℂ) := P z * (1 - W.starProjection) * P z
  let t := s ∩ {z | ‖D z‖ < 1}
  have hAnalA : AnalyticOnNhd ℂ (fun z => W.orthogonalProjectionOnto ∘L P z) t := by
    intro z hz
    let L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] W) :=
      ContinuousLinearMap.compL ℂ E E W W.orthogonalProjectionOnto
    have hL : AnalyticAt ℂ L (P z) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := E →L[ℂ] E) (F := E →L[ℂ] W) L _
    exact hL.comp (hHol z hz.1)
  have hAnalB : AnalyticOnNhd ℂ (fun z => wannierHilbertInverseCompression W (P z)) t := by
    intro z hz
    have hUnit : IsUnit (1 - D z) := (Units.oneSub (D z) hz.2).isUnit
    have hInv : AnalyticAt ℂ Ring.inverse (1 - D z) := by
      simpa only [IsUnit.unit_spec] using
        (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) hUnit.unit)
    have hD : AnalyticAt ℂ D z := ((hHol z hz.1).mul analyticAt_const).mul (hHol z hz.1)
    have hOne : AnalyticAt ℂ (fun _ : Fin 3 → ℂ => (1 : E →L[ℂ] E)) z := analyticAt_const
    have hSub : AnalyticAt ℂ (fun p => (1 : E →L[ℂ] E) - D p) z := hOne.sub hD
    have hInv' : AnalyticAt ℂ (fun p => Ring.inverse ((1 : E →L[ℂ] E) - D p)) z :=
      hInv.comp (f := fun p => (1 : E →L[ℂ] E) - D p) hSub
    let L : (E →L[ℂ] E) →L[ℂ] (W →L[ℂ] E) :=
      (ContinuousLinearMap.compL ℂ W E E).flip W.subtypeL
    have hL : AnalyticAt ℂ L (P z) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := E →L[ℂ] E) (F := W →L[ℂ] E) L _
    have hRight : AnalyticAt ℂ (fun v => P v ∘L W.subtypeL) z := hL.comp (hHol z hz.1)
    have hComp : AnalyticAt ℂ (fun q : (E →L[ℂ] E) × (W →L[ℂ] E) => q.1 ∘L q.2)
        (Ring.inverse (1 - D z), P z ∘L W.subtypeL) :=
      ContinuousLinearMap.analyticAt_bilinear (𝕜 := ℂ)
        (E := E →L[ℂ] E) (F := W →L[ℂ] E) (G := W →L[ℂ] E)
        (ContinuousLinearMap.compL ℂ W E E) _
    exact hComp.comp₂ hInv' hRight
  exact ⟨hAnalA.contDiffOn_of_completeSpace, hAnalB.contDiffOn_of_completeSpace⟩

private lemma intrinsic_momentum_periodic {Y : Type*} (F : (Fin 3 → ℂ) → Y)
    (hF : ∀ z k, F (Function.update z k (z k + 2 * Real.pi)) = F z) :
    (∀ y z, Function.Periodic (fun x => F (wannierGappedMomentum (x, y, z))) 1) ∧
    (∀ x z, Function.Periodic (fun y => F (wannierGappedMomentum (x, y, z))) 1) ∧
    (∀ x y, Function.Periodic (fun z => F (wannierGappedMomentum (x, y, z))) 1) := by
  constructor
  · intro y z x
    have he : wannierGappedMomentum (x + 1, y, z) =
        Function.update (wannierGappedMomentum (x, y, z)) 0
          (wannierGappedMomentum (x, y, z) 0 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [wannierGappedMomentum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg F he).trans (hF _ _)
  constructor
  · intro x z y
    have he : wannierGappedMomentum (x, y + 1, z) =
        Function.update (wannierGappedMomentum (x, y, z)) 1
          (wannierGappedMomentum (x, y, z) 1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [wannierGappedMomentum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg F he).trans (hF _ _)
  · intro x y z
    have he : wannierGappedMomentum (x, y, z + 1) =
        Function.update (wannierGappedMomentum (x, y, z)) 2
          (wannierGappedMomentum (x, y, z) 2 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [wannierGappedMomentum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg F he).trans (hF _ _)

private lemma intrinsic_momentum_contDiff : ContDiff ℝ 2 wannierGappedMomentum := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))

private lemma intrinsic_momentum_real (p : ℝ × (ℝ × ℝ)) :
    ∃ x : Fin 3 → ℝ, wannierGappedMomentum p = fun j => (x j : ℂ) := by
  refine ⟨![2 * Real.pi * p.1, 2 * Real.pi * p.2.1, 2 * Real.pi * p.2.2], ?_⟩
  funext j
  fin_cases j <;> rfl

/-- All three coordinate-face trace fluxes agree between the Hilbert
projector and each of its admissible finite compressions. -/
theorem wannier_hilbert_intrinsic_flux_zero_iff_compressed
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (b : OrthonormalBasis ι ℂ W)
    (hDefect : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W.starProjection) * P z‖ < 1) :
    WannierHilbertThreeFaceFluxZero (fun p => P (wannierGappedMomentum p)) ↔
      WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W b (P (wannierGappedMomentum p))) := by
  let P₀ (p : ℝ × (ℝ × ℝ)) := P (wannierGappedMomentum p)
  obtain ⟨hX, hY, hZ⟩ := intrinsic_momentum_periodic P hPer
  obtain ⟨hSmoothA, hSmoothB⟩ := intrinsic_compression_smooth W P s hHol
  have hFace (e : ℝ × ℝ → ℝ × (ℝ × ℝ)) (he : ContDiff ℝ 2 e)
      (hx : Function.Periodic (P₀ ∘ e) (1, 0)) (hy : Function.Periodic (P₀ ∘ e) (0, 1)) :
      (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature
        (P₀ ∘ e) (1, 0) (0, 1) k) =
        ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun p => wannierHilbertCompressedMatrix W b (P₀ (e p))) (1, 0) (0, 1) k := by
    let M := P₀ ∘ e
    let A (p : ℝ × ℝ) := W.orthogonalProjectionOnto ∘L M p
    let B (p : ℝ × ℝ) := wannierHilbertInverseCompression W (M p)
    have hm := intrinsic_momentum_contDiff.comp he
    have hMem (p : ℝ × ℝ) : wannierGappedMomentum (e p) ∈
        s ∩ {z | ‖P z * (1 - W.starProjection) * P z‖ < 1} := by
      obtain ⟨x, hx⟩ := intrinsic_momentum_real (e p)
      rw [hx]
      exact ⟨hReal x, hDefect x⟩
    have hA : ContDiff ℝ 2 A := (hSmoothA.restrict_scalars ℝ).comp_contDiff hm hMem
    have hB : ContDiff ℝ 2 B := (hSmoothB.restrict_scalars ℝ).comp_contDiff hm hMem
    have hData (p : ℝ × ℝ) :
        (B p).comp (A p) = M p ∧ (A p).comp (M p) = A p ∧ (M p).comp (B p) = B p ∧
          FiniteDimensional ℂ (M p).toLinearMap.range := by
      obtain ⟨x, hx⟩ := intrinsic_momentum_real (e p)
      have hEq : M p = P (fun j => (x j : ℂ)) := congrArg P hx
      have hIdem : M p * M p = M p := by rw [hEq]; exact (hFiber x).1
      have hD : ‖M p * (1 - W.starProjection) * M p‖ < 1 := by rw [hEq]; exact hDefect x
      obtain ⟨hBA, hAP, hPB⟩ := intrinsic_fiber_maps W (M p) hIdem hD
      refine ⟨hBA, hAP, hPB, Module.finite_of_finrank_pos ?_⟩
      rw [hEq, (hFiber x).2]
      omega
    exact wannier_hilbert_periodic_flux_transport b M A B hA hB
      (fun p => (hData p).1) (fun p => (hData p).2.1) (fun p => (hData p).2.2.1)
      (fun p => (hData p).2.2.2)
      (fun p => congrArg (fun q => W.orthogonalProjectionOnto ∘L q) (hx p))
      (fun p => congrArg (fun q => W.orthogonalProjectionOnto ∘L q) (hy p))
      (fun p => congrArg (wannierHilbertInverseCompression W) (hx p))
      (fun p => congrArg (wannierHilbertInverseCompression W) (hy p))
  have hyz := hFace (fun p => (0, p)) (contDiff_const.prodMk contDiff_id)
    (fun p => by
      change P₀ (0, p + (1, 0)) = P₀ (0, p)
      have hp : p + (1, 0) = (p.1 + 1, p.2) := by
        apply Prod.ext <;> simp
      rw [hp]
      exact hY 0 p.2 p.1)
    (fun p => by
      change P₀ (0, p + (0, 1)) = P₀ (0, p)
      have hp : p + (0, 1) = (p.1, p.2 + 1) := by
        apply Prod.ext <;> simp
      rw [hp]
      exact hZ 0 p.1 p.2)
  have hxy := hFace (fun p => (p.1, p.2, 0))
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    (fun p => by simpa [Function.comp_def, P₀] using hX p.2 0 p.1)
    (fun p => by simpa [Function.comp_def, P₀] using hY p.1 0 p.2)
  have hxz := hFace (fun p => (p.1, 0, p.2))
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    (fun p => by simpa [Function.comp_def, P₀] using hX 0 p.2 p.1)
    (fun p => by simpa [Function.comp_def, P₀] using hZ p.1 0 p.2)
  unfold WannierHilbertThreeFaceFluxZero WannierThreeFaceFluxZero
  simp only [P₀, Function.comp_def] at hyz hxy hxz
  rw [hyz, hxy, hxz]

/-- Intrinsic three-face flux vanishing is equivalent to exponential
Hilbert-valued Wannier localization, without a chosen compression. -/
theorem wannier_hilbert_intrinsic_localization_iff_flux_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1) :
    WannierHilbertThreeFaceFluxZero (fun p => P (wannierGappedMomentum p)) ↔
      WannierHilbertThreeDimensionalLocalization (r + 1) P s := by
  obtain ⟨W, hW, b, hD, hLoc⟩ :=
    wannier_hilbert_localization_finite_flux_criterion P s hs hReal hHol hPer hFiber
  letI : FiniteDimensional ℂ W := hW
  exact (wannier_hilbert_intrinsic_flux_zero_iff_compressed P s hReal hHol hPer
    (fun x => ⟨(hFiber x).1, (hFiber x).2.2⟩) W b hD).trans hLoc

private lemma intrinsic_cell_phase_unit (μ : Measure (Fin 3 → unitInterval))
    (z : Fin 3 → ℂ) : IsUnit (wannierCellBlochPhase μ wannierUnitCubeCoordinates z) := by
  let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
  have hMul (w : Fin 3 → ℂ) : U w * U (-w) = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    change U w (U (-w) f) =ᵐ[μ] f
    filter_upwards [wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates w (U (-w) f),
      wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates (-w) f] with x h₁ h₂
    let a := ∑ k, w k * (I * (wannierUnitCubeCoordinates k x : ℂ))
    let b := ∑ k, (-w) k * (I * (wannierUnitCubeCoordinates k x : ℂ))
    have hab : b = -a := by simp [a, b, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    change U w (U (-w) f) x = f x
    rw [h₁, h₂]
    change Complex.exp a * (Complex.exp b * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, hab, add_neg_cancel, Complex.exp_zero, one_mul]
  exact ⟨⟨U z, U (-z), hMul z, by simpa only [neg_neg] using hMul (-z)⟩, rfl⟩

private lemma intrinsic_unitary_conjugation {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P U : E →L[ℂ] E) (hP : P * P = P) (hHerm : IsSelfAdjoint P)
    (hU : IsUnit U) (hUstar : star U = Ring.inverse U) :
    let Q := U * P * Ring.inverse U
    Q * Q = Q ∧ IsSelfAdjoint Q ∧ Module.finrank ℂ Q.toLinearMap.range =
      Module.finrank ℂ P.toLinearMap.range := by
  let B := Ring.inverse U
  let Q := U * P * B
  have hBU : B * U = 1 := Ring.inverse_mul_cancel U hU
  have hQ : Q * Q = Q := by
    calc
      _ = U * P * (B * U) * P * B := by dsimp only [Q]; noncomm_ring
      _ = _ := by rw [hBU, mul_one, mul_assoc U P P, hP] <;> rfl
  have hBstar : star B = U := by
    change star (Ring.inverse U) = U
    rw [← hUstar, star_star]
  have hQstar : IsSelfAdjoint Q := by
    change star (U * P * B) = U * P * B
    simpa only [star_mul, hBstar, hHerm.star_eq, hUstar, mul_assoc, B]
  have hBack : (P * B) ∘L (U * P) = P := by
    change (P * B) * (U * P) = P
    calc
      _ = P * (B * U) * P := by noncomm_ring
      _ = _ := by rw [hBU, mul_one, hP]
  have hForward : (U * P) ∘L (P * B) = Q := by
    change (U * P) * (P * B) = Q
    calc
      _ = U * (P * P) * B := by noncomm_ring
      _ = _ := by rw [hP] <;> rfl
  exact ⟨hQ, hQstar,
    (wannier_compressed_ranges_finrank_eq P Q (U * P) (P * B) hP hQ hBack hForward).symm⟩

/-- The periodic Schrödinger core yields an intrinsic three-face
localization criterion in the explicit periodic Bloch trivialization,
under the real-fiber resolvent and eigencluster hypotheses. -/
theorem wannier_periodic_schrodinger_intrinsic_localization_criterion {ι : Type*} {r : ℕ}
    (μ : Measure (Fin 3 → unitInterval)) [IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let P := wannierSchrodingerMomentum core
    let H₀ := wannierSchrodingerHamiltonian core
    let H := wannierBlochGraphPolynomial J H₀ P
    ∀ (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ Metric.sphere c R,
        WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
      (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
      (eig : (Fin 3 → ℝ) → ι → ℝ)
      (hJ : ∀ x i, J (u x i) = b x i)
      (hEig : ∀ x i, H (fun j => (x j : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
      (C : (Fin 3 → ℝ) → Finset ι)
      (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ Metric.ball c R)
      (hRank : ∀ x, (C x).card = r + 1),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ Metric.sphere c R, WannierGraphInvertible (w • J - H z)}
    Function.Injective J ∧ IsOpen t ∧
      (WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro core D J P H₀ H hRes b u eig hJ hEig C hC hRank
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ core)).isComplete.completeSpace_coe
  obtain ⟨hInjective, ht, hPer, _⟩ :=
    wannier_periodic_schrodinger_localization_criterion μ V hV c hR hRes b u eig hJ hEig C hC hRank
  let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
  let S (z : Fin 3 → ℂ) := wannierGraphRiesz J (H z) c R
  let Q (z : Fin 3 → ℂ) := U z * S z * Ring.inverse (U z)
  let t := {z | ∀ w ∈ Metric.sphere c R, WannierGraphInvertible (w • J - H z)}
  obtain ⟨_, hRiesz⟩ := wannier_graph_riesz_analytic J c hR
  have hQ : AnalyticOnNhd ℂ Q t := by
    intro z hz
    have hU : AnalyticAt ℂ U z := wannier_cell_bloch_phase_analytic μ wannierUnitCubeCoordinates z
    have hInv : AnalyticAt ℂ Ring.inverse (U z) := by
      simpa only [IsUnit.unit_spec] using
        (analyticAt_inverse (𝕜 := ℂ) (A := Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
          (intrinsic_cell_phase_unit μ z).unit)
    have hS : AnalyticAt ℂ S z :=
      (hRiesz (H z) hz).comp (wannier_bloch_graph_polynomial_analytic J H₀ P z)
    exact (hU.mul hS).mul (hInv.comp hU)
  have hData (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1 := by
    let z : Fin 3 → ℂ := fun j => x j
    have hS := wannier_graph_riesz_hilbert_eigencluster J (H z) c hR (hRes x)
      (b x) (u x) (eig x) (hJ x) (hEig x) (C x) (hC x)
    obtain ⟨hI, hAdj, hRank'⟩ := intrinsic_unitary_conjugation (S z) (U z)
      hS.1 hS.2.1 (intrinsic_cell_phase_unit μ z) (wannier_cell_bloch_phase_unitary μ wannierUnitCubeCoordinates x)
    exact ⟨hI, hAdj, hRank'.trans (hS.2.2.2.trans (hRank x))⟩
  exact ⟨hInjective, ht,
    wannier_hilbert_intrinsic_localization_iff_flux_zero Q t ht hRes hQ hPer hData⟩

end Coelestis.SolidElectronic
