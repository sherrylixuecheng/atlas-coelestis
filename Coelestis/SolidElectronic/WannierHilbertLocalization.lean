import Coelestis.SolidElectronic.WannierHilbertFrameLift
import Coelestis.SolidElectronic.WannierTwoDimensionalCompositeDichotomy

/-!
# BS-15 · Hilbert-space localization from finite compression

A uniformly injective finite compression gives a finite-dimensional
analytic projector. Apply the matrix localization criterion in an
orthonormal basis of that space, and lift its frame by the inverse
compression. The reverse direction compresses and normalizes a
Hilbert-space frame to recover a continuous frame on the torus.

The fluxes here are those of the compressed matrix projector. For the
analytic Bloch-frame criterion see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical InnerProduct Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- The three coordinate-face trace fluxes of a matrix projector. -/
def WannierThreeFaceFluxZero {ι : Type*} [Fintype ι]
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) : Prop :=
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0

/-- The reduced projection in a fixed orthonormal basis of the compression. -/
noncomputable def wannierHilbertCompressedMatrix {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (b : OrthonormalBasis ι ℂ W)
    (P : E →L[ℂ] E) : Matrix ι ι ℂ :=
  LinearMap.toMatrixOrthonormal b
    ((W.orthogonalProjectionOnto ∘L P) ∘L wannierHilbertInverseCompression W P).toLinearMap

/-- A periodic holomorphic Hilbert-valued Bloch frame with a common
exponential bound on all of its Wannier coefficients. -/
def WannierHilbertThreeDimensionalLocalization {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℕ)
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (V : Fin r → (Fin 3 → ℂ) → E) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      (∀ x : Fin 3 → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          (P (fun k => (x k : ℂ))).toLinearMap.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
        ‖wannierHilbertThreeDimensionalCoeff (fun x y z => V j ![x, y, z]) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|))

/-- Two Bochner Fourier integrations for a Hilbert-valued Bloch frame. -/
noncomputable def wannierHilbertTwoDimensionalCoeff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : ℂ → ℂ → E) (m n : ℤ) : E :=
  wannierHilbertStripCoeff (fun y => wannierHilbertStripCoeff (fun x => U x y) m) n

/-- A periodic holomorphic Hilbert-valued frame with two-dimensional
exponential Wannier decay. -/
def WannierHilbertTwoDimensionalLocalization {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (r : ℕ)
    (P : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) : Prop :=
  ∃ (V : Fin r → ℂ × ℂ → E) (t : Set (ℂ × ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ t) ∧
    (∀ j, DifferentiableOn ℂ (V j) t) ∧
    (∀ j y, Function.Periodic (fun x => V j (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ j x, Function.Periodic (fun y => V j (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x y : ℝ, Orthonormal ℂ (fun j => V j (x, y)) ∧
      Submodule.span ℂ (range (fun j => V j (x, y))) = (P (x, y)).toLinearMap.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n : ℤ),
      ‖wannierHilbertTwoDimensionalCoeff (fun x y => V j (x, y)) m n‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)|))

private lemma compressed_fiber_facts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (P : E →L[ℂ] E) (hIdem : P * P = P) (hHerm : IsSelfAdjoint P)
    (hD : ‖P * (1 - W.starProjection) * P‖ < 1) :
    let A := W.orthogonalProjectionOnto ∘L P
    let B := wannierHilbertInverseCompression W P
    let Q := A ∘L B
    B ∘L A = P ∧ Q * Q = Q ∧ IsSelfAdjoint Q := by
  let π := W.starProjection
  let A := W.orthogonalProjectionOnto ∘L P
  let T := 1 - P * (1 - π) * P
  let C := Ring.inverse T
  let B := wannierHilbertInverseCompression W P
  have hUnit : IsUnit T := (Units.oneSub _ hD).isUnit
  have hAdj : A† = P ∘L W.subtypeL := by
    simp only [A, ContinuousLinearMap.adjoint_comp, hHerm.adjoint_eq, W.adjoint_orthogonalProjectionOnto]
  have hB : B = C ∘L A† := by rw [hAdj] <;> rfl
  have hTP : T * P = A† ∘L A := by
    calc
      T * P = P - (P * (1 - π)) * (P * P) := by dsimp only [T]; noncomm_ring
      _ = P * π * P := by rw [hIdem, mul_sub, mul_one, sub_mul, hIdem]; abel
      _ = _ := by
        simp only [hAdj, A, π, Submodule.starProjection, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_assoc]
  have hBA : B ∘L A = P := by
    rw [hB, ContinuousLinearMap.comp_assoc, ← hTP, ← ContinuousLinearMap.mul_def]
    exact Ring.inverse_mul_cancel_left _ _ hUnit
  have hAP : A ∘L P = A := by
    dsimp only [A]
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, hIdem]
  have hπ : IsSelfAdjoint π := isSelfAdjoint_starProjection W
  have hT : IsSelfAdjoint T := by
    change star (1 - P * (1 - π) * P) = _
    simp only [T, star_sub, star_one, star_mul, hHerm.star_eq, hπ.star_eq, mul_assoc]
  change B ∘L A = P ∧ (A ∘L B) * (A ∘L B) = A ∘L B ∧ IsSelfAdjoint (A ∘L B)
  refine ⟨hBA, ?_, ?_⟩
  · change (A ∘L B) ∘L (A ∘L B) = A ∘L B
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc B A B,
      hBA, ← ContinuousLinearMap.comp_assoc, hAP]
  · have hC : C† = C := hT.ringInverse.adjoint_eq
    change (A ∘L B)† = A ∘L B
    simp only [hB, hC, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]

private lemma orthonormal_matrix_range {W ι : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ W) (Q : W →ₗ[ℂ] W) :
    Q.range.map b.toBasis.equivFun.toLinearMap =
      (LinearMap.toMatrixOrthonormal b Q).mulVecLin.range := by
  let e := b.toBasis.equivFun
  have hMul (v : W) :
      (LinearMap.toMatrixOrthonormal b Q) *ᵥ e v = e (Q v) := by
    exact LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis Q v
  ext y
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, hMul v⟩
  · rintro ⟨v, rfl⟩
    refine ⟨Q (e.symm v), ⟨e.symm v, rfl⟩, ?_⟩
    change e (Q (e.symm v)) = LinearMap.toMatrixOrthonormal b Q *ᵥ v
    rw [← hMul, LinearEquiv.apply_symm_apply]

private lemma compressed_matrix_holomorphic {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (b : OrthonormalBasis ι ℂ W) (P : (Fin 3 → ℂ) → E →L[ℂ] E)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hP : AnalyticOnNhd ℂ P s) :
    let D (z : Fin 3 → ℂ) := P z * (1 - W.starProjection) * P z
    let t := s ∩ {z | ‖D z‖ < 1}
    IsOpen t ∧ ∀ i j, AnalyticOnNhd ℂ (fun z => wannierHilbertCompressedMatrix W b (P z) i j) t := by
  let π := W.starProjection
  let D (z : Fin 3 → ℂ) := P z * (1 - π) * P z
  let t := s ∩ {z | ‖D z‖ < 1}
  let R (z : Fin 3 → ℂ) := π * P z * Ring.inverse (1 - D z) * P z * π
  obtain ⟨ht, hR⟩ := wannier_hilbert_compression_analytic P s hs hP W
  have hExpr (z : Fin 3 → ℂ) :
      W.orthogonalProjectionOnto ∘L (R z ∘L W.subtypeL) =
        (W.orthogonalProjectionOnto ∘L P z) ∘L wannierHilbertInverseCompression W (P z) := by
    have hSelf : W.orthogonalProjectionOnto ∘L W.subtypeL = 1 := by
      apply ContinuousLinearMap.ext
      intro v
      change W.orthogonalProjectionOnto (v : E) = v
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
    have hπL : W.orthogonalProjectionOnto ∘L π = W.orthogonalProjectionOnto := by
      dsimp only [π, Submodule.starProjection]
      rw [← ContinuousLinearMap.comp_assoc, hSelf] <;> rfl
    have hπR : π ∘L W.subtypeL = W.subtypeL := by
      dsimp only [π, Submodule.starProjection]
      rw [ContinuousLinearMap.comp_assoc, hSelf] <;> rfl
    calc
      _ = W.orthogonalProjectionOnto ∘L ((π * P z * Ring.inverse (1 - D z) * P z) ∘L
          (π ∘L W.subtypeL)) := by
        simp only [R, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = ((W.orthogonalProjectionOnto ∘L π) ∘L
          (P z ∘L (Ring.inverse (1 - D z) ∘L (P z ∘L W.subtypeL)))) := by
        rw [hπR]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = _ := by
        rw [hπL]
        simp only [wannierHilbertInverseCompression, D, π, ContinuousLinearMap.comp_assoc]
  refine ⟨ht, ?_⟩
  intro i j z hz
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    ((innerSL ℂ (b i)).comp W.orthogonalProjectionOnto).comp
      (ContinuousLinearMap.apply ℂ E (W.subtypeL (b j)))
  have he : (fun w => wannierHilbertCompressedMatrix W b (P w) i j) = fun w => L (R w) := by
    funext w
    rw [wannierHilbertCompressedMatrix, LinearMap.toMatrixOrthonormal_apply_apply, ← hExpr] <;> rfl
  rw [he]
  exact (L.analyticAt (R z)).comp (hR z hz)

private lemma hilbert_descend_three_periodic {E : Type*} [TopologicalSpace E]
    (u : ℝ × (ℝ × ℝ) → E) (hu : Continuous u)
    (hX : ∀ y z, Function.Periodic (fun x => u (x, y, z)) 1)
    (hY : ∀ x z, Function.Periodic (fun y => u (x, y, z)) 1)
    (hZ : ∀ x y, Function.Periodic (fun z => u (x, y, z)) 1) :
    ∃ g : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), E),
      ∀ p, g (wannierUnitThreeTorus p) = u p := by
  let v (x y : ℝ) : UnitAddCircle → E := (hZ x y).lift
  have hv (x : ℝ) (z : UnitAddCircle) : Function.Periodic (fun y => v x y z) 1 := by
    induction z using QuotientAddGroup.induction_on with
    | H z => exact hY x z
  let w (x : ℝ) (y z : UnitAddCircle) := (hv x z).lift y
  have hw (y z : UnitAddCircle) : Function.Periodic (fun x => w x y z) 1 := by
    induction y using QuotientAddGroup.induction_on with
    | H y =>
      induction z using QuotientAddGroup.induction_on with
      | H z => exact hX y z
  let g (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := (hw q.2.1 q.2.2).lift q.1
  let c (x : ℝ) : UnitAddCircle := x
  have hc : Continuous c := AddCircle.continuous_mk' 1
  have hOpen : IsOpenMap c := QuotientAddGroup.isOpenMap_coe
  have hSurj : Function.Surjective c :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).surjective
  have hQuot : IsQuotientMap (Prod.map c (Prod.map c c)) :=
    (hOpen.prodMap (hOpen.prodMap hOpen)).isQuotientMap
      (hc.prodMap (hc.prodMap hc)) (hSurj.prodMap (hSurj.prodMap hSurj))
  have hCont : Continuous g := by
    apply hQuot.continuous_iff.mpr
    change Continuous u
    exact hu
  exact ⟨⟨g, hCont⟩, fun _ => rfl⟩

private lemma periodic_unit_momentum {Y : Type*} (F : (Fin 3 → ℂ) → Y)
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

private lemma unit_momentum_contDiff : ContDiff ℝ 2 wannierGappedMomentum := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))

private lemma unit_momentum_real (p : ℝ × (ℝ × ℝ)) :
    ∃ x : Fin 3 → ℝ, wannierGappedMomentum p = fun j => (x j : ℂ) := by
  refine ⟨![2 * Real.pi * p.1, 2 * Real.pi * p.2.1, 2 * Real.pi * p.2.2], ?_⟩
  funext j
  fin_cases j <;> rfl

set_option maxHeartbeats 1200000 in
/-- Given a uniformly admissible compression, its three coordinate fluxes
vanish exactly when the original Hilbert-space band is localized. -/
theorem wannier_hilbert_localization_iff_compressed_flux_zero
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (b : OrthonormalBasis ι ℂ W)
    (hDefect : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W.starProjection) * P z‖ < 1) :
    WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W b (P (wannierGappedMomentum p))) ↔
      WannierHilbertThreeDimensionalLocalization (r + 1) P s := by
  let A (z : Fin 3 → ℂ) := W.orthogonalProjectionOnto ∘L P z
  let B (z : Fin 3 → ℂ) := wannierHilbertInverseCompression W (P z)
  let Q (z : Fin 3 → ℂ) := A z ∘L B z
  let H (z : Fin 3 → ℂ) := wannierHilbertCompressedMatrix W b (P z)
  let R (p : ℝ × (ℝ × ℝ)) := H (wannierGappedMomentum p)
  let D (z : Fin 3 → ℂ) := P z * (1 - W.starProjection) * P z
  let t := s ∩ {z | ‖D z‖ < 1}
  let e := b.toBasis.equivFun
  have hFacts (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      B z ∘L A z = P z ∧ Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) :=
    compressed_fiber_facts W _ (hFiber x).1 (hFiber x).2.1 (hDefect x)
  have hRange (z : Fin 3 → ℂ) :
      (Q z).toLinearMap.range.map e.toLinearMap = (H z).mulVecLin.range :=
    orthonormal_matrix_range b (Q z).toLinearMap
  have hMul (z : Fin 3 → ℂ) (v : W) : H z *ᵥ e v = e (Q z v) :=
    LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis (Q z).toLinearMap v
  have hRealData (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      (H z).rank = r + 1 ∧ (H z).IsHermitian ∧ H z * H z = H z := by
    let z : Fin 3 → ℂ := fun j => x j
    let L := LinearMap.toMatrixOrthonormal b
    have hQRank := wannier_compressed_ranges_finrank_eq (P z) (Q z) (A z) (B z)
      (hFiber x).1 (hFacts x).2.1 (hFacts x).1 rfl
    have hRank : (H z).rank = r + 1 := by
      rw [← Matrix.finrank_range_mulVecLin, ← hRange, e.finrank_map_eq, ← hQRank]
      exact (hFiber x).2.2
    have hHerm : (H z).IsHermitian := by
      change star (L (Q z).toLinearMap) = L (Q z).toLinearMap
      rw [← map_star]
      have he : star (Q z).toLinearMap = (Q z).toLinearMap := by
        change (Q z).toLinearMap.adjoint = (Q z).toLinearMap
        rw [ContinuousLinearMap.adjoint_toLinearMap, (hFacts x).2.2.adjoint_eq]
      rw [he]
    have hIdem : H z * H z = H z := by
      change L (Q z).toLinearMap * L (Q z).toLinearMap = L (Q z).toLinearMap
      rw [← map_mul]
      have he : (Q z).toLinearMap * (Q z).toLinearMap = (Q z).toLinearMap :=
        congrArg ContinuousLinearMap.toLinearMap (hFacts x).2.1
      rw [he]
    exact ⟨hRank, hHerm, hIdem⟩
  obtain ⟨ht, hAnal⟩ := compressed_matrix_holomorphic W b P s hs hHol
  have htReal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ t := ⟨hReal x, hDefect x⟩
  have hHdiff : ContDiffOn ℂ 2 H t :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => (hAnal i j).contDiffOn_of_completeSpace
  have hRsmooth : ContDiff ℝ 2 R :=
    (hHdiff.restrict_scalars ℝ).comp_contDiff unit_momentum_contDiff fun p => by
      obtain ⟨x, hx⟩ := unit_momentum_real p
      rw [hx]
      exact htReal x
  have hRData (p : ℝ × (ℝ × ℝ)) : (R p).rank = r + 1 ∧ (R p).IsHermitian ∧ R p * R p = R p := by
    obtain ⟨x, hx⟩ := unit_momentum_real p
    simpa only [R, hx] using hRealData x
  have hHper (z : Fin 3 → ℂ) (k : Fin 3) : H (Function.update z k (z k + 2 * Real.pi)) = H z := by
    simp only [H, hPer]
  obtain ⟨hX, hY, hZ⟩ := periodic_unit_momentum H hHper
  have hCompat (x : Fin 3 → ℝ) :
      R (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) =
        H (fun k => (x k : ℂ)) := by
    apply congrArg H
    funext k
    have hT : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    fin_cases k <;> simp [wannierGappedMomentum, mul_div_cancel₀, hT,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hContIff := wannier_composite_zero_face_flux_iff_continuous_frame R hRsmooth
    (fun p => (hRData p).1) (fun p => (hRData p).2.1) (fun p => (hRData p).2.2) hX hY hZ
  have hPdiff : DifferentiableOn ℂ P s := hHol.differentiableOn
  constructor
  · intro hFlux
    obtain ⟨F, u, _, _, hu, huSub, huReal, huHol, huPer, huFrame, _, _, _⟩ :=
      (wannier_composite_zero_face_flux_iff_localization R hRsmooth
        (fun p => (hRData p).1) (fun p => (hRData p).2.1) (fun p => (hRData p).2.2)
        hX hY hZ H t ht htReal (fun i j => (hAnal i j).differentiableOn) hHper hCompat).mp hFlux
    let U (j : Fin (r + 1)) (z : Fin 3 → ℂ) := e.symm ((F z).col j)
    have hU (j : Fin (r + 1)) : DifferentiableOn ℂ (U j) u :=
      e.symm.toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn
        (differentiableOn_pi.mpr fun i => huHol i j)
    have huFiber (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
        P z * P z = P z ∧ ‖D z‖ < 1 ∧ LinearIndependent ℂ (fun j => U j z) ∧
        Submodule.span ℂ (range (fun j => U j z)) = (Q z).toLinearMap.range := by
      let z : Fin 3 → ℂ := fun j => x j
      refine ⟨(hFiber x).1, hDefect x, ?_, ?_⟩
      · have hInv : Function.LeftInverse (fun y => (F z)ᴴ *ᵥ y) (F z).mulVec := by
          intro w
          change (F z)ᴴ *ᵥ ((F z) *ᵥ w) = w
          rw [Matrix.mulVec_mulVec, show (F z)ᴴ * F z = 1 from (huFrame x).1,
            Matrix.one_mulVec]
        have hInd : LinearIndependent ℂ (F z).col := Matrix.mulVec_injective_iff.mp hInv.injective
        exact hInd.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
      · change Submodule.span ℂ (range (fun j => e.symm ((F z).col j))) = _
        rw [Set.range_comp' e.symm (F z).col]
        change Submodule.span ℂ (e.symm.toLinearMap '' range (F z).col) = _
        rw [← Submodule.map_span, ← Matrix.range_mulVecLin,
          show (F z).mulVecLin.range = (H z).mulVecLin.range from (huFrame x).2,
          ← hRange, ← Submodule.map_comp, e.symm_comp, Submodule.map_id]
    have hSub : u ⊆ s := huSub.trans inter_subset_left
    obtain ⟨V, w, a, M, hw, hwSub, hwReal, hwHol, hwPer, hwFrame, ha, hM, hDecay⟩ :=
      wannier_hilbert_three_dimensional_localization_from_compressed_frame W P U u hu huReal
        (hPdiff.mono hSub) hU hPer (fun j z k => congrArg (fun T => e.symm (T.col j)) (huPer z k)) huFiber
    exact ⟨V, w, a, M, hw, hwSub.trans hSub, hwReal, hwHol, hwPer, hwFrame, ha, hM, hDecay⟩
  · rintro ⟨V, u, _, _, hu, huSub, huReal, huHol, huPer, huFrame, _, _, _⟩
    let U (j : Fin (r + 1)) (z : Fin 3 → ℂ) := A z (V j z)
    have hA : DifferentiableOn ℂ A u :=
      (differentiableOn_const W.orthogonalProjectionOnto).clm_comp (hPdiff.mono huSub)
    have hU (j : Fin (r + 1)) : DifferentiableOn ℂ (U j) u := hA.clm_apply (huHol j)
    have hUper (j : Fin (r + 1)) (z : Fin 3 → ℂ) (k : Fin 3) :
        U j (Function.update z k (z k + 2 * Real.pi)) = U j z := by
      simp only [U, A, hPer, huPer]
    have hUdata (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
        LinearIndependent ℂ (fun j => U j z) ∧
          Submodule.span ℂ (range (fun j => U j z)) = (Q z).toLinearMap.range := by
      let z : Fin 3 → ℂ := fun j => x j
      constructor
      · apply LinearIndependent.of_comp (B z).toLinearMap
        have he : (B z).toLinearMap ∘ (fun j => U j z) = fun j => V j z := by
          funext j
          have hj : V j z ∈ (P z).toLinearMap.range := by
            rw [← (huFrame x).2]
            exact Submodule.subset_span ⟨j, rfl⟩
          obtain ⟨w, hw⟩ := hj
          change P z w = V j z at hw
          change B z (A z (V j z)) = V j z
          rw [show B z (A z (V j z)) = P z (V j z) from
            congrArg (fun S : E →L[ℂ] E => S (V j z)) (hFacts x).1, ← hw]
          exact congrArg (fun S : E →L[ℂ] E => S w) (hFiber x).1
        rw [he]
        exact (huFrame x).1.linearIndependent
      · change Submodule.span ℂ (range (fun j => A z (V j z))) = _
        rw [Set.range_comp' (A z) (fun j => V j z)]
        change Submodule.span ℂ ((A z).toLinearMap '' range (fun j => V j z)) = _
        rw [← Submodule.map_span, (huFrame x).2, ← LinearMap.range_comp]
        have hAP : A z ∘L P z = A z := by
          dsimp only [A]
          rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, (hFiber x).1]
        have hQA : Q z ∘L A z = A z := by
          dsimp only [Q]
          rw [ContinuousLinearMap.comp_assoc, (hFacts x).1, hAP]
        ext y
        constructor
        · rintro ⟨w, hw⟩
          change A z (P z w) = y at hw
          have he := congrArg (fun T : E →L[ℂ] W => T w) hAP
          have hf := congrArg (fun T : E →L[ℂ] W => T w) hQA
          exact ⟨A z w, hf.trans (he.symm.trans hw)⟩
        · rintro ⟨w, hw⟩
          have he := congrArg (fun T : E →L[ℂ] W => T (B z w)) hAP
          exact ⟨B z w, he.trans hw⟩
    obtain ⟨U', u', hu', _, hu'Real, hu'Hol, hu'Per, hu'Frame⟩ :=
      wannier_hilbert_reflected_orthonormalize U u hu huReal hU hUper (fun x => (hUdata x).1)
    let Z (z : Fin 3 → ℂ) : Matrix ι (Fin (r + 1)) ℂ :=
      Matrix.of (fun i j => e (U' j z) i)
    have hZPer (z : Fin 3 → ℂ) (k : Fin 3) :
        Z (Function.update z k (z k + 2 * Real.pi)) = Z z := by
      ext i j
      simp only [Z, Matrix.of_apply, hu'Per]
    obtain ⟨hpX, hpY, hpZ⟩ := periodic_unit_momentum Z hZPer
    have hZcont : Continuous (fun p => Z (wannierGappedMomentum p)) := by
      have hZentry (i : ι) (j : Fin (r + 1)) : ContinuousOn (fun z => Z z i j) u' := by
        have he : Continuous (fun w : W => e w i) :=
          ((ContinuousLinearMap.proj i).comp e.toLinearMap.toContinuousLinearMap).continuous
        exact he.comp_continuousOn (hu'Hol j).continuousOn
      exact continuous_matrix fun i j => (hZentry i j).comp_continuous unit_momentum_contDiff.continuous
        (fun p => by obtain ⟨x, hx⟩ := unit_momentum_real p; rw [hx]; exact hu'Real x)
    obtain ⟨v, hv⟩ := hilbert_descend_three_periodic _ hZcont hpX hpY hpZ
    apply hContIff.mpr
    refine ⟨v, fun p => ?_⟩
    obtain ⟨x, hx⟩ := unit_momentum_real p
    let z : Fin 3 → ℂ := fun j => x j
    have hOrt := orthonormal_iff_ite.mp (hu'Frame x).1
    have hSpan : Submodule.span ℂ (range (fun j => U' j z)) = (Q z).toLinearMap.range :=
      (hu'Frame x).2.trans (hUdata x).2
    change (v (wannierUnitThreeTorus p))ᴴ * v (wannierUnitThreeTorus p) = 1 ∧
      R p * v (wannierUnitThreeTorus p) = v (wannierUnitThreeTorus p)
    rw [hv p, show R p = H z from congrArg H hx, hx]
    constructor
    · ext i j
      have he := b.repr.inner_map_map (U' i z) (U' j z)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at he
      simpa [Z, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
        Matrix.one_apply, e, b.coe_toBasis_repr_apply, Pi.star_apply, Complex.star_def, mul_comm] using he.trans (hOrt i j)
    · ext i j
      have hj : U' j z ∈ (Q z).toLinearMap.range := by
        rw [← hSpan]
        exact Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨w, hw⟩ := hj
      change Q z w = U' j z at hw
      have hj' : Q z (U' j z) = U' j z := by
        rw [← hw]
        exact congrArg (fun T : W →L[ℂ] W => T w) (hFacts x).2.1
      have he := congrFun ((hMul z (U' j z)).trans (congrArg e hj')) i
      exact he


/-- Compactness of a real fundamental cell supplies a finite compression.
The resulting flux criterion requires no externally chosen compression. -/
theorem wannier_hilbert_localization_finite_flux_criterion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    : ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
          ‖P z * (1 - W.starProjection) * P z‖ < 1) ∧
        (WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W b (P (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) P s) := by
  let C : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1)
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let Q (p : ℝ × (ℝ × ℝ)) := P (wannierGappedMomentum p)
  let F (p : C) := Q p.val
  have hQ : Continuous Q := hHol.continuousOn.comp_continuous unit_momentum_contDiff.continuous
    (fun p => by obtain ⟨x, hx⟩ := unit_momentum_real p; rw [hx]; exact hReal x)
  have hF : Continuous F := hQ.comp continuous_subtype_val
  have hData (p : C) : F p * F p = F p ∧ IsSelfAdjoint (F p) ∧
      Module.finrank ℂ (F p).toLinearMap.range = r + 1 := by
    obtain ⟨x, hx⟩ := unit_momentum_real p.val
    have he : F p = P (fun j => (x j : ℂ)) := by
      change P (wannierGappedMomentum p.val) = _
      rw [hx]
    rw [he]
    exact hFiber x
  have hFinite (p : C) : FiniteDimensional ℂ (F p).toLinearMap.range :=
    Module.finite_of_finrank_pos (by rw [(hData p).2.2]; omega)
  obtain ⟨W, hW, _, _, _, _, _, _, _, hDef, _, _⟩ :=
    wannier_compact_hilbert_projector_finite_reduction F hF
      (fun p => (hData p).1) (fun p => (hData p).2.1) hFinite
  letI : FiniteDimensional ℂ W := hW
  let b := stdOrthonormalBasis ℂ W
  obtain ⟨hX, hY, hZ⟩ := periodic_unit_momentum P hPer
  have hReduce (p : ℝ × (ℝ × ℝ)) : Q (Int.fract p.1, Int.fract p.2.1, Int.fract p.2.2) = Q p := by
    calc
      _ = Q (p.1, Int.fract p.2.1, Int.fract p.2.2) := by
        simpa only [Q, Int.fract, zsmul_eq_mul, mul_one] using
          ((hX (Int.fract p.2.1) (Int.fract p.2.2)).zsmul ⌊p.1⌋).sub_eq p.1
      _ = Q (p.1, p.2.1, Int.fract p.2.2) := by
        simpa only [Q, Int.fract, zsmul_eq_mul, mul_one] using
          ((hY p.1 (Int.fract p.2.2)).zsmul ⌊p.2.1⌋).sub_eq p.2.1
      _ = Q p := by
        simpa only [Q, Int.fract, zsmul_eq_mul, mul_one, Prod.eta] using
          ((hZ p.1 p.2.1).zsmul ⌊p.2.2⌋).sub_eq p.2.2
  have hDefect (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      ‖P z * (1 - W.starProjection) * P z‖ < 1 := by
    let p : ℝ × (ℝ × ℝ) := (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi))
    let q : C := ⟨(Int.fract p.1, Int.fract p.2.1, Int.fract p.2.2),
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩⟩
    have hp : wannierGappedMomentum p = fun j => (x j : ℂ) := by
      funext j
      have hT : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      fin_cases j <;> simp [p, wannierGappedMomentum, mul_div_cancel₀, hT,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have he : F q = P (fun j => (x j : ℂ)) := (hReduce p).trans (congrArg P hp)
    simpa only [he] using hDef q
  exact ⟨W, hW, b, hDefect,
    wannier_hilbert_localization_iff_compressed_flux_zero P s hs hReal hHol hPer hFiber W b hDefect⟩

/-- Simultaneous vanishing of the compressed face fluxes is independent
of the admissible finite compression and the orthonormal coordinates. -/
theorem wannier_hilbert_compressed_flux_vanishing_independent
    {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {r : ℕ}
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hPer : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1)
    (W₁ W₂ : Submodule ℂ E) [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (b₁ : OrthonormalBasis ι ℂ W₁) (b₂ : OrthonormalBasis κ ℂ W₂)
    (hD₁ : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W₁.starProjection) * P z‖ < 1)
    (hD₂ : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      ‖P z * (1 - W₂.starProjection) * P z‖ < 1) :
    WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W₁ b₁ (P (wannierGappedMomentum p))) ↔
      WannierThreeFaceFluxZero (fun p => wannierHilbertCompressedMatrix W₂ b₂ (P (wannierGappedMomentum p))) := by
  have h₁ := wannier_hilbert_localization_iff_compressed_flux_zero P s hs hReal hHol hPer hFiber W₁ b₁ hD₁
  have h₂ := wannier_hilbert_localization_iff_compressed_flux_zero P s hs hReal hHol hPer hFiber W₂ b₂ hD₂
  exact h₁.trans h₂.symm

private def hilbertAngularDrop (z : Fin 3 → ℂ) : ℂ × ℂ := (z 0, z 1)

private def hilbertAngularSlice (p : ℂ × ℂ) : Fin 3 → ℂ := ![p.1, p.2, 0]

private lemma analytic_hilbertAngularDrop (z : Fin 3 → ℂ) : AnalyticAt ℂ hilbertAngularDrop z :=
  ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z).prod
    ((ContinuousLinearMap.proj (R := ℂ) 1).analyticAt z)

private lemma differentiable_hilbertAngularDrop : Differentiable ℂ hilbertAngularDrop :=
  fun z => (analytic_hilbertAngularDrop z).differentiableAt

private lemma differentiable_hilbertAngularSlice : Differentiable ℂ hilbertAngularSlice := by
  intro p
  apply differentiableAt_pi.mpr
  intro j
  fin_cases j
  · exact differentiableAt_fst
  · exact differentiableAt_snd
  · exact differentiableAt_const _

private lemma hilbertAngularDrop_periodic {E : Type*} (F : ℂ × ℂ → E)
    (hX : ∀ y, Function.Periodic (fun x => F (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => F (x, y)) (2 * Real.pi : ℂ))
    (z : Fin 3 → ℂ) (j : Fin 3) :
    F (hilbertAngularDrop (Function.update z j (z j + 2 * Real.pi))) = F (hilbertAngularDrop z) := by
  fin_cases j
  · simpa [hilbertAngularDrop] using hX (z 1) (z 0)
  · simpa [hilbertAngularDrop] using hY (z 0) (z 1)
  · simp [hilbertAngularDrop]

private lemma hilbertStripCoeff_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (v : E) :
    wannierHilbertStripCoeff (fun _ => v) 0 = v := by
  have hT : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  simp only [wannierHilbertStripCoeff, Int.cast_zero, zero_mul, Complex.exp_zero, one_smul,
    intervalIntegral.integral_const, sub_zero]
  rw [← Complex.coe_smul (2 * Real.pi), smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, inv_mul_cancel₀ hT, one_smul]

private lemma hilbert_extend_frame_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (V : Fin r → ℂ × ℂ → E) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hX : ∀ j y, Function.Periodic (fun x => V j (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ j x, Function.Periodic (fun y => V j (x, y)) (2 * Real.pi : ℂ))
    (hHol : ∀ j, DifferentiableOn ℂ (V j) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
      ‖wannierHilbertThreeDimensionalCoeff (fun x y _ => V j (x, y)) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  let drop (z : ℂ × (ℂ × ℂ)) := (z.1, z.2.1)
  have hd : Differentiable ℂ drop :=
    differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd)
  exact wannier_hilbert_three_dimensional_frame_decay (fun j => V j ∘ drop)
    (drop ⁻¹' s) (hs.preimage hd.continuous) (fun x y _ => hReal x y)
    (fun j y _ => hX j y) (fun j x _ => hY j x) (fun _ _ _ _ => rfl)
    (fun j => (hHol j).comp hd.differentiableOn (fun _ hz => hz))

private lemma hilbert_localization_extend_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : ℕ)
    (P : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) :
    WannierHilbertThreeDimensionalLocalization r (P ∘ hilbertAngularDrop) (hilbertAngularDrop ⁻¹' s) ↔
      WannierHilbertTwoDimensionalLocalization r P s := by
  constructor
  · rintro ⟨V, t, _, _, ht, htSub, htReal, htHol, htPer, hFrame, _, _, _⟩
    let U (j : Fin r) (p : ℂ × ℂ) := V j (hilbertAngularSlice p)
    let u := hilbertAngularSlice ⁻¹' t
    have hu : IsOpen u := ht.preimage differentiable_hilbertAngularSlice.continuous
    have hSub : u ⊆ s := fun p hp => by
      have he : hilbertAngularDrop (hilbertAngularSlice p) ∈ s := htSub hp
      simpa [hilbertAngularDrop, hilbertAngularSlice, Prod.eta] using he
    have hSlice (x y : ℝ) : hilbertAngularSlice (x, y) = fun j => ((![x, y, 0] : Fin 3 → ℝ) j : ℂ) := by
      funext j
      fin_cases j <;> rfl
    have hReal (x y : ℝ) : ((x : ℂ), (y : ℂ)) ∈ u := by
      change hilbertAngularSlice (x, y) ∈ t
      rw [hSlice]
      exact htReal ![x, y, 0]
    have hHol (j : Fin r) : DifferentiableOn ℂ (U j) u :=
      (htHol j).comp differentiable_hilbertAngularSlice.differentiableOn (fun _ hp => hp)
    have hX (j : Fin r) (y : ℂ) : Function.Periodic (fun x => U j (x, y)) (2 * Real.pi : ℂ) := by
      intro x
      have he : hilbertAngularSlice (x + 2 * Real.pi, y) = Function.update
          (hilbertAngularSlice (x, y)) 0 (hilbertAngularSlice (x, y) 0 + 2 * Real.pi) := by
        funext k
        fin_cases k <;> simp [hilbertAngularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact (congrArg (V j) he).trans (htPer j _ _)
    have hY (j : Fin r) (x : ℂ) : Function.Periodic (fun y => U j (x, y)) (2 * Real.pi : ℂ) := by
      intro y
      have he : hilbertAngularSlice (x, y + 2 * Real.pi) = Function.update
          (hilbertAngularSlice (x, y)) 1 (hilbertAngularSlice (x, y) 1 + 2 * Real.pi) := by
        funext k
        fin_cases k <;> simp [hilbertAngularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact (congrArg (V j) he).trans (htPer j _ _)
    obtain ⟨a, M, ha, hM, hDecay⟩ := hilbert_extend_frame_decay U u hu hReal hX hY hHol
    refine ⟨U, u, a, M, hu, hSub, hReal, hHol, hX, hY, ?_, ha, hM, ?_⟩
    · intro x y
      simpa only [U, hSlice, Function.comp_apply, hilbertAngularDrop,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hFrame ![x, y, 0]
    · intro j m n
      simpa only [wannierHilbertThreeDimensionalCoeff, hilbertStripCoeff_const_zero,
        wannierHilbertTwoDimensionalCoeff, Int.cast_zero, abs_zero, add_zero] using hDecay j m n 0
  · rintro ⟨U, u, _, _, hu, huSub, huReal, huHol, hX, hY, hFrame, _, _, _⟩
    obtain ⟨a, M, ha, hM, hDecay⟩ := hilbert_extend_frame_decay U u hu huReal hX hY huHol
    exact ⟨fun j => U j ∘ hilbertAngularDrop, hilbertAngularDrop ⁻¹' u, a, M,
      hu.preimage differentiable_hilbertAngularDrop.continuous, fun _ hz => huSub hz,
      fun x => huReal (x 0) (x 1),
      fun j => (huHol j).comp differentiable_hilbertAngularDrop.differentiableOn (fun _ hz => hz),
      fun j => hilbertAngularDrop_periodic (U j) (hX j) (hY j),
      fun x => hFrame (x 0) (x 1), ha, hM, fun j m n l => hDecay j m n l⟩

private lemma fderiv_ignores_second_coordinate (g : ℝ → ℂ) (k : ℝ × ℝ) :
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

private lemma flux_zero_of_ignored_coordinate {ι : Type*} [Fintype ι]
    (G : ℝ → Matrix ι ι ℂ) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (fun p : ℝ × ℝ => G p.1) (1, 0) (0, 1) k) = 0 := by
  have hd (k : ℝ × ℝ) :
      wannierProjectorDerivative (fun p : ℝ × ℝ => G p.1) k (0, 1) = 0 := by
    ext i j
    exact fderiv_ignores_second_coordinate (fun x => G x i j) k
  simp only [wannierProjectorTraceCurvature, hd, Matrix.mul_zero, Matrix.zero_mul, sub_self,
    Matrix.trace_zero, Complex.zero_im, integral_zero]

private lemma constant_extension_flux_iff {ι : Type*} [Fintype ι] (P : ℝ × ℝ → Matrix ι ι ℂ) :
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
  · exact fun h => ⟨flux_zero_of_ignored_coordinate (fun a => P (0, a)),
      h, flux_zero_of_ignored_coordinate (fun a => P (a, 0))⟩

/-- A fixed finite-dimensional compression exists for a periodic Hilbert
band in two dimensions, and its single face flux is an exact localization
criterion. -/
theorem wannier_hilbert_two_dimensional_finite_flux_criterion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ P s)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) (2 * Real.pi : ℂ))
    (hFiber : ∀ x y : ℝ, P (x, y) * P (x, y) = P (x, y) ∧ IsSelfAdjoint (P (x, y)) ∧
      Module.finrank ℂ (P (x, y)).toLinearMap.range = r + 1) :
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (∀ x y : ℝ, ‖P (x, y) * (1 - W.starProjection) * P (x, y)‖ < 1) ∧
        ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun k => wannierHilbertCompressedMatrix W b (P (↑(2 * Real.pi * k.1), ↑(2 * Real.pi * k.2))))
          (1, 0) (0, 1) k) = 0 ↔ WannierHilbertTwoDimensionalLocalization (r + 1) P s) := by
  let Q := P ∘ hilbertAngularDrop
  let t := hilbertAngularDrop ⁻¹' s
  have ht : IsOpen t := hs.preimage differentiable_hilbertAngularDrop.continuous
  have htReal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ t := hReal (x 0) (x 1)
  have hQ : AnalyticOnNhd ℂ Q t := fun z hz =>
    (hHol (hilbertAngularDrop z) hz).comp (analytic_hilbertAngularDrop z)
  obtain ⟨W, hW, b, hDef, hFlux⟩ :=
    wannier_hilbert_localization_finite_flux_criterion (r := r) Q t ht htReal hQ
      (hilbertAngularDrop_periodic P hX hY) (fun x => hFiber (x 0) (x 1))
  letI : FiniteDimensional ℂ W := hW
  let F (p : ℝ × ℝ) := wannierHilbertCompressedMatrix W b
    (P (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2)))
  refine ⟨W, hW, b, fun x y => hDef ![x, y, 0], ?_⟩
  exact (constant_extension_flux_iff F).symm.trans
    (hFlux.trans (hilbert_localization_extend_iff (r + 1) P s))

end Coelestis.SolidElectronic
