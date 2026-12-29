import Coelestis.SolidElectronic.WannierGenericConstantSection

/-!
# BS-15 · Composite Wannier localization and three face fluxes

For a continuous full frame and a smooth codimension-one partial
frame, the adjugate of the padded overlap matrix supplies the missing
continuous unit vector. Curvature additivity transfers the face fluxes
to this residual line, where the continuous rank-one criterion applies.

This proves the finite-dimensional three-dimensional criterion of
Brouder et al., https://doi.org/10.1103/physrevlett.98.046402, with the
projection and holomorphic extension hypotheses stated explicitly.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

private lemma descend_composite_periodic_frame {E : Type*} [TopologicalSpace E]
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

private noncomputable def paddedOverlap {r : ℕ}
    (D : Matrix (Fin r) (Fin (r + 1)) ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun i j => Fin.cases 0 (fun k => D k j) i

private noncomputable def overlapComplement {r : ℕ}
    (D : Matrix (Fin r) (Fin (r + 1)) ℂ) : Fin (r + 1) → ℂ :=
  (paddedOverlap D).adjugate.col 0

/-- Padding a surjective coisometry with a zero row recovers a normalized
kernel vector as the first column of its adjugate. -/
private lemma overlapComplement_spec {r : ℕ}
    (D : Matrix (Fin r) (Fin (r + 1)) ℂ) (hD : D * Dᴴ = 1) :
    let e := overlapComplement D
    (∑ j, conj (e j) * e j) = 1 ∧ D *ᵥ e = 0 := by
  let S := paddedOverlap D
  let v : Fin (r + 1) → ℂ := Fin.cases 0 fun _ => 1
  have hS : S * Sᴴ = Matrix.diagonal v := by
    ext i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp [S, paddedOverlap, v, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · rw [Matrix.diagonal_apply_ne v (Fin.succ_ne_zero b).symm]
        simp [S, paddedOverlap, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp [S, paddedOverlap, v, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ => M a b) hD
        by_cases hab : a = b
        · subst b
          simpa [S, paddedOverlap, v, Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        · have hs : a.succ ≠ b.succ := fun he => hab (Fin.succ_injective r he)
          simpa [S, paddedOverlap, v, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            hab, hs] using h
  have hDet : S.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 fun _ => rfl
  have hKernel : S *ᵥ overlapComplement D = 0 := by
    change S *ᵥ S.adjugate.col 0 = 0
    rw [← Matrix.col_mul_eq_mulVec_col, Matrix.mul_adjugate, hDet, zero_smul] <;> rfl
  have hGram : S.adjugateᴴ * S.adjugate = (Matrix.diagonal v).adjugate := by
    rw [Matrix.adjugate_conjTranspose, ← Matrix.adjugate_mul_distrib, hS]
  refine ⟨?_, ?_⟩
  · have hn := congrArg (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ => M 0 0) hGram
    have hProd : (∏ j ∈ Finset.univ.erase (0 : Fin (r + 1)), v j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      revert hj
      refine Fin.cases ?_ (fun _ _ => rfl) j
      exact fun hj₀ => ((Finset.mem_erase.mp hj₀).1 rfl).elim
    simpa only [overlapComplement, S, Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.adjugate_diagonal, Matrix.diagonal_apply_eq, hProd] using hn
  · funext i
    exact congrFun hKernel i.succ

private lemma continuous_overlapComplement {X : Type*} [TopologicalSpace X] {r : ℕ}
    (D : X → Matrix (Fin r) (Fin (r + 1)) ℂ) (hD : Continuous D) :
    Continuous (fun q => overlapComplement (D q)) := by
  have hS : Continuous (fun q => paddedOverlap (D q)) := by
    apply continuous_matrix
    intro i j
    refine Fin.cases continuous_const (fun k => hD.matrix_elem k j) i
  exact continuous_pi fun i => hS.matrix_adjugate.matrix_elem i 0

private lemma projector_fixes_range_vector {ι : Type*} [Fintype ι] {r : ℕ}
    (P : Matrix ι ι ℂ) (F : Matrix ι (Fin r) ℂ)
    (hIdem : P * P = P) (hRange : F.mulVecLin.range ≤ P.mulVecLin.range) :
    P * F = F := by
  ext i j
  have hj : F.col j ∈ F.mulVecLin.range := by
    refine ⟨Pi.single j 1, ?_⟩
    change F *ᵥ Pi.single j 1 = F.col j
    exact Matrix.mulVec_single_one F j
  obtain ⟨v, hv⟩ := hRange hj
  change P *ᵥ v = F.col j at hv
  have he : P *ᵥ F.col j = F.col j := by
    rw [← hv, Matrix.mulVec_mulVec, hIdem]
  have hCol : (P * F).col j = F.col j := Matrix.col_mul_eq_mulVec_col.trans he
  exact congrFun hCol i

private lemma frame_range_of_rank {ι : Type*} [Fintype ι] {r : ℕ}
    (P : Matrix ι ι ℂ) (F : Matrix ι (Fin r) ℂ)
    (hRank : P.rank = r) (hF : Fᴴ * F = 1) (hFix : P * F = F) :
    F.mulVecLin.range = P.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro v ⟨w, rfl⟩
    refine ⟨F *ᵥ w, ?_⟩
    change P *ᵥ (F *ᵥ w) = F *ᵥ w
    rw [Matrix.mulVec_mulVec, hFix]
  · have hInv : Function.LeftInverse (fun v : ι → ℂ => Fᴴ *ᵥ v) F.mulVecLin := by
      intro w
      change Fᴴ *ᵥ (F *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, hF, Matrix.one_mulVec]
    rw [Matrix.finrank_range_mulVecLin, hRank, LinearMap.finrank_range_of_inj hInv.injective,
      Module.finrank_pi, Fintype.card_fin]

private lemma coisometry_of_frames {ι : Type*} [Fintype ι] {r : ℕ}
    (P : Matrix ι ι ℂ) (U : Matrix ι (Fin r) ℂ) (V : Matrix ι (Fin (r + 1)) ℂ)
    (hRank : P.rank = r + 1) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hPU : P * U = U) (hPV : P * V = V) :
    (Uᴴ * V) * (Uᴴ * V)ᴴ = 1 := by
  have hRange := frame_range_of_rank P V hRank hV hPV
  have hBack : V * (Vᴴ * U) = U := by
    ext i j
    have hj : U.col j ∈ P.mulVecLin.range := by
      refine ⟨U.col j, ?_⟩
      change P *ᵥ U.col j = U.col j
      rw [← Matrix.col_mul_eq_mulVec_col, hPU]
    rw [← hRange] at hj
    obtain ⟨w, hw⟩ := hj
    change V *ᵥ w = U.col j at hw
    have he : V *ᵥ (Vᴴ *ᵥ U.col j) = U.col j := by
      rw [← hw, Matrix.mulVec_mulVec w Vᴴ V, hV, Matrix.one_mulVec]
    change (V * (Vᴴ * U)).col j i = U.col j i
    simp only [Matrix.col_mul_eq_mulVec_col]
    exact congrFun he i
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, hBack, hU]

private lemma frame_preserves_unit_norm {ι : Type*} [Fintype ι] {r : ℕ}
    (V : Matrix ι (Fin r) ℂ) (hV : Vᴴ * V = 1) (e : Fin r → ℂ)
    (he : (∑ j, conj (e j) * e j) = 1) :
    (∑ i, conj ((V *ᵥ e) i) * (V *ᵥ e) i) = 1 := by
  let E : Matrix (Fin r) (Fin 1) ℂ := Matrix.of fun i _ => e i
  have hNorm : (V * E)ᴴ * (V * E) = Eᴴ * E := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V,
      hV, Matrix.one_mul]
  have hRight : (Eᴴ * E) 0 0 = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, E, Matrix.of_apply] using he
  have h := (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hNorm).trans hRight
  have hLeft : ∀ i, (V * E) i 0 = (V *ᵥ e) i := fun _ => rfl
  rw [Matrix.mul_apply] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, hLeft] using h

private theorem residual_line_has_continuous_unit_section {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hRank : ∀ p, (P p).rank = r + 1)
    (u : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin r) ℂ))
    (v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin (r + 1)) ℂ))
    (hU : ∀ p, let U := u (wannierUnitThreeTorus p)
      Uᴴ * U = 1 ∧ P p * U = U)
    (hV : ∀ p, let V := v (wannierUnitThreeTorus p)
      Vᴴ * V = 1 ∧ P p * V = V) :
    WannierThreeDimensionalUnitSection
      (fun p => P p - u (wannierUnitThreeTorus p) * (u (wannierUnitThreeTorus p))ᴴ) := by
  let D (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := (u q)ᴴ * v q
  let e (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := overlapComplement (D q)
  have he : Continuous e := continuous_overlapComplement D (u.continuous.matrix_conjTranspose.matrix_mul v.continuous)
  let f (q : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := v q *ᵥ e q
  refine ⟨⟨f, v.continuous.matrix_mulVec he⟩, ?_⟩
  intro x _ y _ z _
  let p : ℝ × (ℝ × ℝ) := (x, y, z)
  let q := wannierUnitThreeTorus p
  have hD : D q * (D q)ᴴ = 1 :=
    coisometry_of_frames (P p) (u q) (v q) (hRank p) (hU p).1 (hV p).1 (hU p).2 (hV p).2
  have hComp := overlapComplement_spec (D q) hD
  change (∑ i, conj (f q i) * f q i) = 1 ∧ (P p - u q * (u q)ᴴ) *ᵥ f q = f q
  refine ⟨frame_preserves_unit_norm (v q) (hV p).1 (e q) hComp.1, ?_⟩
  have hFix : P p *ᵥ f q = f q := by
    dsimp only [f]
    rw [Matrix.mulVec_mulVec, (hV p).2]
  have hAdj : (u q)ᴴ *ᵥ f q = 0 := by
    dsimp only [f]
    rw [Matrix.mulVec_mulVec]
    exact hComp.2
  rw [Matrix.sub_mulVec, hFix, ← Matrix.mulVec_mulVec, hAdj, Matrix.mulVec_zero, sub_zero]

/-- On the real torus, a continuous full orthonormal frame exists
exactly when the three coordinate trace fluxes vanish. -/
theorem wannier_composite_zero_face_flux_iff_continuous_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1) :
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      ∃ v : C(UnitAddCircle × (UnitAddCircle × UnitAddCircle), Matrix ι (Fin (r + 1)) ℂ),
      ∀ p, let V := v (wannierUnitThreeTorus p)
        Vᴴ * V = 1 ∧ P p * V = V := by
  constructor
  · rintro ⟨hFluxX, hFluxY, hFluxZ⟩
    exact wannier_composite_section_of_zero_face_flux P hSmooth hRank hHerm hIdem
      hPerX hPerY hPerZ hFluxX hFluxY hFluxZ
  · rintro ⟨v, hv⟩
    obtain ⟨U, hUSmooth, hUX, hUY, hUZ, hU⟩ :=
      wannier_periodic_projector_has_smooth_partial_frame r P hSmooth hRank hHerm hIdem hPerX hPerY hPerZ
    obtain ⟨u, hu⟩ := descend_composite_periodic_frame U hUSmooth.continuous hUX hUY hUZ
    have hU' (p : ℝ × (ℝ × ℝ)) : let F := u (wannierUnitThreeTorus p)
        Fᴴ * F = 1 ∧ P p * F = F := by
      simpa only [hu p] using hU p
    let A (p : ℝ × (ℝ × ℝ)) := U p * (U p)ᴴ
    let B (p : ℝ × (ℝ × ℝ)) := P p - A p
    have hV : WannierThreeDimensionalUnitSection B := by
      have he : (fun p => P p - u (wannierUnitThreeTorus p) * (u (wannierUnitThreeTorus p))ᴴ) = B := by
        funext p
        simp only [hu p, B, A]
      rw [← he]
      exact residual_line_has_continuous_unit_section P hRank u v hU' hv
    have hUE (i : ι) (j : Fin r) : ContDiff ℝ 2 (fun p => U p i j) :=
      (contDiff_pi.mp ((contDiff_pi.mp hUSmooth) i)) j
    have hPE (i j : ι) : ContDiff ℝ 2 (fun p => P p i j) :=
      (contDiff_pi.mp ((contDiff_pi.mp hSmooth) i)) j
    have hBE (i j : ι) : ContDiff ℝ 2 (fun p => B p i j) := by
      apply (hPE i j).sub
      change ContDiff ℝ 2 (fun p => ∑ k, U p i k * conj (U p j k))
      exact ContDiff.sum fun k _ => (hUE i k).mul (Complex.conjCLE.contDiff.comp (hUE j k))
    have hBSmooth : ContDiff ℝ 2 B := contDiff_pi.mpr fun i => contDiff_pi.mpr (hBE i)
    have hBlock (p : ℝ × (ℝ × ℝ)) := wannier_orthogonal_rank_one_remainder (P p) (U p)
      (hHerm p) (hIdem p) (hRank p) (hU p).1 (hU p).2
    have hBX (y z : ℝ) : Function.Periodic (fun x => B (x, y, z)) 1 :=
      fun x => by simp only [B, A, hPerX y z x, hUX y z x]
    have hBY (x z : ℝ) : Function.Periodic (fun y => B (x, y, z)) 1 :=
      fun y => by simp only [B, A, hPerY x z y, hUY x z y]
    have hBZ (x y : ℝ) : Function.Periodic (fun z => B (x, y, z)) 1 :=
      fun z => by simp only [B, A, hPerZ x y z, hUZ x y z]
    have h0 (h : ℝ × ℝ → ℝ × (ℝ × ℝ)) (hh : ContDiff ℝ 2 h)
        (hx : ∀ y, U (h (0, y)) = U (h (1, y))) (hy : ∀ x, U (h (x, 0)) = U (h (x, 1))) :
        (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun p => B (h p)) (1, 0) (0, 1) k) =
        ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
          (fun p => P (h p)) (1, 0) (0, 1) k :=
      wannier_remainder_face_flux_eq (P ∘ h) (U ∘ h) (hSmooth.comp hh) (hUSmooth.comp hh)
        (fun p => hHerm (h p)) (fun p => hIdem (h p)) (fun p => hRank (h p))
        (fun p => (hU (h p)).1) (fun p => (hU (h p)).2) hx hy
    let h₁ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (0, p)
    let h₂ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, p.2, 0)
    let h₃ (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1, 0, p.2)

    obtain ⟨hFluxX, hFluxY, hFluxZ⟩ :=
      (wannier_rank_one_three_dimensional_flux_zero_iff_unit_section B hBSmooth
        (fun p => (hBlock p).2.2.1) (fun p => (hBlock p).1)
        (fun p => (hBlock p).2.1) hBX hBY hBZ).mpr hV
    refine ⟨?_, ?_, ?_⟩
    · exact (h0 h₁ (contDiff_const.prodMk contDiff_id)
        (fun y => (hUY 0 y).eq.symm) (fun x => (hUZ 0 x).eq.symm)).symm.trans hFluxX
    · exact (h0 h₂ (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
        (fun y => (hUX y 0).eq.symm) (fun x => (hUY x 0).eq.symm)).symm.trans hFluxY
    · exact (h0 h₃ (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
        (fun y => (hUX 0 y).eq.symm) (fun x => (hUZ x 0).eq.symm)).symm.trans hFluxZ

/-- For a compatible holomorphic extension of a periodic projector,
exponentially localized composite Wannier coefficients exist exactly
when the three coordinate trace fluxes vanish. -/
theorem wannier_composite_zero_face_flux_iff_localization {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × (ℝ × ℝ) → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hPerX : ∀ y z, Function.Periodic (fun x => P (x, y, z)) 1)
    (hPerY : ∀ x z, Function.Periodic (fun y => P (x, y, z)) 1)
    (hPerZ : ∀ x y, Function.Periodic (fun z => P (x, y, z)) 1)
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hCompat : ∀ x : Fin 3 → ℝ,
      P (x 0 / (2 * Real.pi), x 1 / (2 * Real.pi), x 2 / (2 * Real.pi)) = H (fun j => x j)) :
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => P (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
      ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin (r + 1)) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ i k, DifferentiableOn ℂ (fun z => V z i k) t) ∧
      (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
      (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
        (V (fun j => x j)).mulVecLin.range = (H (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  constructor
  · rintro ⟨hFluxX, hFluxY, hFluxZ⟩
    exact wannier_composite_localization_of_zero_face_flux P hSmooth hRank hHerm hIdem
      hPerX hPerY hPerZ hFluxX hFluxY hFluxZ H s hs hReal hHol hPer hCompat
  · rintro ⟨V, t, _, _, _, _, htReal, hVhol, hVper, hVframe, _, _, _⟩
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := by dsimp [T]; positivity
    let x (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ := ![T * p.1, T * p.2.1, T * p.2.2]
    let z (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℂ := fun j => x p j
    have hz : Continuous z := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)
      · exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.comp continuous_snd))
      · exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_snd.comp continuous_snd))
    have hVCont : Continuous (fun p => V (z p)) :=
      continuous_matrix fun i j => (hVhol i j).continuousOn.comp_continuous hz (fun p => htReal (x p))
    have hX (y w : ℝ) : Function.Periodic (fun p => V (z (p, y, w))) 1 := by
      intro p
      have hUpdate : z (p + 1, y, w) =
          Function.update (z (p, y, w)) 0 (z (p, y, w) 0 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [z, x, T, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change V (z (p + 1, y, w)) = V (z (p, y, w))
      rw [hUpdate, hVper]
    have hY (p w : ℝ) : Function.Periodic (fun y => V (z (p, y, w))) 1 := by
      intro y
      have hUpdate : z (p, y + 1, w) =
          Function.update (z (p, y, w)) 1 (z (p, y, w) 1 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [z, x, T, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change V (z (p, y + 1, w)) = V (z (p, y, w))
      rw [hUpdate, hVper]
    have hZ (p y : ℝ) : Function.Periodic (fun w => V (z (p, y, w))) 1 := by
      intro w
      have hUpdate : z (p, y, w + 1) =
          Function.update (z (p, y, w)) 2 (z (p, y, w) 2 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [z, x, T, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change V (z (p, y, w + 1)) = V (z (p, y, w))
      rw [hUpdate, hVper]
    obtain ⟨v, hv⟩ := descend_composite_periodic_frame (fun p => V (z p)) hVCont hX hY hZ
    apply (wannier_composite_zero_face_flux_iff_continuous_frame P hSmooth hRank hHerm hIdem
      hPerX hPerY hPerZ).mpr
    refine ⟨v, fun p => ?_⟩
    change (v (wannierUnitThreeTorus p))ᴴ * v (wannierUnitThreeTorus p) = 1 ∧
      P p * v (wannierUnitThreeTorus p) = v (wannierUnitThreeTorus p)
    rw [hv p]
    have hP : P p = H (z p) := by
      have he := hCompat (x p)
      change P (T * p.1 / T, T * p.2.1 / T, T * p.2.2 / T) = H (z p) at he
      simpa only [mul_div_cancel_left₀ _ hT.ne', Prod.eta] using he
    refine ⟨(hVframe (x p)).1, projector_fixes_range_vector (P p) (V (z p)) (hIdem p) ?_⟩
    rw [hP]
    exact (hVframe (x p)).2.le

end Coelestis.SolidElectronic
