import Coelestis.SolidElectronic.WannierHilbertFiniteReduction
import Coelestis.SolidElectronic.WannierThreeDimensionalLocalization
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# BS-15 · Holomorphic lifting and normalization of Bloch frames

The Neumann inverse from finite-dimensional compression is holomorphic
near the real momenta. The inverse identifies each compressed fiber with
its Hilbert-space fiber. A reflected inner product gives a holomorphic
version of Gram–Schmidt whose real values are the usual normalized frame.

For the analytic-frame formulation of localization see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate ComplexOrder InnerProduct Interval

namespace Coelestis.SolidElectronic

/-- The analytic formula for undoing orthogonal compression on a fiber. -/
noncomputable def wannierHilbertInverseCompression {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (P : E →L[ℂ] E) : W →L[ℂ] E :=
  Ring.inverse (1 - P * (1 - W.starProjection) * P) ∘L (P ∘L W.subtypeL)

/-- Bochner-valued Wannier coefficients with the positive angular phase. -/
noncomputable def wannierHilbertStripCoeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (u : ℂ → E) (m : ℤ) : E :=
  (2 * (Real.pi : ℂ))⁻¹ •
    (∫ x : ℝ in 0..(2 * Real.pi), Complex.exp ((m : ℂ) * I * x) • u x)

/-- The three angular Fourier integrations in the Hilbert norm. -/
noncomputable def wannierHilbertThreeDimensionalCoeff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (U : ℂ → ℂ → ℂ → E) (m n l : ℤ) : E :=
  wannierHilbertStripCoeff (fun z => wannierHilbertStripCoeff
    (fun y => wannierHilbertStripCoeff (fun x => U x y z) m) n) l

private noncomputable def reflectedInner {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : (d → ℂ) → E) (z : d → ℂ) : ℂ :=
  inner ℂ (f (star z)) (g z)

private lemma reflectedInner_differentiableOn {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f g : (d → ℂ) → E) (s : Set (d → ℂ)) (hs : IsOpen s) (hStar : ∀ z ∈ s, star z ∈ s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (reflectedInner f g) s := by
  intro z hz
  have hfd := (hf (star z) (hStar z hz)).differentiableAt (hs.mem_nhds (hStar z hz))
  have hRef : DifferentiableAt ℂ (fun w => innerSL ℂ (f (star w))) z :=
    DifferentiableAt.comp_semilinear₂ (innerSL ℂ) (starL ℂ).toContinuousLinearMap hfd
  exact (hRef.clm_apply ((hg z hz).differentiableAt (hs.mem_nhds hz))).differentiableWithinAt

private noncomputable def hilbertResidual {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℕ}
    (U : Fin r → (d → ℂ) → E) (j : Fin r) (z : d → ℂ) : E :=
  U j z - ∑ k : Finset.Iio j,
    (reflectedInner (hilbertResidual U k) (U j) z /
      reflectedInner (hilbertResidual U k) (hilbertResidual U k) z) • hilbertResidual U k z
termination_by j.val
decreasing_by
  all_goals exact (show (k : Fin r) < j from Finset.mem_Iio.mp k.property)

private lemma hilbert_residual_real {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℕ}
    (U : Fin r → (d → ℂ) → E) (x : d → ℝ) (j : Fin r) :
    hilbertResidual U j (fun k => (x k : ℂ)) =
      InnerProductSpace.gramSchmidt ℂ (fun k => U k (fun i => (x i : ℂ))) j := by
  let z : d → ℂ := fun k => x k
  let G := InnerProductSpace.gramSchmidt ℂ (fun k => U k z)
  have hz : star z = z := by funext i; simp [z, Pi.star_apply]
  change hilbertResidual U j z = G j
  induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf with
  | h j ih =>
    have hGS : G j = U j z - ∑ k : Finset.Iio j,
        (inner ℂ (G k) (U j z) / (‖G k‖ : ℂ) ^ 2) • G k := by
      have h := InnerProductSpace.gramSchmidt_def'' ℂ (fun k => U k z) j
      change U j z = G j + _ at h
      rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
      exact eq_sub_iff_add_eq.mpr h.symm
    rw [hilbertResidual, hGS]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have he := ih k (Finset.mem_Iio.mp k.property)
    simp only [reflectedInner, hz, he, inner_self_eq_norm_sq_to_K] <;> rfl

/-- A periodic Hilbert-valued frame with linearly independent real
columns admits a holomorphic normalization with the same real spans. -/
theorem wannier_hilbert_reflected_orthonormalize {d E : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℕ}
    (U : Fin r → (d → ℂ) → E) (s : Set (d → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ j, DifferentiableOn ℂ (U j) s)
    (hPer : ∀ j z k, U j (Function.update z k (z k + 2 * Real.pi)) = U j z)
    (hInd : ∀ x : d → ℝ, LinearIndependent ℂ (fun j => U j (fun k => (x k : ℂ)))) :
    ∃ (V : Fin r → (d → ℂ) → E) (t : Set (d → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      ∀ x : d → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          Submodule.span ℂ (range (fun j => U j (fun k => (x k : ℂ)))) := by
  let G := hilbertResidual U
  let pair (j k : Fin r) := reflectedInner (G j) (G k)
  have hStarReal (x : d → ℝ) : star (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
    funext i
    simp [Pi.star_apply]
  have hPairReal (x : d → ℝ) (j : Fin r) :
      pair j j (fun k => (x k : ℂ)) =
        ((‖G j (fun k => (x k : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    simp only [pair, reflectedInner, hStarReal, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] <;> rfl
  have hPos (x : d → ℝ) (j : Fin r) : 0 < (pair j j (fun k => (x k : ℂ))).re := by
    rw [hPairReal, Complex.ofReal_re]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    change hilbertResidual U j (fun k => (x k : ℂ)) ≠ 0
    rw [hilbert_residual_real]
    exact InnerProductSpace.gramSchmidt_ne_zero j (hInd x)
  let S := s ∩ star ⁻¹' s
  have hS : IsOpen S := hs.inter (hs.preimage continuous_star)
  have hSStar (z : d → ℂ) (hz : z ∈ S) : star z ∈ S :=
    ⟨hz.2, by simpa only [Set.mem_preimage, star_star] using hz.1⟩
  have hRS (x : d → ℝ) : (fun i => (x i : ℂ)) ∈ S := by
    refine ⟨hReal x, ?_⟩
    change star (fun i => (x i : ℂ)) ∈ s
    rw [hStarReal]
    exact hReal x
  have hLocal (j : Fin r) :
      ∃ A : Set (d → ℂ), IsOpen A ∧ A ⊆ S ∧ (∀ x : d → ℝ, (fun i => (x i : ℂ)) ∈ A) ∧
        DifferentiableOn ℂ (G j) A := by
    induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf with
    | h j ih =>
      choose A hA hAS hAR hAH using fun k : Finset.Iio j => ih k (Finset.mem_Iio.mp k.property)
      let B := ⋂ k, A k
      let D := S ∩ (B ∩ star ⁻¹' B)
      have hB : IsOpen B := isOpen_iInter_of_finite hA
      have hD : IsOpen D := hS.inter (hB.inter (hB.preimage continuous_star))
      have hStar (w : d → ℂ) (hw : w ∈ D) : star w ∈ D :=
        ⟨hSStar w hw.1, hw.2.2, by simpa only [Set.mem_preimage, star_star] using hw.2.1⟩
      have hDR (x : d → ℝ) : (fun i => (x i : ℂ)) ∈ D := by
        refine ⟨hRS x, mem_iInter.mpr (fun k => hAR k x), ?_⟩
        change star (fun i => (x i : ℂ)) ∈ B
        rw [hStarReal]
        exact mem_iInter.mpr (fun k => hAR k x)
      have hPrev (k : Finset.Iio j) : DifferentiableOn ℂ (G k) D :=
        (hAH k).mono (fun _ hz => mem_iInter.mp hz.2.1 k)
      have hCol : DifferentiableOn ℂ (U j) D := (hHol j).mono (fun _ hz => hz.1.1)
      have hPair (k : Finset.Iio j) : DifferentiableOn ℂ (pair k k) D :=
        reflectedInner_differentiableOn _ _ D hD hStar (hPrev k) (hPrev k)
      let C := D ∩ ⋂ k : Finset.Iio j, (D ∩ {z | 0 < (pair k k z).re})
      have hC : IsOpen C := hD.inter (isOpen_iInter_of_finite fun k =>
        (hPair k).continuousOn.isOpen_inter_preimage hD
          (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const) continuous_re))
      refine ⟨C, hC, fun _ hz => hz.1.1, fun x =>
        ⟨hDR x, mem_iInter.mpr fun k => ⟨hDR x, hPos x k⟩⟩, ?_⟩
      have hEq' (z : d → ℂ) : G j z = U j z - ∑ k : Finset.Iio j,
          (reflectedInner (G k) (U j) z / pair k k z) • G k z := by
        change hilbertResidual U j z = _
        rw [hilbertResidual]
      rw [funext hEq']
      apply (hCol.mono inter_subset_left).sub
      apply DifferentiableOn.fun_sum
      intro k _
      have hNum := reflectedInner_differentiableOn _ _ D hD hStar (hPrev k) hCol
      have hCD : C ⊆ D := inter_subset_left
      have hDen (z : d → ℂ) (hz : z ∈ C) : pair k k z ≠ 0 :=
        norm_pos_iff.mp ((mem_iInter.mp hz.2 k).2.trans_le (Complex.re_le_norm _))
      have hQuot := (hNum.mono hCD).mul (((hPair k).mono hCD).inv hDen)
      simp only [div_eq_mul_inv]
      exact hQuot.smul ((hPrev k).mono hCD)
  choose A hA hAS hAR hAH using hLocal
  let B := ⋂ j, A j
  let D := S ∩ (B ∩ star ⁻¹' B)
  have hB : IsOpen B := isOpen_iInter_of_finite hA
  have hD : IsOpen D := hS.inter (hB.inter (hB.preimage continuous_star))
  have hStar (z : d → ℂ) (hz : z ∈ D) : star z ∈ D :=
    ⟨hSStar z hz.1, hz.2.2, by simpa only [Set.mem_preimage, star_star] using hz.2.1⟩
  have hDR (x : d → ℝ) : (fun i => (x i : ℂ)) ∈ D := by
    refine ⟨hRS x, mem_iInter.mpr (fun j => hAR j x), ?_⟩
    change star (fun i => (x i : ℂ)) ∈ B
    rw [hStarReal]
    exact mem_iInter.mpr (fun j => hAR j x)
  have hG (j : Fin r) : DifferentiableOn ℂ (G j) D :=
    (hAH j).mono (fun _ hz => mem_iInter.mp hz.2.1 j)
  have hPair (j : Fin r) : DifferentiableOn ℂ (pair j j) D :=
    reflectedInner_differentiableOn _ _ D hD hStar (hG j) (hG j)
  let t := D ∩ ⋂ j : Fin r, (D ∩ {z | 0 < (pair j j z).re})
  have ht : IsOpen t := hD.inter (isOpen_iInter_of_finite fun j =>
    (hPair j).continuousOn.isOpen_inter_preimage hD
      (isOpen_lt (show Continuous (fun _ : ℂ => (0 : ℝ)) from continuous_const) continuous_re))
  let V (j : Fin r) (z : d → ℂ) := (Complex.sqrt (pair j j z))⁻¹ • G j z
  have hV (j : Fin r) : DifferentiableOn ℂ (V j) t := by
    intro z hz
    have hNhds := hD.mem_nhds hz.1
    have hPosZ := (mem_iInter.mp hz.2 j).2
    have hSqrt : DifferentiableAt ℂ (fun w => Complex.sqrt (pair j j w)) z :=
      (Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hPosZ))).fun_comp' z
        ((hPair j z hz.1).differentiableAt hNhds)
    have hNZ : Complex.sqrt (pair j j z) ≠ 0 := by
      rw [Complex.sqrt]
      exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (norm_pos_iff.mp (hPosZ.trans_le (Complex.re_le_norm _))))
    exact ((hSqrt.inv hNZ).smul ((hG j z hz.1).differentiableAt hNhds)).differentiableWithinAt
  have hUpdateStar (z : d → ℂ) (k : d) :
      star (Function.update z k (z k + 2 * Real.pi)) =
        Function.update (star z) k ((star z) k + 2 * Real.pi) := by
    funext i
    by_cases hi : i = k
    · subst i
      have hPeriod : conj (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.conj_ofReal]
      simp only [Pi.star_apply, Complex.star_def, Function.update_self, map_add, hPeriod]
    · simp [Pi.star_apply, Function.update_of_ne hi]
  have hGP (j : Fin r) (z : d → ℂ) (k : d) :
      G j (Function.update z k (z k + 2 * Real.pi)) = G j z := by
    induction j using WellFounded.induction (measure (fun j : Fin r => j.val)).wf generalizing z with
    | h j ih =>
      have he (l : Finset.Iio j) (w : d → ℂ) :
          hilbertResidual U l (Function.update w k (w k + 2 * Real.pi)) = hilbertResidual U l w :=
        ih l (Finset.mem_Iio.mp l.property) w
      change hilbertResidual U j (Function.update z k (z k + 2 * Real.pi)) = hilbertResidual U j z
      conv_lhs => rw [hilbertResidual]
      conv_rhs => rw [hilbertResidual]
      simp only [hPer, reflectedInner, hUpdateStar, he]
  refine ⟨V, t, ht, fun _ hz => hz.1.1.1, fun x => ⟨hDR x, mem_iInter.mpr fun j =>
    ⟨hDR x, hPos x j⟩⟩, hV, ?_, ?_⟩
  · intro j z k
    simp only [V, pair, reflectedInner, hUpdateStar, hGP]
  · intro x
    have he : (fun j => V j (fun k => (x k : ℂ))) =
        InnerProductSpace.gramSchmidtNormed ℂ (fun j => U j (fun k => (x k : ℂ))) := by
      funext j
      have hNonneg : (0 : ℂ) ≤ ((‖G j (fun k => (x k : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        exact Complex.nonneg_iff.mpr
          ⟨by simpa only [Complex.ofReal_re] using sq_nonneg ‖G j (fun k => (x k : ℂ))‖,
           (Complex.ofReal_im _).symm⟩
      change (pair j j (fun k => (x k : ℂ))).sqrt⁻¹ • G j (fun k => (x k : ℂ)) = _
      rw [hPairReal, Complex.sqrt_of_nonneg hNonneg, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
      simp only [G, hilbert_residual_real, InnerProductSpace.gramSchmidtNormed] <;> rfl
    rw [he]
    exact ⟨InnerProductSpace.gramSchmidtNormed_orthonormal (hInd x),
      (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ) _).trans
        (InnerProductSpace.span_gramSchmidt ℂ _)⟩

/-- A frame for the compressed projection lifts to a holomorphic
periodic orthonormal frame for the original Hilbert-space fibers. -/
theorem wannier_hilbert_holomorphic_frame_lift {d E : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (P : (d → ℂ) → E →L[ℂ] E) (U : Fin r → (d → ℂ) → W)
    (s : Set (d → ℂ)) (hs : IsOpen s) (hReal : ∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : DifferentiableOn ℂ P s) (hU : ∀ j, DifferentiableOn ℂ (U j) s)
    (hPper : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hUper : ∀ j z k, U j (Function.update z k (z k + 2 * Real.pi)) = U j z)
    (hFiber : ∀ x : d → ℝ, let z := fun j => (x j : ℂ)
      let A := W.orthogonalProjectionOnto ∘L P z
      let B := wannierHilbertInverseCompression W (P z)
      P z * P z = P z ∧ ‖P z * (1 - W.starProjection) * P z‖ < 1 ∧
      LinearIndependent ℂ (fun j => U j z) ∧
      Submodule.span ℂ (range (fun j => U j z)) = (A ∘L B).toLinearMap.range) :
    ∃ (V : Fin r → (d → ℂ) → E) (t : Set (d → ℂ)),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      ∀ x : d → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          (P (fun k => (x k : ℂ))).toLinearMap.range := by
  let π := W.starProjection
  let D (z : d → ℂ) := P z * (1 - π) * P z
  let c := s ∩ {z | ‖D z‖ < 1}
  let B (z : d → ℂ) := wannierHilbertInverseCompression W (P z)
  let f (j : Fin r) (z : d → ℂ) := B z (U j z)
  have hD : DifferentiableOn ℂ D s :=
    (hP.mul (differentiableOn_const (1 - π))).mul hP
  have hc : IsOpen c := by
    have he : c = s ∩ D ⁻¹' Metric.ball 0 1 := by
      ext z
      simp [c, Metric.mem_ball, dist_zero_right]
    rw [he]
    exact hD.continuousOn.isOpen_inter_preimage hs Metric.isOpen_ball
  have hcReal (x : d → ℝ) : (fun j => (x j : ℂ)) ∈ c := ⟨hReal x, (hFiber x).2.1⟩
  have hInv : DifferentiableOn ℂ (fun z => Ring.inverse (1 - D z)) c := by
    intro z hz
    have hUnit : IsUnit (1 - D z) := (Units.oneSub (D z) hz.2).isUnit
    have he : DifferentiableAt ℂ Ring.inverse (1 - D z) := by
      simpa only [IsUnit.unit_spec] using
        (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) hUnit.unit).differentiableAt
    have hd : DifferentiableAt ℂ (fun w => 1 - D w) z :=
      (((differentiableOn_const (1 : E →L[ℂ] E)).sub hD) z hz.1).differentiableAt
        (hs.mem_nhds hz.1)
    exact (he.comp z hd).differentiableWithinAt
  have hB : DifferentiableOn ℂ B c := by
    exact hInv.clm_comp ((hP.mono inter_subset_left).clm_comp (differentiableOn_const W.subtypeL))
  have hf (j : Fin r) : DifferentiableOn ℂ (f j) c :=
    hB.clm_apply ((hU j).mono inter_subset_left)
  have hfPer (j : Fin r) (z : d → ℂ) (k : d) :
      f j (Function.update z k (z k + 2 * Real.pi)) = f j z := by
    simp only [f, B, hPper, hUper]
  have hLin (x : d → ℝ) : let z := fun j => (x j : ℂ)
      LinearIndependent ℂ (fun j => f j z) ∧
      Submodule.span ℂ (range (fun j => f j z)) = (P z).toLinearMap.range := by
    let z : d → ℂ := fun j => x j
    let A := W.orthogonalProjectionOnto ∘L P z
    let Q := A ∘L B z
    have hIdem : P z * P z = P z := (hFiber x).1
    have hUnit : IsUnit (1 - D z) := (Units.oneSub (D z) (hFiber x).2.1).isUnit
    have hBA : B z ∘L A = P z := by
      have he : (1 - D z) * P z = P z * π * P z := by
        calc
          _ = P z - (P z * (1 - π)) * (P z * P z) := by
            dsimp only [D]
            noncomm_ring
          _ = _ := by rw [hIdem, mul_sub, mul_one, sub_mul, hIdem]; abel
      change (Ring.inverse (1 - D z) ∘L (P z ∘L W.subtypeL)) ∘L
        (W.orthogonalProjectionOnto ∘L P z) = P z
      rw [show (Ring.inverse (1 - D z) ∘L (P z ∘L W.subtypeL)) ∘L
          (W.orthogonalProjectionOnto ∘L P z) =
          Ring.inverse (1 - D z) * (P z * π * P z) by
            simp only [π, Submodule.starProjection, ContinuousLinearMap.mul_def,
              ContinuousLinearMap.comp_assoc], ← he]
      exact Ring.inverse_mul_cancel_left _ _ hUnit
    have hAP : A ∘L P z = A := by
      dsimp only [A]
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, hIdem]
    have hQ : Q * Q = Q := by
      change (A ∘L B z) ∘L (A ∘L B z) = A ∘L B z
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (B z) A (B z),
        hBA, ← ContinuousLinearMap.comp_assoc, hAP]
    have hUspan : Submodule.span ℂ (range (fun j => U j z)) = Q.toLinearMap.range := (hFiber x).2.2.2
    have hUfix (j : Fin r) : Q (U j z) = U j z := by
      have hu : U j z ∈ Q.toLinearMap.range := by
        rw [← hUspan]
        exact Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨w, hw⟩ := hu
      change Q w = U j z at hw
      rw [← hw]
      exact congrArg (fun L : W →L[ℂ] W => L w) hQ
    constructor
    · apply LinearIndependent.of_comp A.toLinearMap
      have he : (A.toLinearMap ∘ fun j => f j z) = fun j => U j z := funext hUfix
      rw [he]
      exact (hFiber x).2.2.1
    · change Submodule.span ℂ (range (fun j => B z (U j z))) = _
      rw [Set.range_comp' (B z) (fun j => U j z)]
      change Submodule.span ℂ ((B z).toLinearMap '' range (fun j => U j z)) = _
      rw [← Submodule.map_span, hUspan, ← LinearMap.range_comp]
      have hBQ : B z ∘L Q = P z ∘L B z := by
        dsimp only [Q]
        rw [← ContinuousLinearMap.comp_assoc, hBA]
      have hQA : Q ∘L A = A := by
        dsimp only [Q]
        rw [ContinuousLinearMap.comp_assoc, hBA, hAP]
      ext v
      constructor
      · rintro ⟨w, hw⟩
        have h := congrArg (fun L : W →L[ℂ] E => L w) hBQ
        exact ⟨B z w, h.symm.trans hw⟩
      · rintro ⟨w, hw⟩
        have h₁ := congrArg (fun L : E →L[ℂ] W => L w) hQA
        have h₂ := congrArg (fun L : E →L[ℂ] E => L w) hBA
        exact ⟨A w, (congrArg (B z) h₁).trans (h₂.trans hw)⟩
  obtain ⟨V, t, ht, htSub, htReal, htHol, htPer, hV⟩ :=
    wannier_hilbert_reflected_orthonormalize f c hc hcReal hf hfPer (fun x => (hLin x).1)
  exact ⟨V, t, ht, htSub.trans inter_subset_left, htReal, htHol, htPer,
    fun x => ⟨(hV x).1, (hV x).2.trans (hLin x).2⟩⟩

private lemma map_hilbertStripCoeff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] ℂ) (u : ℂ → E) (m : ℤ) (hu : Continuous (fun x : ℝ => u x)) :
    L (wannierHilbertStripCoeff u m) = wannierStripCoeff (fun x => L (u x)) m := by
  let phase (x : ℝ) := Complex.exp ((m : ℂ) * I * x)
  have hPhase : Continuous phase := continuous_exp.comp (continuous_const.mul continuous_ofReal)
  have hInt : IntervalIntegrable (fun x : ℝ => phase x • u x) volume 0 (2 * Real.pi) :=
    (hPhase.smul hu).intervalIntegrable _ _
  rw [wannierHilbertStripCoeff, map_smul, ← L.intervalIntegral_comp_comm hInt, wannierStripCoeff,
    div_eq_mul_inv, smul_eq_mul, mul_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp [phase, map_smul, smul_eq_mul, mul_comm]

private lemma continuous_hilbertStripCoeff_family {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : X → ℂ → E) (m : ℤ) (hU : Continuous (fun p : X × ℝ => U p.1 p.2)) :
    Continuous (fun p => wannierHilbertStripCoeff (U p) m) := by
  let f (p : X × ℝ) := Complex.exp ((m : ℂ) * I * p.2) • U p.1 p.2
  have hf : Continuous f :=
    (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_snd))).smul hU
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hf 0 (2 * Real.pi)).const_smul _

private lemma map_hilbertThreeDimensionalCoeff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] ℂ) (U : ℂ → ℂ → ℂ → E) (m n l : ℤ)
    (hU : Continuous (fun p : ℝ × (ℝ × ℝ) => U p.1 p.2.1 p.2.2)) :
    L (wannierHilbertThreeDimensionalCoeff U m n l) =
      wannierThreeDimensionalCoeff (fun x y z => L (U x y z)) m n l := by
  let B (y z : ℂ) := wannierHilbertStripCoeff (fun x => U x y z) m
  have hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2) :=
    continuous_hilbertStripCoeff_family (fun p : ℝ × ℝ => fun x => U x p.1 p.2) m
      (hU.comp (continuous_snd.prodMk continuous_fst))
  let C (z : ℂ) := wannierHilbertStripCoeff (fun y => B y z) n
  have hC : Continuous (fun z : ℝ => C z) :=
    continuous_hilbertStripCoeff_family (fun z : ℝ => fun y => B y z) n
      (hB.comp (continuous_snd.prodMk continuous_fst))
  change L (wannierHilbertStripCoeff C l) = _
  rw [map_hilbertStripCoeff L C l hC]
  change ((∫ z : ℝ in 0..(2 * Real.pi), L (C z) * Complex.exp ((l : ℂ) * I * z)) /
      (2 * Real.pi : ℂ)) =
    (∫ z : ℝ in 0..(2 * Real.pi),
      wannierTwoDimensionalCoeff (fun x y => L (U x y z)) m n *
        Complex.exp ((l : ℂ) * I * z)) / (2 * Real.pi : ℂ)
  apply congrArg (fun w : ℂ => w / (2 * Real.pi : ℂ))
  apply intervalIntegral.integral_congr
  intro z _
  change L (C z) * _ = wannierTwoDimensionalCoeff (fun x y => L (U x y z)) m n * _
  apply congrArg (fun v : ℂ => v * Complex.exp ((l : ℂ) * I * z))
  rw [show L (C z) = wannierStripCoeff (fun y => L (B y z)) n from
    map_hilbertStripCoeff L _ n (hB.comp (continuous_id.prodMk continuous_const))]
  change ((∫ y : ℝ in 0..(2 * Real.pi), L (B y z) * Complex.exp ((n : ℂ) * I * y)) /
      (2 * Real.pi : ℂ)) =
    (∫ y : ℝ in 0..(2 * Real.pi), wannierStripCoeff (fun x => L (U x y z)) m *
      Complex.exp ((n : ℂ) * I * y)) / (2 * Real.pi : ℂ)
  apply congrArg (fun w : ℂ => w / (2 * Real.pi : ℂ))
  apply intervalIntegral.integral_congr
  intro y _
  change L (B y z) * _ = wannierStripCoeff (fun x => L (U x y z)) m * _
  rw [show L (B y z) = wannierStripCoeff (fun x => L (U x y z)) m from
    map_hilbertStripCoeff L _ m
      (hU.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))]

private theorem hilbert_scalar_realCoeff_bound (F : ℂ → ℂ) (n : ℤ) (B : ℝ)
    (hB : ∀ x : ℝ, ‖F x‖ ≤ B) : ‖wannierStripCoeff F n‖ ≤ B := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hpc : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  unfold wannierStripCoeff
  rw [norm_div, hpc, div_le_iff₀ hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => F x * Complex.exp ((n : ℂ) * I * x)) (a := 0) (b := 2 * Real.pi)
    (C := B) (fun x _ => by
      have hphase : ‖Complex.exp ((n : ℂ) * I * x)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
      simpa only [norm_mul, hphase, mul_one] using hB x)
  simpa only [sub_zero, abs_of_pos hp] using h

private theorem hilbert_scalar_coeff_swap_outer (U : ℂ → ℂ → ℂ → ℂ)
    (hU : Continuous (fun p : ℝ × (ℝ × ℝ) => U p.1 p.2.1 p.2.2))
    (m n l : ℤ) :
    wannierThreeDimensionalCoeff U m n l =
      wannierThreeDimensionalCoeff (fun x y z => U x z y) m l n := by
  let F (y z : ℂ) : ℂ := wannierStripCoeff (fun x => U x y z) m
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
    let kernel (p : ℝ × ℝ) (x : ℝ) :=
      U x p.1 p.2 * Complex.exp ((m : ℂ) * I * (x : ℂ))
    have hKernel : Continuous kernel.uncurry := by
      change Continuous (fun p : (ℝ × ℝ) × ℝ =>
        U p.2 p.1.1 p.1.2 * Complex.exp ((m : ℂ) * I * (p.2 : ℂ)))
      exact (hU.comp (continuous_snd.prodMk continuous_fst)).mul
        (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp continuous_snd)))
    have h : Continuous (fun p : ℝ × ℝ => ∫ x in (0 : ℝ)..(2 * Real.pi), kernel p x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hKernel 0 (2 * Real.pi)
    exact h.div_const (2 * Real.pi : ℂ)
  exact wannier_two_dimensional_coeff_swap F hF n l

private theorem hilbert_scalar_coeff_of_tube
    (V : ℂ × (ℂ × ℂ) → ℂ) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hX : ∀ y z, Function.Periodic (fun x => V (x, y, z)) (2 * Real.pi : ℂ))
    (hY : ∀ x z, Function.Periodic (fun y => V (x, y, z)) (2 * Real.pi : ℂ))
    (hZ : ∀ x y, Function.Periodic (fun z => V (x, y, z)) (2 * Real.pi : ℂ))
    (hCont : Continuous (fun p : ℝ × (ℝ × ℝ) => V (p.1, p.2.1, p.2.2)))
    (hTube : ∀ p, |p.1.im| ≤ a → |p.2.1.im| ≤ a → |p.2.2.im| ≤ a → ‖V p‖ ≤ M)
    (hAna : ∀ p, |p.1.im| ≤ a → |p.2.1.im| ≤ a → |p.2.2.im| ≤ a → DifferentiableAt ℂ V p)
    (m n l : ℤ) :
    ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z)) m n l‖ ≤
      M * Real.exp (-(a / 4) * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  have hZero : |(0 : ℝ)| ≤ a := by simpa only [abs_zero] using ha.le
  have hRealImag (x : ℝ) : |(x : ℂ).im| ≤ a := by simpa only [Complex.ofReal_im] using hZero
  have hEdge (x t : ℝ) (ht : |t| = a) : |((x : ℂ) + (t : ℂ) * I).im| ≤ a := by
    simpa [Complex.mul_im, ht]
  have hPair (z : ℝ) (m n : ℤ) :
      ‖wannierTwoDimensionalCoeff (fun x y => V (x, y, z)) m n‖ ≤
        M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
    apply wannier_two_dimensional_strip_decay _ ha hM _ _ _ _ _ _ _ m n
    · exact hCont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    · intro y x
      exact hX y z x
    · intro x y
      exact hY x z y
    · intro y x hx
      exact ((hAna (x, y, z) hx (hRealImag y) (hRealImag z)).comp x
        (differentiableAt_id.prodMk (differentiableAt_const ((y : ℂ), (z : ℂ))))).differentiableWithinAt
    · intro x y hy
      exact ((hAna (x, y, z) (hRealImag x) hy (hRealImag z)).comp y
        ((differentiableAt_const (x : ℂ)).prodMk
          (differentiableAt_id.prodMk (differentiableAt_const (z : ℂ))))).differentiableWithinAt
    · intro x y t ht
      exact hTube ((x : ℂ) + (t : ℂ) * I, (y : ℂ), (z : ℂ)) (hEdge x t ht) (hRealImag y) (hRealImag z)
    · intro x y t ht
      exact hTube ((x : ℂ), (y : ℂ) + (t : ℂ) * I, (z : ℂ)) (hRealImag x) (hEdge y t ht) (hRealImag z)
  have hOtherPair (y : ℝ) (m l : ℤ) :
      ‖wannierTwoDimensionalCoeff (fun x z => V (x, y, z)) m l‖ ≤
        M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(l : ℝ)|)) := by
    apply wannier_two_dimensional_strip_decay _ ha hM _ _ _ _ _ _ _ m l
    · exact hCont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    · intro z x
      exact hX y z x
    · intro x z
      exact hZ x y z
    · intro z x hx
      exact ((hAna (x, y, z) hx (hRealImag y) (hRealImag z)).comp x
        (differentiableAt_id.prodMk (differentiableAt_const ((y : ℂ), (z : ℂ))))).differentiableWithinAt
    · intro x z hz
      exact ((hAna (x, y, z) (hRealImag x) (hRealImag y) hz).comp z
        ((differentiableAt_const (x : ℂ)).prodMk
          ((differentiableAt_const (y : ℂ)).prodMk differentiableAt_id))).differentiableWithinAt
    · intro x z t ht
      exact hTube ((x : ℂ) + (t : ℂ) * I, (y : ℂ), (z : ℂ)) (hEdge x t ht) (hRealImag y) (hRealImag z)
    · intro x z t ht
      exact hTube ((x : ℂ), (y : ℂ), (z : ℂ) + (t : ℂ) * I) (hRealImag x) (hRealImag y) (hEdge z t ht)
  have hxy : ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z)) m n l‖ ≤
      M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) :=
    hilbert_scalar_realCoeff_bound _ _ _ (fun z => hPair z m n)
  have hxz : ‖wannierThreeDimensionalCoeff (fun x y z => V (x, y, z)) m n l‖ ≤
      M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(l : ℝ)|)) := by
    rw [hilbert_scalar_coeff_swap_outer _ hCont m n l]
    exact hilbert_scalar_realCoeff_bound _ _ _ (fun y => hOtherPair y m l)
  by_cases h : |(l : ℝ)| ≤ |(n : ℝ)|
  · refine hxy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    nlinarith [mul_nonneg ha.le (abs_nonneg (m : ℝ)), mul_le_mul_of_nonneg_left h ha.le]
  · refine hxz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    nlinarith [mul_nonneg ha.le (abs_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le]


/-- A jointly holomorphic finite-column Hilbert-valued periodic frame
has exponential Fourier decay in three lattice directions. -/
theorem wannier_hilbert_three_dimensional_frame_decay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (V : Fin r → ℂ × (ℂ × ℂ) → E) (s : Set (ℂ × (ℂ × ℂ))) (hs : IsOpen s)
    (hReal : ∀ x y z : ℝ, ((x : ℂ), (y : ℂ), (z : ℂ)) ∈ s)
    (hX : ∀ j y z, Function.Periodic (fun x => V j (x, y, z)) (2 * Real.pi : ℂ))
    (hY : ∀ j x z, Function.Periodic (fun y => V j (x, y, z)) (2 * Real.pi : ℂ))
    (hZ : ∀ j x y, Function.Periodic (fun z => V j (x, y, z)) (2 * Real.pi : ℂ))
    (hHol : ∀ j, DifferentiableOn ℂ (V j) s) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
      ‖wannierHilbertThreeDimensionalCoeff (fun x y z => V j (x, y, z)) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  let F (p : ℂ × (ℂ × ℂ)) (j : Fin r) := V j p
  have hPerX (y z : ℂ) : Function.Periodic (fun x => F (x, y, z)) (2 * Real.pi : ℂ) :=
    fun x => funext fun j => hX j y z x
  have hPerY (x z : ℂ) : Function.Periodic (fun y => F (x, y, z)) (2 * Real.pi : ℂ) :=
    fun y => funext fun j => hY j x z y
  have hPerZ (x y : ℂ) : Function.Periodic (fun z => F (x, y, z)) (2 * Real.pi : ℂ) :=
    fun z => funext fun j => hZ j x y z
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hTC : (T : ℂ) = 2 * (Real.pi : ℂ) := by norm_num [T, Complex.ofReal_mul]
  let embed (p : ℝ × (ℝ × ℝ)) : ℂ × (ℂ × ℂ) := (p.1, p.2.1, p.2.2)
  have hEmbed : Continuous embed := continuous_ofReal.prodMap (continuous_ofReal.prodMap continuous_ofReal)
  let R : Set (ℂ × (ℂ × ℂ)) := embed '' (Icc 0 T ×ˢ (Icc 0 T ×ˢ Icc 0 T))
  have hRCompact : IsCompact R := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hEmbed
  have hRs : R ⊆ s := by
    rintro _ ⟨p, _, rfl⟩
    exact hReal p.1 p.2.1 p.2.2
  obtain ⟨b, hb, hContained⟩ := hRCompact.exists_cthickening_subset_open hs hRs
  obtain ⟨c, hc, hCompact⟩ := hRCompact.exists_isCompact_cthickening
  let a := min b c
  have ha : 0 < a := lt_min hb hc
  let K := Metric.cthickening a R
  have hKs : K ⊆ s := (Metric.cthickening_mono (min_le_left _ _) _).trans hContained
  have hKCompact : IsCompact K := hCompact.of_isClosed_subset Metric.isClosed_cthickening
    (Metric.cthickening_mono (min_le_right _ _) _)
  have hKCont : ContinuousOn F K :=
    continuousOn_pi.2 fun i => ((hHol i).mono hKs).continuousOn
  obtain ⟨M₀, hM₀⟩ := hKCompact.bddAbove_image hKCont.norm
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  let off (z : ℂ) : ℤ := ⌊z.re / T⌋
  let shift (z : ℂ) : ℂ := off z • (T : ℂ)
  have hRe (z : ℂ) : (z - shift z).re ∈ Icc 0 T := by
    have hq₀ : (off z : ℝ) * T ≤ z.re := (le_div_iff₀ hT).mp (Int.floor_le _)
    have hq₁ : z.re < ((off z : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
    have hShiftRe : (shift z).re = (off z : ℝ) * T := by
      simp [shift, zsmul_eq_mul, Complex.mul_re]
    rw [add_mul, one_mul] at hq₁
    rw [mem_Icc, Complex.sub_re, hShiftRe]
    constructor <;> linarith
  have hIm (z : ℂ) : (z - shift z).im = z.im := by
    simp [shift, zsmul_eq_mul, Complex.mul_im]
  have hDist (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
    have h : z - (z.re : ℂ) = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [dist_eq_norm, h, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hTranslate (m n l : ℤ) :
      (fun p : ℂ × (ℂ × ℂ) => F (p - (m • (T : ℂ), n • (T : ℂ), l • (T : ℂ)))) = F := by
    funext p
    change F (p.1 - m • (T : ℂ), p.2.1 - n • (T : ℂ), p.2.2 - l • (T : ℂ)) = F p
    rw [hTC, ((hPerX _ _).zsmul m).sub_eq, ((hPerY _ _).zsmul n).sub_eq,
      ((hPerZ _ _).zsmul l).sub_eq]
  let τ (p : ℂ × (ℂ × ℂ)) := (shift p.1, shift p.2.1, shift p.2.2)
  let inTube (p : ℂ × (ℂ × ℂ)) : Prop :=
    |p.1.im| ≤ a ∧ |p.2.1.im| ≤ a ∧ |p.2.2.im| ≤ a
  have hReduced (p : ℂ × (ℂ × ℂ)) (hp : inTube p) : p - τ p ∈ K := by
    let q := p - τ p
    have hCenter : embed (q.1.re, q.2.1.re, q.2.2.re) ∈ R :=
      ⟨(q.1.re, q.2.1.re, q.2.2.re), ⟨hRe p.1, hRe p.2.1, hRe p.2.2⟩, rfl⟩
    have hClose : dist q (embed (q.1.re, q.2.1.re, q.2.2.re)) ≤ a := by
      simp only [Prod.dist_eq]
      change max (dist (p.1 - shift p.1) ((p.1 - shift p.1).re : ℂ))
        (max (dist (p.2.1 - shift p.2.1) ((p.2.1 - shift p.2.1).re : ℂ))
          (dist (p.2.2 - shift p.2.2) ((p.2.2 - shift p.2.2).re : ℂ))) ≤ a
      simp only [hDist, hIm]
      exact max_le hp.1 (max_le hp.2.1 hp.2.2)
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hCenter hClose
  have hTube (p : ℂ × (ℂ × ℂ)) (hp : inTube p) : ‖F p‖ ≤ M := by
    have hBound : ‖F (p - τ p)‖ ≤ M₀ :=
      hM₀ (mem_image_of_mem (fun q => ‖F q‖) (hReduced p hp))
    have hEq : F (p - τ p) = F p := congrFun (hTranslate (off p.1) (off p.2.1) (off p.2.2)) p
    rw [hEq] at hBound
    exact hBound.trans (le_max_right _ _)
  have hAnalytic (i : Fin r) (p : ℂ × (ℂ × ℂ)) (hp : inTube p) :
      DifferentiableAt ℂ (fun q => F q i) p := by
    have hp' : p - τ p ∈ s := hKs (hReduced p hp)
    have hDiff := ((hHol i) (p - τ p) hp').differentiableAt (hs.mem_nhds hp')
    have hComp := hDiff.comp p (differentiableAt_id.sub_const (τ p))
    have hEq : (fun q : ℂ × (ℂ × ℂ) => F (q - τ p) i) = fun q => F q i := by
      funext q
      exact congrFun (congrFun (hTranslate (off p.1) (off p.2.1) (off p.2.2)) q) i
    change DifferentiableAt ℂ (fun q => F (q - τ p) i) p at hComp
    rwa [hEq] at hComp
  have hContinuous (j : Fin r) : Continuous (fun p : ℝ × (ℝ × ℝ) => V j (embed p)) :=
    ((hHol j).continuousOn.comp_continuous hEmbed (fun p => hReal p.1 p.2.1 p.2.2))
  refine ⟨a / 4, M, by positivity, hM, ?_⟩
  intro j m n l
  let c := wannierHilbertThreeDimensionalCoeff (fun x y z => V j (x, y, z)) m n l
  obtain ⟨L, hL, hValue⟩ := exists_dual_vector'' ℂ c
  have hNorm : ‖L c‖ = ‖c‖ := by
    rw [hValue]
    exact (Complex.norm_real ‖c‖).trans (Real.norm_of_nonneg (norm_nonneg _))
  have hMap := map_hilbertThreeDimensionalCoeff L (fun x y z => V j (x, y, z)) m n l (hContinuous j)
  change ‖c‖ ≤ _
  rw [← hNorm, show L c = _ from hMap]
  apply hilbert_scalar_coeff_of_tube (L ∘ V j) ha hM
  · exact fun y z x => congrArg L (hX j y z x)
  · exact fun x z y => congrArg L (hY j x z y)
  · exact fun x y z => congrArg L (hZ j x y z)
  · exact L.continuous.comp (hContinuous j)
  · intro p h₁ h₂ h₃
    exact (L.le_opNorm _).trans (by
      rw [← one_mul M]
      exact mul_le_mul hL ((norm_le_pi_norm (F p) j).trans (hTube p ⟨h₁, h₂, h₃⟩))
        (norm_nonneg _) zero_le_one)
  · intro p h₁ h₂ h₃
    exact L.differentiableAt.comp p (hAnalytic j p ⟨h₁, h₂, h₃⟩)

/-- A holomorphic periodic frame of the compressed three-dimensional
band lifts to a Hilbert-valued orthonormal frame with uniform exponential
Wannier decay. -/
theorem wannier_hilbert_three_dimensional_localization_from_compressed_frame {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (W : Submodule ℂ E) [FiniteDimensional ℂ W]
    (P : (Fin 3 → ℂ) → E →L[ℂ] E) (U : Fin r → (Fin 3 → ℂ) → W)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : DifferentiableOn ℂ P s) (hU : ∀ j, DifferentiableOn ℂ (U j) s)
    (hPper : ∀ z k, P (Function.update z k (z k + 2 * Real.pi)) = P z)
    (hUper : ∀ j z k, U j (Function.update z k (z k + 2 * Real.pi)) = U j z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      let A := W.orthogonalProjectionOnto ∘L P z
      let B := wannierHilbertInverseCompression W (P z)
      P z * P z = P z ∧ ‖P z * (1 - W.starProjection) * P z‖ < 1 ∧
      LinearIndependent ℂ (fun j => U j z) ∧
      Submodule.span ℂ (range (fun j => U j z)) = (A ∘L B).toLinearMap.range) :
    ∃ (V : Fin r → (Fin 3 → ℂ) → E) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
      IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
      (∀ j, DifferentiableOn ℂ (V j) t) ∧
      (∀ j z k, V j (Function.update z k (z k + 2 * Real.pi)) = V j z) ∧
      (∀ x : Fin 3 → ℝ, Orthonormal ℂ (fun j => V j (fun k => (x k : ℂ))) ∧
        Submodule.span ℂ (range (fun j => V j (fun k => (x k : ℂ)))) =
          (P (fun k => (x k : ℂ))).toLinearMap.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (j : Fin r) (m n l : ℤ),
        ‖wannierHilbertThreeDimensionalCoeff (fun x y z => V j ![x, y, z]) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  obtain ⟨V, t, ht, hSub, htReal, htHol, hPer, hFrame⟩ :=
    wannier_hilbert_holomorphic_frame_lift W P U s hs hReal hP hU hPper hUper hFiber
  let pack (p : ℂ × (ℂ × ℂ)) : Fin 3 → ℂ := ![p.1, p.2.1, p.2.2]
  have hPack : Differentiable ℂ pack := by
    intro p
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j
    · exact differentiableAt_fst
    · change DifferentiableAt ℂ (fun q : ℂ × (ℂ × ℂ) => q.2.1) p
      exact differentiableAt_fst.comp p differentiableAt_snd
    · change DifferentiableAt ℂ (fun q : ℂ × (ℂ × ℂ) => q.2.2) p
      exact differentiableAt_snd.comp p differentiableAt_snd
  have hpReal (x y z : ℝ) : pack (x, y, z) ∈ t := by
    have he : pack (x, y, z) = fun i => ((![x, y, z] : Fin 3 → ℝ) i : ℂ) := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact htReal _
  have hX (j : Fin r) (y z : ℂ) :
      Function.Periodic (fun x => V j (pack (x, y, z))) (2 * Real.pi : ℂ) := by
    intro x
    have he : pack (x + 2 * Real.pi, y, z) = Function.update (pack (x, y, z)) 0
        (pack (x, y, z) 0 + 2 * Real.pi) := by
      funext i
      fin_cases i <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg (V j) he).trans (hPer j _ _)
  have hY (j : Fin r) (x z : ℂ) :
      Function.Periodic (fun y => V j (pack (x, y, z))) (2 * Real.pi : ℂ) := by
    intro y
    have he : pack (x, y + 2 * Real.pi, z) = Function.update (pack (x, y, z)) 1
        (pack (x, y, z) 1 + 2 * Real.pi) := by
      funext i
      fin_cases i <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg (V j) he).trans (hPer j _ _)
  have hZ (j : Fin r) (x y : ℂ) :
      Function.Periodic (fun z => V j (pack (x, y, z))) (2 * Real.pi : ℂ) := by
    intro z
    have he : pack (x, y, z + 2 * Real.pi) = Function.update (pack (x, y, z)) 2
        (pack (x, y, z) 2 + 2 * Real.pi) := by
      funext i
      fin_cases i <;> simp [pack, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg (V j) he).trans (hPer j _ _)
  obtain ⟨a, M, ha, hM, hDecay⟩ :=
    wannier_hilbert_three_dimensional_frame_decay (fun j => V j ∘ pack)
      (pack ⁻¹' t) (ht.preimage hPack.continuous) hpReal hX hY hZ
      (fun j => (htHol j).comp hPack.differentiableOn (fun _ h => h))
  exact ⟨V, t, a, M, ht, hSub, htReal, htHol, hPer, hFrame, ha, hM, hDecay⟩

end Coelestis.SolidElectronic
