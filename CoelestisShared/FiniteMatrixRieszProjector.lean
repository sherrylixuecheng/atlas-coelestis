import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The finite-matrix Riesz spectral projector

A common spectral circle selects an isolated cluster of finite-dimensional
Bloch bands. The resolvent integral is smooth as a function of the matrix
on the open set where the circle avoids the spectrum. The Hermitian
spectral theorem and the scalar Cauchy integral identify its range.

For the role of the analytic band projector in Wannier localization, see
Brouder et al., https://doi.org/10.1103/physrevlett.98.046402.
Extracted from BS-15 for reuse in DF-20. Original proofs by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Matrices for which a fixed circle lies in the resolvent set. -/
def wannierResolventCircleDomain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (R : ℝ) : Set (Matrix ι ι ℂ) :=
  {A | ∀ w ∈ sphere c R, (w • (1 : Matrix ι ι ℂ) - A).det ≠ 0}

/-- Entrywise Riesz integral for a positively oriented spectral circle. -/
noncomputable def wannierRieszProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (R : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (2 * (Real.pi : ℂ) * I)⁻¹ *
    (∮ w in C(c, R), ((w • (1 : Matrix ι ι ℂ) - A)⁻¹) i j)

private lemma contDiffOn_matrix_det_entries {E ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    (M : E → Matrix ι ι ℂ) (hM : ∀ i j, ContDiffOn ℂ 2 (fun x => M x i j) s) :
    ContDiffOn ℂ 2 (fun x => (M x).det) s := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)

private lemma riesz_integrand_contDiffOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (R : ℝ) (i j : ι) :
    ContDiffOn ℂ 2 (fun p : Matrix ι ι ℂ × ℂ =>
      ((p.2 - c) * I) * ((p.2 • (1 : Matrix ι ι ℂ) - p.1)⁻¹) i j)
      (wannierResolventCircleDomain c R ×ˢ sphere c R) := by
  let M (p : Matrix ι ι ℂ × ℂ) := p.2 • (1 : Matrix ι ι ℂ) - p.1
  let s := wannierResolventCircleDomain (ι := ι) c R ×ˢ sphere c R
  have hM (a b : ι) : ContDiffOn ℂ 2 (fun p => M p a b) s := by
    change ContDiffOn ℂ 2 (fun p : Matrix ι ι ℂ × ℂ =>
      p.2 * (1 : Matrix ι ι ℂ) a b - p.1 a b) s
    exact ((contDiff_snd.mul contDiff_const).sub
      ((contDiff_pi.mp ((contDiff_pi.mp contDiff_fst) a)) b)).contDiffOn
  have hDet := contDiffOn_matrix_det_entries M hM
  have hInv : ContDiffOn ℂ 2 (fun p => (M p).det⁻¹) s :=
    hDet.inv (fun p hp => hp.1 p.2 hp.2)
  have hAdj : ContDiffOn ℂ 2 (fun p => (M p).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    apply contDiffOn_matrix_det_entries
    intro a b
    by_cases ha : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (contDiffOn_const (c := (Pi.single i (1 : ℂ) : ι → ℂ) b) (s := s))
    · simpa only [Matrix.updateRow_ne ha] using hM a b
  have hScale : ContDiffOn ℂ 2 (fun p : Matrix ι ι ℂ × ℂ => (p.2 - c) * I) s :=
    ((contDiff_snd.sub contDiff_const).mul contDiff_const).contDiffOn
  have hProduct : ContDiffOn ℂ 2
      (fun p => ((p.2 - c) * I) * ((M p).det⁻¹ * (M p).adjugate i j)) s :=
    hScale.mul (hInv.mul hAdj)
  simpa only [M, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    using hProduct

set_option maxHeartbeats 800000 in
/-- The contour stays in the resolvent set on an open neighborhood,
and the Riesz integral is twice continuously complex differentiable there. -/
theorem wannier_riesz_projector_regular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    IsOpen (wannierResolventCircleDomain (ι := ι) c R) ∧
      ContDiffOn ℂ 2 (wannierRieszProjector (ι := ι) c R) (wannierResolventCircleDomain c R) := by
  let S := sphere c R
  let N := {p : Matrix ι ι ℂ × ℂ | (p.2 • (1 : Matrix ι ι ℂ) - p.1).det ≠ 0}
  have hN : IsOpen N := by
    apply isOpen_ne.preimage
    exact ((continuous_snd.smul continuous_const).sub continuous_fst).matrix_det
  have hS : IsCompact S := isCompact_sphere c R
  have hOpen : IsOpen (wannierResolventCircleDomain (ι := ι) c R) := by
    rw [isOpen_iff_mem_nhds]
    intro A hA
    have hSub : ({A} : Set (Matrix ι ι ℂ)) ×ˢ S ⊆ N := by
      rintro ⟨B, w⟩ ⟨hB, hw⟩
      rcases Set.mem_singleton_iff.mp hB with rfl
      exact hA w hw
    obtain ⟨u, v, hu, _, hAu, hSv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton hS hN hSub
    apply Filter.mem_of_superset (hu.mem_nhds (hAu (mem_singleton A)))
    intro B hB w hw
    exact huv (show (B, w) ∈ u ×ˢ v from ⟨hB, hSv hw⟩)
  refine ⟨hOpen, contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_⟩
  let φ := circleMap c R
  let J := Ioc (0 : ℝ) (2 * Real.pi)
  let μ := (volume : Measure ℝ).restrict J
  let ν := Measure.map φ μ
  have hφ : Measurable φ := (continuous_circleMap c R).measurable
  have hSν : ν.restrict S = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (mem_ae_map_iff hφ.aemeasurable (isClosed_sphere : IsClosed S).measurableSet).2
    exact Filter.Eventually.of_forall fun t => circleMap_mem_sphere c hR.le t
  have hν : ν S ≠ ⊤ := by
    have hν' : ν univ < ⊤ := by
      rw [show ν = Measure.map φ μ from rfl, Measure.map_apply hφ MeasurableSet.univ,
        Set.preimage_univ, show μ = (volume : Measure ℝ).restrict J from rfl, Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top
    exact ((measure_mono (Set.subset_univ S)).trans_lt hν').ne
  let G (A : Matrix ι ι ℂ) (w : ℂ) :=
    ((w - c) * I) * ((w • (1 : Matrix ι ι ℂ) - A)⁻¹) i j
  have hDiff : ContDiffOn ℂ 2 (fun A => ∫ w in S, G A w ∂ν)
      (wannierResolventCircleDomain c R) :=
    ContDiffOn.parametric_integral hOpen hS Subset.rfl (riesz_integrand_contDiffOn c R i j) hν
  have hG (A : Matrix ι ι ℂ) : StronglyMeasurable (G A) := by
    let M (w : ℂ) := w • (1 : Matrix ι ι ℂ) - A
    have hM : Continuous M := (continuous_id.smul continuous_const).sub continuous_const
    have hd : Measurable (fun w => (M w).det⁻¹) := hM.matrix_det.measurable.inv
    have ha : Continuous fun w => (M w).adjugate i j := hM.matrix_adjugate.matrix_elem i j
    have hf : Continuous fun w : ℂ => (w - c) * I :=
      (continuous_id.sub continuous_const).mul continuous_const
    have hh : Measurable (fun w => ((w - c) * I) * ((M w).det⁻¹ * (M w).adjugate i j)) :=
      hf.measurable.mul (hd.mul ha.measurable)
    exact (by simpa only [G, M, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul] using hh : Measurable (G A)).stronglyMeasurable
  apply (contDiffOn_const.mul hDiff).congr
  intro A _
  have he : (∫ w in S, G A w ∂ν) =
      ∮ w in C(c, R), ((w • (1 : Matrix ι ι ℂ) - A)⁻¹) i j := by
    rw [hSν, integral_map_of_stronglyMeasurable hφ (hG A), circleIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 1
    funext θ
    have hPath : circleMap c R θ - c = circleMap 0 R θ := by simp [circleMap, add_sub_cancel_left]
    simp only [G, φ, deriv_circleMap, smul_eq_mul, hPath]
  exact congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) he.symm

private lemma riesz_scalar_circle (c eig : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : eig ∉ sphere c R) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(c, R), (w - eig)⁻¹) =
      if eig ∈ ball c R then 1 else 0 := by
  by_cases h : eig ∈ ball c R
  · rw [if_pos h, circleIntegral.integral_sub_inv_of_mem_ball h]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
  · rw [if_neg h]
    have hOutside : eig ∉ closedBall c R := by
      intro heig
      have hLe : dist eig c ≤ R := mem_closedBall.mp heig
      rcases lt_or_eq_of_le hLe with hlt | heq
      · exact h (mem_ball.mpr hlt)
      · exact hGap (mem_sphere.mpr heq)
    have hDiff : DifferentiableOn ℂ (fun w : ℂ => (w - eig)⁻¹) (closedBall c R) :=
      (differentiableOn_id.sub (differentiableOn_const eig)).inv fun w hw =>
        sub_ne_zero.mpr fun he => hOutside (he ▸ hw)
    rw [(hDiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]

/-- A lower spectral bound and a real Fermi cut define a common circle.
An eigenvalue above the lower bound and away from the cut lies inside
the circle exactly when it lies below the cut. -/
theorem wannier_fermi_cut_spectral_circle (L μ e : ℝ) (hAbove : L < e)
    (hGap : e ≠ μ) :
    let c : ℂ := ((L + μ) / 2 : ℝ)
    let R : ℝ := (μ - L) / 2
    (e : ℂ) ∉ sphere c R ∧ ((e : ℂ) ∈ ball c R ↔ e < μ) := by
  dsimp only
  rw [Metric.mem_sphere, Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
  constructor
  · intro h
    rcases le_total 0 (e - (L + μ) / 2) with hPos | hNeg
    · rw [abs_of_nonneg hPos] at h
      exact hGap (by linarith)
    · rw [abs_of_nonpos hNeg] at h
      linarith
  · rw [abs_lt]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

/-- A common spectral circle gives the orthogonal projection onto the
Hermitian eigenspaces with eigenvalues inside the circle. -/
theorem wannier_riesz_projector_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : ∀ i, (hA.eigenvalues i : ℂ) ∉ sphere c R) :
    A ∈ wannierResolventCircleDomain c R ∧
      wannierRieszProjector c R A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal (fun i => if (hA.eigenvalues i : ℂ) ∈ ball c R then 1 else 0)) := by
  classical
  let C := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let eig (i : ι) : ℂ := hA.eigenvalues i
  let M (w : ℂ) := w • (1 : Matrix ι ι ℂ) - A
  let d (w : ℂ) (i : ι) := w - eig i
  let b (i : ι) : ℂ := if eig i ∈ ball c R then 1 else 0
  have hSpec : A = C (Matrix.diagonal eig) := hA.spectral_theorem
  have hM (w : ℂ) : M w = C (Matrix.diagonal (d w)) := by
    have hd : Matrix.diagonal (d w) = w • (1 : Matrix ι ι ℂ) - Matrix.diagonal eig := by
      ext i j
      by_cases he : i = j
      · subst j
        simp [d, Matrix.smul_apply]
      · simp [he, d, Matrix.one_apply, Matrix.smul_apply]
    rw [hd, map_sub, map_smul, map_one, ← hSpec] <;> rfl
  have hNZ (w : ℂ) (hw : w ∈ sphere c R) (i : ι) : d w i ≠ 0 :=
    sub_ne_zero.mpr fun he => hGap i (by
      change eig i ∈ sphere c R
      rwa [← he])
  have hMul (w : ℂ) (hw : w ∈ sphere c R) :
      M w * C (Matrix.diagonal (fun i => (d w i)⁻¹)) = 1 := by
    rw [hM, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hOne : (fun i => d w i * (d w i)⁻¹) = fun _ => 1 := funext fun i =>
      mul_inv_cancel₀ (hNZ w hw i)
    rw [hOne, Matrix.diagonal_one, map_one]
  have hDom : A ∈ wannierResolventCircleDomain c R := by
    intro w hw hZero
    have he := congrArg Matrix.det (hMul w hw)
    simp only [Matrix.det_mul, Matrix.det_one, show (M w).det = 0 from hZero, zero_mul] at he
    exact zero_ne_one he
  refine ⟨hDom, ?_⟩
  have hInv (w : ℂ) (hw : w ∈ sphere c R) :
      (M w)⁻¹ = C (Matrix.diagonal (fun i => (d w i)⁻¹)) :=
    Matrix.inv_eq_right_inv (hMul w hw)
  have hEval (g : ι → ℂ) (i j : ι) :
      C (Matrix.diagonal g) i j = ∑ k, (U i k * Uᴴ k j) * g k := by
    change (U * Matrix.diagonal g * Uᴴ) i j = _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal]
    ring
  ext i j
  change (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(c, R), ((M w)⁻¹) i j) =
    C (Matrix.diagonal b) i j
  have hEntry (w : ℂ) (hw : w ∈ sphere c R) :
      ((M w)⁻¹) i j = ∑ k, (U i k * Uᴴ k j) * (d w k)⁻¹ := by
    rw [hInv w hw, hEval]
  have hInt (k : ι) : CircleIntegrable (fun w => (U i k * Uᴴ k j) * (d w k)⁻¹) c R :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      (fun w hw => hNZ w hw k))).circleIntegrable hR.le
  rw [circleIntegral.integral_congr hR.le hEntry, circleIntegral.integral_fun_sum (fun k _ => hInt k),
    Finset.mul_sum, hEval]
  apply Finset.sum_congr rfl
  intro k _
  rw [circleIntegral.integral_const_mul]
  calc
    _ = (U i k * Uᴴ k j) * ((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ w in C(c, R), (d w k)⁻¹) := by ring
    _ = _ := congrArg ((U i k * Uᴴ k j) * ·) (riesz_scalar_circle c (eig k) hR (hGap k))

end Coelestis.SolidElectronic
