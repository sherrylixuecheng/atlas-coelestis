import Coelestis.SolidElectronic.WannierCompositeDichotomy
import CoelestisShared.FiniteMatrixRieszProjector
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Matrix.Spectrum

/-!
# BS-15 · The spectral projector of a gapped periodic Bloch matrix

A common spectral circle selects an isolated cluster of finite-dimensional
Bloch bands. The resolvent integral is smooth as a function of the matrix
on the open set where the circle avoids the spectrum. The Hermitian
spectral theorem and the scalar Cauchy integral identify its range.

For the role of the analytic band projector in Wannier localization, see
Brouder et al., https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

private lemma riesz_orthogonal_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : ∀ i, (hA.eigenvalues i : ℂ) ∉ sphere c R) :
    let P := wannierRieszProjector c R A
    P.IsHermitian ∧ P * P = P ∧
      P.rank = Fintype.card {i // (hA.eigenvalues i : ℂ) ∈ ball c R} := by
  classical
  let b (i : ι) : ℂ := if (hA.eigenvalues i : ℂ) ∈ ball c R then 1 else 0
  let D := Matrix.diagonal b
  let C := Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
  have hP : wannierRieszProjector c R A = C D :=
    (wannier_riesz_projector_of_hermitian A hA c hR hGap).2
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun i => by
    by_cases hi : (hA.eigenvalues i : ℂ) ∈ ball c R <;> simp [b, hi, IsSelfAdjoint]
  have hDD : D * D = D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : (hA.eigenvalues i : ℂ) ∈ ball c R <;> simp [b, hi]
  dsimp only
  rw [hP]
  constructor
  · change star (C D) = C D
    rw [← map_star, show star D = D from hD.eq]
  constructor
  · rw [← map_mul, hDD]
  · let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
    have hUnit : IsUnit U := Unitary.isUnit_coe
    have hh : (C D).rank = D.rank := by
      change (U * D * star U).rank = D.rank
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit.star),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)]
    have hb (i : ι) : b i ≠ 0 ↔ (hA.eigenvalues i : ℂ) ∈ ball c R := by
      by_cases hi : (hA.eigenvalues i : ℂ) ∈ ball c R
      · rw [show b i = 1 from if_pos hi]
        exact ⟨fun _ => hi, fun _ => (by norm_num : (1 : ℂ) ≠ 0)⟩
      · rw [show b i = 0 from if_neg hi]
        exact ⟨fun hz => (hz rfl).elim, fun hx => (hi hx).elim⟩
    rw [hh, show D = Matrix.diagonal b from rfl, Matrix.rank_diagonal]
    simp only [hb]

/-- Convert period-one momentum coordinates to the real angular locus. -/
noncomputable def wannierGappedMomentum (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℂ :=
  ![((2 * Real.pi * p.1 : ℝ) : ℂ), ((2 * Real.pi * p.2.1 : ℝ) : ℂ),
    ((2 * Real.pi * p.2.2 : ℝ) : ℂ)]

/-- For a finite periodic analytic Hamiltonian with a common gapped spectral
circle, the three fluxes of the isolated band vanish exactly when the band
has an orthonormal periodic Bloch frame with exponential Wannier decay. -/
theorem wannier_gapped_hamiltonian_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hHerm : ∀ x : Fin 3 → ℝ, (H (fun j => x j)).IsHermitian)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : ∀ (x : Fin 3 → ℝ) i, ((hHerm x).eigenvalues i : ℂ) ∉ sphere c R)
    (hOcc : ∀ x : Fin 3 → ℝ, Fintype.card {i // ((hHerm x).eigenvalues i : ℂ) ∈ ball c R} = r + 1) :
    let Q (z : Fin 3 → ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × (ℝ × ℝ)) := Q (wannierGappedMomentum p)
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
        (V (fun j => x j)).mulVecLin.range = (Q (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  classical
  let Q (z : Fin 3 → ℂ) := wannierRieszProjector c R (H z)
  let P (p : ℝ × (ℝ × ℝ)) := Q (wannierGappedMomentum p)
  let Ω := s ∩ H ⁻¹' wannierResolventCircleDomain c R
  have hH : ContDiffOn ℂ 2 H s :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => (hHol i j).contDiffOn_of_completeSpace
  obtain ⟨hDom, hProj⟩ := wannier_riesz_projector_regular (ι := ι) c hR
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage hs hDom
  have hΩReal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ Ω :=
    ⟨hReal x, (wannier_riesz_projector_of_hermitian _ (hHerm x) c hR (hGap x)).1⟩
  have hQ : ContDiffOn ℂ 2 Q Ω :=
    hProj.comp (hH.mono inter_subset_left) (fun _ hz => hz.2)
  have hQhol (i j : ι) : DifferentiableOn ℂ (fun z => Q z i j) Ω :=
    ((contDiffOn_pi.mp ((contDiffOn_pi.mp hQ) i)) j).differentiableOn (by norm_num)
  have hQper (z : Fin 3 → ℂ) (j : Fin 3) :
      Q (Function.update z j (z j + 2 * Real.pi)) = Q z := by
    simp only [Q, hPer]
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let x (p : ℝ × (ℝ × ℝ)) : Fin 3 → ℝ := ![T * p.1, T * p.2.1, T * p.2.2]
  have hPack (p : ℝ × (ℝ × ℝ)) : wannierGappedMomentum p = fun j => (x p j : ℂ) := by
    funext j
    fin_cases j <;> rfl
  have hPackDiff : ContDiff ℝ 2 wannierGappedMomentum := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hP : ContDiff ℝ 2 P := (hQ.restrict_scalars ℝ).comp_contDiff hPackDiff (fun p => by
    rw [hPack p]
    exact hΩReal (x p))
  have hPdata (p : ℝ × (ℝ × ℝ)) : (P p).IsHermitian ∧ P p * P p = P p ∧ (P p).rank = r + 1 := by
    simpa only [P, Q, hPack p, hOcc (x p)] using
      (riesz_orthogonal_of_hermitian _ (hHerm (x p)) c hR (hGap (x p)))
  have hPX (y z : ℝ) : Function.Periodic (fun a => P (a, y, z)) 1 := by
    intro a
    have he : wannierGappedMomentum (a + 1, y, z) =
        Function.update (wannierGappedMomentum (a, y, z)) 0
          (wannierGappedMomentum (a, y, z) 0 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [wannierGappedMomentum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg Q he).trans (hQper _ _)
  have hPY (a z : ℝ) : Function.Periodic (fun y => P (a, y, z)) 1 := by
    intro y
    have he : wannierGappedMomentum (a, y + 1, z) =
        Function.update (wannierGappedMomentum (a, y, z)) 1
          (wannierGappedMomentum (a, y, z) 1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [wannierGappedMomentum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg Q he).trans (hQper _ _)
  have hPZ (a y : ℝ) : Function.Periodic (fun z => P (a, y, z)) 1 := by
    intro z
    have he : wannierGappedMomentum (a, y, z + 1) =
        Function.update (wannierGappedMomentum (a, y, z)) 2
          (wannierGappedMomentum (a, y, z) 2 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [wannierGappedMomentum, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (congrArg Q he).trans (hQper _ _)
  have hCompat (k : Fin 3 → ℝ) :
      P (k 0 / (2 * Real.pi), k 1 / (2 * Real.pi), k 2 / (2 * Real.pi)) = Q (fun j => k j) := by
    apply congrArg Q
    funext j
    have hT0 : (2 * Real.pi : ℝ) ≠ 0 := hT.ne'
    fin_cases j <;> simp [wannierGappedMomentum, mul_div_cancel₀, hT0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have he := wannier_composite_zero_face_flux_iff_localization P hP (fun p => (hPdata p).2.2)
    (fun p => (hPdata p).1) (fun p => (hPdata p).2.1) hPX hPY hPZ Q Ω hΩ hΩReal hQhol hQper hCompat
  constructor
  · intro h
    obtain ⟨V, t, a, M, ht, htΩ, htReal, htHol, htPer, htRange, ha, hM, htDecay⟩ := he.mp h
    exact ⟨V, t, a, M, ht, htΩ.trans inter_subset_left, htReal, htHol, htPer, htRange, ha, hM, htDecay⟩
  · rintro ⟨V, t, a, M, ht, hts, htReal, htHol, htPer, htRange, ha, hM, htDecay⟩
    exact he.mpr ⟨V, t ∩ Ω, a, M, ht.inter hΩ, inter_subset_right,
      (fun x => ⟨htReal x, hΩReal x⟩), (fun i j => (htHol i j).mono inter_subset_left),
      htPer, htRange, ha, hM, htDecay⟩


/-- For bands below a fixed Fermi cut, a strict common lower bound
and exclusion of the cut from every real spectrum supply the Riesz
circle used in the localization criterion. -/
theorem wannier_fermi_cut_wannier_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hPer : ∀ (z : Fin 3 → ℂ) j, H (Function.update z j (z j + 2 * Real.pi)) = H z)
    (hHerm : ∀ x : Fin 3 → ℝ, (H (fun j => x j)).IsHermitian)
    (L μ : ℝ) (hLμ : L < μ)
    (hAbove : ∀ (x : Fin 3 → ℝ) i, L < (hHerm x).eigenvalues i)
    (hGap : ∀ (x : Fin 3 → ℝ) i, (hHerm x).eigenvalues i ≠ μ)
    (hOcc : ∀ x : Fin 3 → ℝ, Fintype.card {i // (hHerm x).eigenvalues i < μ} = r + 1) :
    let c : ℂ := ((L + μ) / 2 : ℝ)
    let R : ℝ := (μ - L) / 2
    let Q (z : Fin 3 → ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × (ℝ × ℝ)) := Q (wannierGappedMomentum p)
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
        (V (fun j => x j)).mulVecLin.range = (Q (fun j => x j)).mulVecLin.range) ∧
      0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin (r + 1)) (m n l : ℤ),
        ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
          M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|)) := by
  let c : ℂ := ((L + μ) / 2 : ℝ)
  let R : ℝ := (μ - L) / 2
  have hR : 0 < R := half_pos (sub_pos.mpr hLμ)
  have hCircle (x : Fin 3 → ℝ) (i : ι) : ((hHerm x).eigenvalues i : ℂ) ∉ sphere c R :=
    (wannier_fermi_cut_spectral_circle L μ _ (hAbove x i) (hGap x i)).1
  have hInside (x : Fin 3 → ℝ) (i : ι) :
      ((hHerm x).eigenvalues i : ℂ) ∈ ball c R ↔ (hHerm x).eigenvalues i < μ :=
    (wannier_fermi_cut_spectral_circle L μ _ (hAbove x i) (hGap x i)).2
  have hCount (x : Fin 3 → ℝ) :
      Fintype.card {i // ((hHerm x).eigenvalues i : ℂ) ∈ ball c R} = r + 1 := by
    simpa only [hInside x] using hOcc x
  exact wannier_gapped_hamiltonian_localization_iff H s hs hReal hHol hPer hHerm c hR hCircle hCount

end Coelestis.SolidElectronic
