import Coelestis.Plasma.WoltjerTorusL2InverseCurl
import LerayHopf.Torus.VelocityGalerkin
import ForMathlib.Analysis.Fourier.TorusContinuous

/-!
# Real transverse Galerkin expansion on the unit three-torus (PL-12)

A real Haar-L² magnetic field is solenoidal in the Leray–Hopf Fourier
sense and has zero mean in each component. Its Galerkin projections
pull back to transverse real Fourier polynomials on the unit cube.
The two conjugate coefficients for each frequency pair contribute a
single cosine–sine term. These polynomials converge strongly in the
physical cell L² norm. Each cutoff has the modal Coulomb inverse and the
exact squared inverse-curl amplitude. The frequency box and convergence use the
vendored Leray–Hopf Galerkin construction (v0.2.1, D-32).
This result concerns the flat torus with the harmonic mode removed.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set LerayHopf
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "Frequency" => (Fin 3 → ℤ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))
local notation "CellL2" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 cellMeasure)

/-- The unit cell maps to the three-torus with its normalized Haar measure. -/
lemma woltjer_unit_cube_quotient_measurePreserving :
    MeasurePreserving quotientMap cellMeasure haarTorus3 := by
  have h := measurePreserving_pi
    (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioc 0 1))
    (fun _ : Fin 3 => (volume : Measure UnitAddCircle))
    (f := fun _ (x : ℝ) => (x : UnitAddCircle))
    (fun _ => by simpa using UnitAddCircle.measurePreserving_mk 0)
  have hRestrict :
      Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioc 0 1)) =
        cellMeasure := by
    rw [← Measure.restrict_pi_pi, ← volume_pi]
    exact Measure.restrict_congr_set
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin 3 => (volume : Measure ℝ)))
  rw [hRestrict] at h
  rw [← volume_torus3_eq_haarTorus3, volume_pi]
  exact h

private def positiveMode (m : Frequency) : Prop :=
  0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1) ∨ (m 0 = 0 ∧ m 1 = 0 ∧ 0 < m 2)

private noncomputable def halfBox (n : ℕ) : Finset Frequency := by
  classical
  exact (fourierBox n).filter positiveMode

private theorem opposite_not_positive {m : Frequency} (hm : positiveMode m) :
    ¬ positiveMode (-m) := by
  simp only [positiveMode, Pi.neg_apply] at *
  omega

private theorem positive_or_negative {m : Frequency} (hm : m ≠ 0) :
    positiveMode m ∨ positiveMode (-m) := by
  have hNe : ¬ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hm
    funext i
    fin_cases i <;> assumption
  simp only [positiveMode, Pi.neg_apply]
  omega

private theorem neg_mem_box (n : ℕ) (m : Frequency) :
    -m ∈ fourierBox n ↔ m ∈ fourierBox n := by
  simp only [fourierBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
  constructor <;> intro h i <;> specialize h i <;> omega

private theorem sum_pair_halfBox (n : ℕ) (f : Frequency → ℝ) (h0 : f 0 = 0) :
    (∑ m ∈ fourierBox n, f m) = ∑ m ∈ halfBox n, (f m + f (-m)) := by
  classical
  let negBox := (fourierBox n).filter (fun m => positiveMode (-m))
  have hp (m : Frequency) : m ∈ halfBox n ↔ m ∈ fourierBox n ∧ positiveMode m :=
    Finset.mem_filter
  have hn (m : Frequency) : m ∈ negBox ↔ m ∈ fourierBox n ∧ positiveMode (-m) :=
    Finset.mem_filter
  have hSub : halfBox n ∪ negBox ⊆ fourierBox n := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ((hp m).mp hm).1
    · exact ((hn m).mp hm).1
  have hd : Disjoint (halfBox n) negBox := by
    refine Finset.disjoint_left.mpr fun m hm hneg => ?_
    exact opposite_not_positive ((hp m).mp hm).2 ((hn m).mp hneg).2
  have hNegSum : (∑ m ∈ negBox, f m) = ∑ m ∈ halfBox n, f (-m) := by
    apply Finset.sum_nbij' Neg.neg Neg.neg
    · intro m hm
      exact (hp (-m)).mpr ⟨(neg_mem_box n m).mpr ((hn m).mp hm).1, ((hn m).mp hm).2⟩
    · intro m hm
      exact (hn (-m)).mpr ⟨(neg_mem_box n m).mpr ((hp m).mp hm).1,
        by simpa using ((hp m).mp hm).2⟩
    · simp
    · simp
    · simp
  calc
    _ = ∑ m ∈ halfBox n ∪ negBox, f m := by
      symm
      apply Finset.sum_subset hSub
      intro m hm hmiss
      by_cases hm0 : m = 0
      · exact hm0 ▸ h0
      · rcases positive_or_negative hm0 with hpos | hneg
        · exact (hmiss (Finset.mem_union_left _ ((hp m).mpr ⟨hm, hpos⟩))).elim
        · exact (hmiss (Finset.mem_union_right _ ((hn m).mpr ⟨hm, hneg⟩))).elim
    _ = _ := by rw [Finset.sum_union hd, hNegSum, Finset.sum_add_distrib]

/-- The complexified coordinate projection agrees almost everywhere with pointwise evaluation. -/
lemma woltjer_l2vf_projComponentC_ae (i : Fin 3) (u : L2VF) :
    L2VF_projComponentC i u =ᵐ[haarTorus3] fun t => (u t i : ℂ) := by
  unfold L2VF_projComponentC L2VF_projComponent
  change ((RCLike.ofRealCLM (K := ℂ)).compLpL 2 haarTorus3)
        (((EuclideanSpace.proj i (𝕜 := ℝ)).compLpL 2 haarTorus3) u)
    =ᵐ[haarTorus3] _
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := haarTorus3)
      (RCLike.ofRealCLM (K := ℂ)) (((EuclideanSpace.proj i (𝕜 := ℝ)).compLpL 2 haarTorus3) u),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := haarTorus3)
      (EuclideanSpace.proj i (𝕜 := ℝ)) u] with x hx hy
  rw [hx, hy] <;> rfl

private noncomputable def coeffC (u : L2VF) (m : Frequency) (i : Fin 3) : ℂ :=
  mFourierCoeff3 (L2VF_projComponentC i u) m

private theorem coeffC_neg (u : L2VF) (m : Frequency) (i : Fin 3) :
    coeffC u (-m) i = starRingEnd ℂ (coeffC u m i) := by
  have hIntegral (m : Frequency) : coeffC u m i =
      ∫ t, UnitAddTorus.mFourier (-m) t • L2VF_projComponentC i u t ∂haarTorus3 :=
    UnitAddTorus.mFourierBasis_repr (d := Fin 3) _ _
  rw [hIntegral, hIntegral, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [woltjer_l2vf_projComponentC_ae i u] with t ht
  rw [ht]
  simp only [neg_neg, smul_eq_mul, map_mul, ← UnitAddTorus.mFourier_neg, Complex.conj_ofReal]

private noncomputable def realCoefficients (u : L2VF) (m : Frequency) : Point × Point :=
  (fun i => 2 * (coeffC u m i).re, fun i => -2 * (coeffC u m i).im)

private theorem realCoefficients_transverse (u : L2VF) (hDiv : DivFreeL2 u) (m : Frequency) :
    woltjerWaveVector m ⬝ᵥ (realCoefficients u m).1 = 0 ∧
      woltjerWaveVector m ⬝ᵥ (realCoefficients u m).2 = 0 := by
  have hRe := congrArg Complex.re (hDiv m)
  have hIm := congrArg Complex.im (hDiv m)
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.zero_re, Complex.zero_im,
    zero_mul, mul_zero, sub_zero, add_zero] at hRe hIm
  constructor <;> simp only [woltjerWaveVector, realCoefficients, dotProduct]
  · rw [show (∑ i, (m i : ℝ) * (2 * Real.pi) * (2 * (coeffC u m i).re)) =
      (2 * Real.pi * 2) * ∑ i, (m i : ℝ) * (coeffC u m i).re by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    simpa [coeffC] using congrArg (fun r : ℝ => (2 * Real.pi * 2) * r) hRe
  · rw [show (∑ i, (m i : ℝ) * (2 * Real.pi) * (-2 * (coeffC u m i).im)) =
      (2 * Real.pi * -2) * ∑ i, (m i : ℝ) * (coeffC u m i).im by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    simpa [coeffC] using congrArg (fun r : ℝ => (2 * Real.pi * -2) * r) hIm

private theorem realCoefficients_summable (u : L2VF) :
    Summable (fun m => woltjerModeInner (realCoefficients u m) (realCoefficients u m)) := by
  have h (i : Fin 3) : Summable (fun m => ‖coeffC u m i‖ ^ 2) :=
    LerayHopf.Torus.summable_norm_mFourierCoeff3_sq (L2VF_projComponentC i u)
  have hSum := (((h 0).add (h 1)).add (h 2)).mul_left 4
  refine hSum.congr fun m => ?_
  simp only [woltjerModeInner, realCoefficients, dotProduct, Fin.sum_univ_three,
    Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem scalar_projection_eq_sum (n : ℕ) (f : L2C) :
    fourierProjection_n n f =
      ∑ m ∈ fourierBox n, mFourierCoeff3 f m • torus3_mFourierBasis m := by
  apply torus3_mFourierBasis.repr.injective
  apply lp.ext
  funext k
  change mFourierCoeff3 (fourierProjection_n n f) k = _
  rw [fourierProjection_n_mFourierCoeff]
  simp only [HilbertBasis.repr_apply_apply, inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp torus3_mFourierBasis.orthonormal]
  by_cases hk : k ∈ fourierBox n
  · rw [if_pos hk, Finset.sum_eq_single_of_mem k hk]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
  · rw [if_neg hk]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ k := fun h => hk (h ▸ hj)
    simp [hne, Ne.symm hne]

private theorem component_projection_ae (u : L2VF) (n : ℕ) (i : Fin 3) :
    (fun t => velocityProjection_n n u t i) =ᵐ[haarTorus3]
      fun t => ∑ m ∈ fourierBox n, (coeffC u m i * UnitAddTorus.mFourier m t).re := by
  have hEq : L2VF_projComponentC i (velocityProjection_n n u) =
      ∑ m ∈ fourierBox n, coeffC u m i • torus3_mFourierBasis m := by
    rw [velocityProjection_n_component_comm]
    exact scalar_projection_eq_sum n (L2VF_projComponentC i u)
  have hModes : ∀ᵐ t ∂haarTorus3, ∀ m : Frequency,
      torus3_mFourierBasis m t = UnitAddTorus.mFourier m t :=
    ae_all_iff.mpr fun m => by
      have hBasis : torus3_mFourierBasis m = UnitAddTorus.mFourierLp 2 m :=
        congrFun (UnitAddTorus.coe_mFourierBasis (d := Fin 3)) m
      rw [hBasis]
      exact UnitAddTorus.coeFn_mFourierLp 2 m
  have hSmul : ∀ᵐ t ∂haarTorus3, ∀ m : Frequency,
      (coeffC u m i • torus3_mFourierBasis m : L2C) t =
        coeffC u m i * torus3_mFourierBasis m t :=
    ae_all_iff.mpr fun m => by
      filter_upwards [Lp.coeFn_smul (coeffC u m i) (torus3_mFourierBasis m)] with t ht
      exact ht
  have hProj := woltjer_l2vf_projComponentC_ae i (velocityProjection_n n u)
  rw [hEq] at hProj
  filter_upwards [hProj, hModes, hSmul,
    Lp.coeFn_fun_finsetSum (fourierBox n) (fun m => coeffC u m i • torus3_mFourierBasis m)]
    with t ht hp hm hs
  rw [hs] at ht
  have h := congrArg Complex.re ht
  simpa only [Complex.re_sum, Complex.ofReal_re, hm, hp] using h.symm

private theorem real_mode_at_cell (u : L2VF) (m : Frequency) (i : Fin 3) (x : Point) :
    2 * (coeffC u m i * UnitAddTorus.mFourier m (quotientMap x)).re =
      (realCoefficients u m).1 i * Real.cos (woltjerWaveVector m ⬝ᵥ x) +
        (realCoefficients u m).2 i * Real.sin (woltjerWaveVector m ⬝ᵥ x) := by
  rw [ForMathlib.mFourier_apply_coe]
  have hPhase : (2 : ℂ) * Real.pi * Complex.I *
      (∑ j, (m j : ℂ) * (x j : ℂ)) =
        ((woltjerWaveVector m ⬝ᵥ x : ℝ) : ℂ) * Complex.I := by
    simp only [woltjerWaveVector, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hPhase, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [realCoefficients]
  ring

private theorem real_sum_at_cell (u : L2VF)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0)
    (n : ℕ) (i : Fin 3) (x : Point) :
    (∑ m ∈ fourierBox n, (coeffC u m i * UnitAddTorus.mFourier m (quotientMap x)).re) =
      woltjerSynthesis (fun m : {m // m ∈ halfBox n} => woltjerWaveVector m.1)
        (fun m => realCoefficients u m.1) x i := by
  classical
  rw [sum_pair_halfBox _ _ (by simp [coeffC, hMean])]
  unfold woltjerSynthesis
  rw [Finset.univ_eq_attach, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeffC_neg, UnitAddTorus.mFourier_neg, ← map_mul, Complex.conj_re, ← two_mul]
  exact real_mode_at_cell u m.val i x

/-- The projections of a mean-zero solenoidal field are nonredundant
transverse Fourier polynomials converging strongly on the physical cell. -/
theorem woltjer_torus_galerkin_real_expansion (u : L2VF)
    (hDiv : DivFreeL2 u)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) :
    ∃ (hMeasure : MeasurePreserving quotientMap cellMeasure haarTorus3)
      (s : ℕ → Finset Frequency) (p : Frequency → Point × Point),
      Monotone s ∧
      (∀ n, s n ⊆ fourierBox n) ∧
      (∀ n m l, m ∈ s n → l ∈ s n → m ≠ -l) ∧
      (∀ m, m ≠ 0 → ∃ n, m ∈ s n ∨ -m ∈ s n) ∧
      Summable (fun m => woltjerModeInner (p m) (p m)) ∧
      (∀ m, woltjerWaveVector m ⬝ᵥ (p m).1 = 0 ∧
        woltjerWaveVector m ⬝ᵥ (p m).2 = 0) ∧
      let P := fun n => woltjerSynthesis
        (fun m : {m // m ∈ s n} => woltjerWaveVector m.1) (fun m => p m.1)
      ∃ hP : ∀ n, MemLp (fun x => asVector (P n x)) 2 cellMeasure,
        (∀ n, (hP n).toLp _ =
          Lp.compMeasurePreserving quotientMap hMeasure (velocityProjection_n n u)) ∧
        (∀ n,
          let k := fun m : {m // m ∈ s n} => woltjerWaveVector m.1
          let a := fun m => woltjerModePotential (k m) (p m.1)
          let A := woltjerSynthesis k a
          (∀ x, woltjerCurl A x = P n x ∧ woltjerDivergence A x = 0) ∧
            ∀ m, woltjerModeInner (a m) (a m) =
              woltjerModeInner (p m.1) (p m.1) / (k m ⬝ᵥ k m)) ∧
        Tendsto (fun n => (hP n).toLp _) atTop
          (𝓝 (Lp.compMeasurePreserving quotientMap hMeasure u : CellL2)) := by
  classical
  let hMeasure := woltjer_unit_cube_quotient_measurePreserving
  let P := fun n => woltjerSynthesis
    (fun m : {m // m ∈ halfBox n} => woltjerWaveVector m.1) (fun m => realCoefficients u m.1)
  let v : ℕ → CellL2 := fun n => Lp.compMeasurePreserving quotientMap hMeasure
      (velocityProjection_n n u)
  have hRep (n : ℕ) : v n =ᵐ[cellMeasure] fun x => asVector (P n x) := by
    have hComp : ∀ᵐ x ∂cellMeasure, ∀ i, velocityProjection_n n u (quotientMap x) i =
        ∑ m ∈ fourierBox n, (coeffC u m i * UnitAddTorus.mFourier m (quotientMap x)).re :=
      ae_all_iff.mpr (fun i => hMeasure.quasiMeasurePreserving.ae (component_projection_ae u n i))
    filter_upwards [Lp.coeFn_compMeasurePreserving (velocityProjection_n n u) hMeasure, hComp]
      with x hx hy
    rw [hx]
    apply WithLp.ofLp_injective 2
    funext i
    exact (hy i).trans (real_sum_at_cell u hMean n i x)
  have hP (n : ℕ) : MemLp (fun x => asVector (P n x)) 2 cellMeasure :=
    (memLp_congr_ae (hRep n)).mp (Lp.memLp (v n))
  have hEq (n : ℕ) : (hP n).toLp _ = v n :=
    Lp.ext ((hP n).coeFn_toLp.trans (hRep n).symm)
  have hTendsto : Tendsto v atTop
      (𝓝 (Lp.compMeasurePreserving quotientMap hMeasure u : CellL2)) :=
    ((Lp.isometry_compMeasurePreserving hMeasure).continuous.tendsto u).comp
      (velocityProjection_n_tendsto u)
  have hOpp (n : ℕ) (m l : Frequency) (hm : m ∈ halfBox n)
      (hl : l ∈ halfBox n) : m ≠ -l := by
    intro hEq
    have hp : positiveMode m := (Finset.mem_filter.mp hm).2
    have hq : positiveMode l := (Finset.mem_filter.mp hl).2
    rw [hEq] at hp
    exact opposite_not_positive hq hp
  have hTrans := realCoefficients_transverse u hDiv
  refine ⟨hMeasure, halfBox, realCoefficients u, ?_, ?_, hOpp, ?_, realCoefficients_summable u,
    hTrans, hP, hEq, ?_, ?_⟩
  · intro n l hnl
    exact Finset.filter_subset_filter _ (fourierBox_monotone hnl)
  · exact fun n => Finset.filter_subset _ _
  · intro m hm
    obtain ⟨n, hn⟩ := fourierBox_exhausts m
    refine ⟨n, ?_⟩
    rcases positive_or_negative hm with hpos | hneg
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn, hpos⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨(neg_mem_box n m).mpr hn, hneg⟩)
  · intro n
    dsimp only
    have hNZ (m : {m // m ∈ halfBox n}) :
        woltjerWaveVector m.1 ⬝ᵥ woltjerWaveVector m.1 ≠ 0 := by
      intro hz
      have hVec := dotProduct_self_eq_zero.mp hz
      have hm : m.1 = 0 := by
        funext i
        have hi := congrFun hVec i
        change (m.1 i : ℝ) * (2 * Real.pi) = 0 at hi
        change m.1 i = 0
        exact_mod_cast (mul_eq_zero.mp hi).resolve_right (by positivity : 2 * Real.pi ≠ 0)
      exact hOpp n m.1 m.1 m.2 m.2 (by simp [hm])
    have hPot := woltjer_torus_polynomial_potential
      (fun m : {m // m ∈ halfBox n} => m.1) (fun m => realCoefficients u m.1)
      hNZ (fun m => (hTrans m.1).1) (fun m => (hTrans m.1).2)
    exact ⟨fun x => ⟨hPot.2.1 x, hPot.2.2 x⟩, fun m =>
      woltjer_mode_potential_sq_eq _ _ (hNZ m) (hTrans m.1).1 (hTrans m.1).2⟩
  · change Tendsto (fun n => (hP n).toLp _) atTop
      (𝓝 (Lp.compMeasurePreserving quotientMap hMeasure u : CellL2))
    simp_rw [hEq]
    exact hTendsto

end Coelestis.Plasma
