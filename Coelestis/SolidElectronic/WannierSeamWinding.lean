import Coelestis.SolidElectronic.WannierRankOneDichotomy
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# BS-15 · Winding of the cylinder seam and quantization of projector flux

The overlap of a normalized rank-one section on the two edges of a unit
cylinder is a unit complex loop. Its topological winding is the Mathlib
fundamental-group winding of the loop transferred to AddCircle (2π).
The integrated angular velocity constructs a real lift. Stokes identifies
its endpoint difference with the projector trace-curvature flux, so the
integer is independent of the cylinder section. Its vanishing is
equivalent to exponential localization for the finite-dimensional analytic
rank-one projector.

The convention uses the right-edge orbital equal to the seam scalar times
the left-edge orbital. For the projector formula and the localization
criterion see Brouder et al., Eq. (4),
https://doi.org/10.1103/PhysRevLett.98.046402. For the matching matrix see
Cornean, Monaco and Teufel, §3, https://arxiv.org/abs/1603.06752.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set
open scoped BigOperators ComplexConjugate unitInterval Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- Unit complex phases transferred to the additive circle of period 2π. -/
noncomputable def wannierSeamAngle (z : ℂ) (hz : ‖z‖ = 1) : AddCircle (2 * Real.pi) :=
  AddCircle.homeomorphCircle'.symm ⟨z, by
    change dist z 0 = 1
    simpa only [dist_zero_right] using hz⟩

/-- The cylinder seam as an actual loop in the additive circle. -/
noncomputable def wannierSeamLoop (g : ℝ → ℂ) (hg : Continuous g)
    (hUnit : ∀ y, ‖g y‖ = 1) (hClose : g 1 = g 0) :
    Path (wannierSeamAngle (g 0) (hUnit 0)) (wannierSeamAngle (g 0) (hUnit 0)) where
  toFun y := wannierSeamAngle (g y) (hUnit y)
  continuous_toFun := by
    unfold wannierSeamAngle
    apply AddCircle.homeomorphCircle'.symm.continuous_toFun.comp
    exact (hg.comp continuous_subtypeVal).subtype_mk (fun y => by
      change dist (g y) 0 = 1
      simpa only [dist_zero_right] using hUnit y)
  source' := rfl
  target' := by
    change wannierSeamAngle (g 1) _ = wannierSeamAngle (g 0) _
    unfold wannierSeamAngle
    exact congrArg AddCircle.homeomorphCircle'.symm (Circle.ext hClose)

/-- The integer fundamental-group winding of the seam loop. -/
noncomputable def wannierSeamWinding (g : ℝ → ℂ) (hg : Continuous g)
    (hUnit : ∀ y, ‖g y‖ = 1) (hClose : g 1 = g 0) : ℤ :=
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  AddCircle.windingNumber (.of (.mk (wannierSeamLoop g hg hUnit hClose)))

private lemma seam_conj_mul_self (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- Integrating the angular velocity and dividing by 2π computes the
topological winding of a smooth unit complex loop. -/
theorem wannier_seam_winding_eq_integral (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1) (hClose : g 1 = g 0) :
    (wannierSeamWinding g hg.continuous hUnit hClose : ℝ) =
      (∫ y in (0 : ℝ)..1, (conj (g y) * deriv g y).im) / (2 * Real.pi) := by
  let rate (y : ℝ) : ℝ := (conj (g y) * deriv g y).im
  have hRate : Continuous rate :=
    Complex.imCLM.continuous.comp
      ((Complex.conjCLE.continuous.comp hg.continuous).mul (hg.continuous_deriv_one))
  let θ (y : ℝ) : ℝ := (g 0).arg + ∫ t in (0 : ℝ)..y, rate t
  have hθ (y : ℝ) : HasDerivAt θ (rate y) y := by
    have hInt := intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable 0 y)
      (hRate.stronglyMeasurableAtFilter volume (nhds y)) hRate.continuousAt
    exact hInt.const_add _
  have hθCont : Continuous θ := continuous_iff_continuousAt.mpr fun y => (hθ y).continuousAt
  have hθ0 : θ 0 = (g 0).arg := by simp [θ]
  have hODE (y : ℝ) : deriv g y = ((rate y : ℝ) : ℂ) * Complex.I * g y := by
    have hd := (hg.differentiable one_ne_zero y).hasDerivAt
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hd
    have hProduct : HasDerivAt (fun t => conj (g t) * g t)
        (conj (deriv g y) * g y + conj (g y) * deriv g y) y := hc.fun_mul hd
    have hZero := hProduct.deriv
    rw [show (fun t => conj (g t) * g t) = fun _ => (1 : ℂ) from
      funext fun t => seam_conj_mul_self _ (hUnit t), deriv_const] at hZero
    have hReal : (conj (g y) * deriv g y).re = 0 := by
      have he := congrArg Complex.re hZero
      simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im] at he ⊢
      nlinarith
    have hPure : conj (g y) * deriv g y = ((rate y : ℝ) : ℂ) * Complex.I := by
      have h := Complex.re_add_im (conj (g y) * deriv g y)
      simpa only [hReal, Complex.ofReal_zero, zero_add, rate] using h.symm
    calc
      deriv g y = (conj (g y) * g y) * deriv g y := by
        rw [seam_conj_mul_self _ (hUnit y), one_mul]
      _ = (conj (g y) * deriv g y) * g y := by ring
      _ = _ := by rw [hPure]
  have hAtZero : Complex.exp (((g 0).arg : ℂ) * Complex.I) = g 0 := by
    simpa only [hUnit, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (g 0)
  let untwisted (y : ℝ) : ℂ := Complex.exp (-(θ y : ℂ) * Complex.I) * g y
  have hConstant (y : ℝ) : HasDerivAt untwisted 0 y := by
    have hθComplex := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hθ y)
    have hExp := ((hθComplex.neg).mul_const Complex.I).cexp
    have hProd := hExp.fun_mul (hg.differentiable one_ne_zero y).hasDerivAt
    change HasDerivAt untwisted
      (Complex.exp (-(θ y : ℂ) * Complex.I) * (-(rate y : ℂ) * Complex.I) * g y +
        Complex.exp (-(θ y : ℂ) * Complex.I) * deriv g y) y at hProd
    have hCancel :
        Complex.exp (-(θ y : ℂ) * Complex.I) * (-(rate y : ℂ) * Complex.I) * g y +
          Complex.exp (-(θ y : ℂ) * Complex.I) * deriv g y = 0 := by
      rw [hODE]
      ring
    rwa [hCancel] at hProd
  have hNegExp (t : ℝ) :
      Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  have hUntwistedZero : untwisted 0 = 1 := by
    change Complex.exp (-(θ 0 : ℂ) * Complex.I) * g 0 = 1
    rw [hθ0]
    calc
      _ = Complex.exp (-((g 0).arg : ℂ) * Complex.I) *
          Complex.exp (((g 0).arg : ℂ) * Complex.I) :=
        congrArg (fun z => Complex.exp (-((g 0).arg : ℂ) * Complex.I) * z) hAtZero.symm
      _ = 1 := (mul_comm _ _).trans (hNegExp _)
  have hPhase (y : ℝ) : Complex.exp ((θ y : ℂ) * Complex.I) = g y := by
    have he := is_const_of_deriv_eq_zero (fun t => (hConstant t).differentiableAt)
      (fun t => (hConstant t).deriv) y 0
    rw [hUntwistedZero] at he
    calc
      Complex.exp ((θ y : ℂ) * Complex.I) =
          Complex.exp ((θ y : ℂ) * Complex.I) * untwisted y := by rw [he, mul_one]
      _ = g y := by
        change Complex.exp ((θ y : ℂ) * Complex.I) *
          (Complex.exp (-(θ y : ℂ) * Complex.I) * g y) = g y
        rw [← mul_assoc, hNegExp, one_mul]
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  let lift : C(I, ℝ) := ⟨fun t => θ t, hθCont.comp continuous_subtypeVal⟩
  have hLift : (fun r : ℝ => (r : AddCircle (2 * Real.pi))) ∘ lift =
      wannierSeamLoop g hg.continuous hUnit hClose := by
    funext t
    apply AddCircle.homeomorphCircle'.injective
    change AddCircle.homeomorphCircle' (θ (t : ℝ) : AddCircle (2 * Real.pi)) =
      AddCircle.homeomorphCircle' (wannierSeamAngle (g t) (hUnit t))
    rw [AddCircle.homeomorphCircle'_apply_mk]
    let u : Circle := ⟨g t, by
      change dist (g t) 0 = 1
      simpa only [dist_zero_right] using hUnit t⟩
    change Circle.exp (θ (t : ℝ)) = AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm u)
    exact (Circle.ext (hPhase t)).trans (AddCircle.homeomorphCircle'.apply_symm_apply u).symm
  have hWinding := AddCircle.windingNumber_eq_div
    (wannierSeamLoop g hg.continuous hUnit hClose) lift hLift
  change (wannierSeamWinding g hg.continuous hUnit hClose : ℝ) = _ at hWinding
  rw [hWinding]
  change (θ 1 - θ 0) / (2 * Real.pi) = _
  simp [θ, rate]

/-- Every smooth normalized cylinder section computes the same projector flux
through the winding of its seam overlap. -/
theorem wannier_cylinder_winding_eq_projector_flux {ι : Type*} [Fintype ι]
    (Q : ℝ × ℝ → Matrix ι ι ℂ) (u : ι → ℝ × ℝ → ℂ)
    (hDiff : ∀ i j, Differentiable ℝ (fun k => Q k i j))
    (hRank : ∀ k, (Q k).rank = 1) (hHerm : ∀ k, (Q k).IsHermitian)
    (hPer : ∀ y, Q (1, y) = Q (0, y))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hFixed : ∀ k, k.1 ∈ Icc (0 : ℝ) 1 → Q k *ᵥ (fun i => u i k) = fun i => u i k) :
    ∃ (hg : Continuous (wannierCylinderEdgeOverlap u))
      (hUnit : ∀ y, ‖wannierCylinderEdgeOverlap u y‖ = 1)
      (hClose : wannierCylinderEdgeOverlap u 1 = wannierCylinderEdgeOverlap u 0),
      (wannierSeamWinding (wannierCylinderEdgeOverlap u) hg hUnit hClose : ℝ) =
        (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature Q (1, 0) (0, 1) k) /
          (2 * Real.pi) := by
  let g := wannierCylinderEdgeOverlap u
  obtain ⟨hg, hUnit, hSeam⟩ := wannier_rank_one_cylinder_edge_phase Q u hu hNorm hPer
    (fun y => hRank (0, y)) (fun y => hFixed (0, y) (by norm_num))
    (fun y => hFixed (1, y) (by norm_num))
  have hClose : g 1 = g 0 := by simp only [g, wannierCylinderEdgeOverlap, hVertical]
  have hSmooth : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  refine ⟨hSmooth.continuous, hUnit, hClose, ?_⟩
  rw [wannier_seam_winding_eq_integral g hSmooth hUnit hClose]
  congr 1
  calc
    _ = ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
        (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k :=
      (wannier_cylinder_flux_eq_seam_integral u g hu hSmooth hUnit hNorm hVertical hSeam).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro k hk
      exact (wannier_rank_one_cell_projector_curvature Q u hDiff hu hNorm
        hRank hHerm hFixed k hk).symm

/-- The normalized projector flux determines a unique integer, and
exponential localization holds exactly when that integer is zero. -/
theorem wannier_rank_one_flux_quantization_and_localization {ι : Type*} [Fintype ι]
    (P : (Fin 2 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 2 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 2 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun z => P z i j) s)
    (hPer : ∀ (z : Fin 2 → ℂ) j, P (Function.update z j (z j + 2 * Real.pi)) = P z)
    (hIdem : ∀ x : Fin 2 → ℝ, P (fun j => x j) * P (fun j => x j) = P (fun j => x j))
    (hRank : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).rank = 1)
    (hHerm : ∀ x : Fin 2 → ℝ, (P (fun j => x j)).IsHermitian)
    : ∃! n : ℤ, (n : ℝ) = wannierUnitProjectorFlux P / (2 * Real.pi) ∧
      (n = 0 ↔ WannierExponentiallyLocalizedLineFrame P s) := by
  classical
  let E := ι → ℂ
  let M := wannierUnitCylinderProjector P
  let asCLM : Matrix ι ι ℂ →L[ℂ] (E →L[ℂ] E) :=
    LinearMap.toContinuousLinearMap
      (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)
  let Q (p : ℝ × ℝ) : E →L[ℂ] E := asCLM (M p)
  let realPack (p : ℝ × ℝ) : Fin 2 → ℝ := ![2 * Real.pi * p.1, 2 * Real.pi * p.2]
  let pack (p : ℝ × ℝ) : Fin 2 → ℂ := fun j => realPack p j
  have hMPack (p : ℝ × ℝ) : M p = P (pack p) := by
    change P _ = P _
    apply congrArg P
    funext j
    fin_cases j <;> rfl
  have hPack : ContDiff ℝ 2 pack := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hSmooth : ContDiff ℝ 2 M := by
    change ContDiff ℝ 2 (fun p i j => M p i j)
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    apply contDiff_iff_contDiffAt.mpr
    intro p
    have ha : AnalyticAt ℂ (fun z => P z i j) (pack p) :=
      hAnalytic i j _ (hReal (realPack p))
    have hr : AnalyticAt ℝ (fun z => P z i j) (pack p) := ha.restrictScalars
    have hc : ContDiffAt ℝ 2 (fun q => P (pack q) i j) p :=
      hr.contDiffAt.comp p hPack.contDiffAt
    simpa only [← hMPack] using hc
  have hQ : ContDiff ℝ 2 Q := (asCLM.restrictScalars ℝ).contDiff.comp hSmooth
  have hQEval (p : ℝ × ℝ) (v : E) : Q p v = M p *ᵥ v := rfl
  have hMRank (p : ℝ × ℝ) : (M p).rank = 1 := by rw [hMPack]; exact hRank (realPack p)
  have hMIdem (p : ℝ × ℝ) : M p * M p = M p := by rw [hMPack]; exact hIdem (realPack p)
  have hQPer (x : ℝ) : Function.Periodic (fun y => Q (x, y)) 1 := by
    intro y
    have he : pack (x, y + 1) = Function.update (pack (x, y)) 1 (pack (x, y) 1 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [pack, realPack, mul_add, Complex.ofReal_add, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    change asCLM (M (x, y + 1)) = asCLM (M (x, y))
    rw [hMPack, hMPack, he, hPer]
  have hQIdem (p : ℝ × ℝ) (v : E) : Q p (Q p v) = Q p v := by
    simp only [hQEval, mulVec_mulVec, hMIdem]
  have hQNonzero (y : ℝ) : ∃ v, Q (0, y) v ≠ 0 := by
    by_contra! h
    have hZero : M (0, y) = 0 := by
      ext i j
      have hc := congrFun (h (Pi.single j 1)) i
      change (Q (0, y) (Pi.single j 1)) i = 0 at hc
      simpa only [hQEval, mulVec_single_one, col_apply, Matrix.zero_apply] using hc
    have hR := hMRank (0, y)
    rw [hZero, Matrix.rank_zero] at hR
    exact Nat.zero_ne_one hR
  have hQLine (y : ℝ) (v w : E) (hv : Q (0, y) v = v) (hw : Q (0, y) w = w)
      (hvn : v ≠ 0) : ∃ c : ℂ, w = c • v := by
    have hRange : Submodule.span ℂ {v} = (M (0, y)).mulVecLin.range := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨v, hv⟩
      · rw [finrank_range_mulVecLin, hMRank, finrank_span_singleton hvn]
    have hMem : w ∈ Submodule.span ℂ {v} := by
      rw [hRange]
      exact ⟨w, hw⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hMem
    exact ⟨c, hc.symm⟩
  obtain ⟨u, hu, huPer, huNorm, hFixed⟩ :=
    wannier_rank_one_cylinder_projector_section Q hQ hQPer hQIdem hQNonzero hQLine
  have hMPer (y : ℝ) : M (1, y) = M (0, y) := by
    have he : pack (1, y) = Function.update (pack (0, y)) 0 (pack (0, y) 0 + 2 * Real.pi) := by
      funext j
      fin_cases j <;> simp [pack, realPack, Complex.ofReal_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hMPack, hMPack, he, hPer]
  have hMHerm (p : ℝ × ℝ) : (M p).IsHermitian := by
    rw [hMPack]
    exact hHerm (realPack p)
  have hMDiff (i j : ι) : Differentiable ℝ (fun p => M p i j) := by
    have hEntries : ContDiff ℝ 2 (fun p i j => M p i j) := hSmooth
    exact ((contDiff_pi.mp ((contDiff_pi.mp hEntries) i)) j).differentiable (by norm_num)
  obtain ⟨hg, hUnit, hClose, hEq⟩ := wannier_cylinder_winding_eq_projector_flux M u
    hMDiff hMRank hMHerm hMPer hu huNorm huPer hFixed
  let n := wannierSeamWinding (wannierCylinderEdgeOverlap u) hg hUnit hClose
  have hn : (n : ℝ) = wannierUnitProjectorFlux P / (2 * Real.pi) := hEq
  have hT : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hCriterion : n = 0 ↔ WannierExponentiallyLocalizedLineFrame P s := by
    rw [← wannier_rank_one_flux_zero_iff_exponential_localization P s hs hReal hAnalytic
      hPer hIdem hRank hHerm]
    constructor
    · intro hz
      rw [hz, Int.cast_zero] at hn
      exact (div_eq_zero_iff.mp hn.symm).resolve_right hT
    · intro hz
      rw [hz, zero_div] at hn
      exact_mod_cast hn
  refine ⟨n, ⟨hn, hCriterion⟩, ?_⟩
  intro m hm
  exact_mod_cast (hm.1.trans hn.symm)


end Coelestis.SolidElectronic
