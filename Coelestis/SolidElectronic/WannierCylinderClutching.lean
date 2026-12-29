import Coelestis.SolidElectronic.WannierContinuousChernObstruction

/-!
# BS-15 · Rank-one Bloch cylinder gluing from zero Berry flux

A smooth normalized orbital is given on a unit momentum cylinder, with the
two vertical edges related by a smooth unit complex scalar. With the imaginary
part convention for the Berry connection, Stokes' theorem expresses the flux
as the integral of the edge scalar's angular velocity. Integrating that
velocity and fixing its initial phase gives a real phase on the interval.
Zero flux makes its endpoint values equal. The resulting phase correction
glues the orbital to a continuous normalized section of the same line on the
two-torus.

The cylinder gauge construction adapts the matching-matrix approach of
Cornean, Monaco and Teufel, §3, https://arxiv.org/abs/1603.06752.
For the localization dichotomy see Brouder et al.,
https://doi.org/10.1103/PhysRevLett.98.046402.
Scope: constructing the cylinder orbital from a Bloch projector, higher rank,
three-dimensional gluing, and analytic regularization are separate steps.
Catalogue parent: BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Coelestis.SolidElectronic

private lemma clutching_conj_mul_self (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- Integrating the cylinder's Berry curvature measures the change in seam phase. -/
theorem wannier_cylinder_flux_eq_seam_integral {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (g : ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1)
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hSeam : ∀ i y, u i (1, y) = g y * u i (0, y)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) =
      ∫ y in (0 : ℝ)..1, (conj (g y) * deriv g y).im := by
  let Ax := berrySectionConnection u (1, 0)
  let Ay := berrySectionConnection u (0, 1)
  have hConn (v : ℝ × ℝ) : ContDiff ℝ 1 (berrySectionConnection u v) := by
    unfold berrySectionConnection
    apply Complex.imCLM.contDiff.comp
    apply ContDiff.sum
    intro i _
    have hd := (hu i).fderiv_right (m := 1) (by norm_num)
    exact (Complex.conjCLE.contDiff.comp ((hu i).of_le (by norm_num))).mul
      (hd.clm_apply contDiff_const)
  have hAx : ContDiff ℝ 1 Ax := hConn _
  have hAy : ContDiff ℝ 1 Ay := hConn _
  have hDX (i : ι) (x y : ℝ) : deriv (fun t => u i (t, y)) x =
      fderiv ℝ (u i) (x, y) (1, 0) := by
    have hp : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (((hu i).differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  have hDY (i : ι) (x y : ℝ) : deriv (fun t => u i (x, t)) y =
      fderiv ℝ (u i) (x, y) (0, 1) := by
    have hp : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (((hu i).differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt y hp).deriv
  have hHorizontal (x : ℝ) : Ax (x, 1) = Ax (x, 0) := by
    dsimp only [Ax, berrySectionConnection]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hVertical i x, ← hDX, ← hDX, funext (hVertical i)]
  have hJump (y : ℝ) : Ay (1, y) - Ay (0, y) = (conj (g y) * deriv g y).im := by
    have hDeriv (i : ι) :
        fderiv ℝ (u i) (1, y) (0, 1) =
          deriv g y * u i (0, y) + g y * fderiv ℝ (u i) (0, y) (0, 1) := by
      rw [← hDY, funext (hSeam i)]
      have hPath : HasDerivAt (fun t : ℝ => ((0 : ℝ), t)) (0, 1) y :=
        (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id' y)
      have hLeft : HasDerivAt (fun t => u i (0, t))
          (fderiv ℝ (u i) (0, y) (0, 1)) y :=
        ((hu i).differentiable (by decide) (0, y)).hasFDerivAt.comp_hasDerivAt y hPath
      exact ((hg.differentiable one_ne_zero y).hasDerivAt.fun_mul hLeft).deriv
    have hTerms :
        (∑ i, conj (u i (1, y)) * fderiv ℝ (u i) (1, y) (0, 1)) =
          (conj (g y) * deriv g y + ∑ i, conj (u i (0, y)) * fderiv ℝ (u i) (0, y) (0, 1)) := by
      calc
        _ = ∑ i, ((conj (g y) * deriv g y) * (conj (u i (0, y)) * u i (0, y)) +
            conj (u i (0, y)) * fderiv ℝ (u i) (0, y) (0, 1)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hSeam i y, hDeriv i, map_mul, mul_add]
          have hgOne := clutching_conj_mul_self (g y) (hUnit y)
          rw [show (conj (g y) * conj (u i (0, y))) *
              (g y * fderiv ℝ (u i) (0, y) (0, 1)) =
              (conj (g y) * g y) * (conj (u i (0, y)) * fderiv ℝ (u i) (0, y) (0, 1)) by
                ring, hgOne, one_mul]
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hNorm, mul_one]
    dsimp only [Ay, berrySectionConnection]
    rw [hTerms, Complex.add_im, add_sub_cancel_right]
  have hIntegrable : IntegrableOn (berryConnectionCurl Ax Ay)
      (Icc ((0, 0) : ℝ × ℝ) (1, 1)) := by
    have hRight := hAy.continuous_fderiv_apply one_ne_zero |>.comp
      (continuous_id.prodMk (continuous_const (y := ((1 : ℝ), (0 : ℝ)))))
    have hTop := hAx.continuous_fderiv_apply one_ne_zero |>.comp
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (1 : ℝ)))))
    exact (hRight.sub hTop).continuousOn.integrableOn_compact isCompact_Icc
  have hStokes := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    Ay (fun k => -Ax k) (fderiv ℝ Ay) (fun k => -fderiv ℝ Ax k)
    (0, 0) (1, 1) (by norm_num [Prod.le_def])
    hAy.continuous.continuousOn hAx.continuous.neg.continuousOn
    (fun k _ => (hAy.differentiable one_ne_zero k).hasFDerivAt)
    (fun k _ => ((hAx.differentiable one_ne_zero k).hasFDerivAt).neg)
    (by simpa only [berryConnectionCurl, sub_eq_add_neg, ContinuousLinearMap.neg_apply]
      using! hIntegrable)
  change (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl Ax Ay k) = _
  have hEdges : (fun x : ℝ => -Ax (x, 1)) = (fun x : ℝ => -Ax (x, 0)) :=
    funext fun x => congrArg Neg.neg (hHorizontal x)
  simp only [hEdges, sub_self, zero_add, ContinuousLinearMap.neg_apply,
    ← sub_eq_add_neg] at hStokes
  unfold berryConnectionCurl
  rw [hStokes]
  have hInterval (x : ℝ) :
      IntervalIntegrable (fun y => Ay (x, y)) volume 0 1 :=
    (hAy.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub (hInterval 1) (hInterval 0)]
  exact intervalIntegral.integral_congr (fun y _ => hJump y)

private lemma clutching_descend_square (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (hx : ∀ y, f (0, y) = f (1, y)) (hy : ∀ x, f (x, 0) = f (x, 1)) :
    ∃ v : C(UnitAddCircle × UnitAddCircle, ℂ),
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        v ((x : UnitAddCircle), (y : UnitAddCircle)) = f (x, y) := by
  have liftAgrees (a : ℝ → ℂ) (ha : a 0 = a 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      AddCircle.liftIco 1 0 a (t : UnitAddCircle) = a t := by
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, hlt⟩
    · have hEnd : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
        simpa only [zero_add] using AddCircle.coe_add_period (1 : ℝ) 0
      rw [hEnd, AddCircle.liftIco_zero_coe_apply (by norm_num : (0 : ℝ) ∈ Ico 0 1), ha]
  let liftX (q : UnitAddCircle) (y : ℝ) : ℂ := AddCircle.liftIco 1 0 (fun x => f (x, y)) q
  let lifted (q : UnitAddCircle × UnitAddCircle) : ℂ := AddCircle.liftIco 1 0 (liftX q.1) q.2
  have hLiftEdges (q : UnitAddCircle) : liftX q 0 = liftX q 1 := by
    have heq : (fun x : ℝ => f (x, 0)) = fun x => f (x, 1) := funext hy
    simp only [liftX, heq]
  have hValue (x : ℝ) (hxMem : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hyMem : y ∈ Icc (0 : ℝ) 1) :
      lifted ((x : UnitAddCircle), (y : UnitAddCircle)) = f (x, y) := by
    change AddCircle.liftIco 1 0 (liftX (x : UnitAddCircle)) (y : UnitAddCircle) = f (x, y)
    rw [liftAgrees (liftX (x : UnitAddCircle)) (hLiftEdges (x : UnitAddCircle)) y hyMem]
    exact liftAgrees (fun t => f (t, y)) (hx y) x hxMem
  let Cell := Icc (0 : ℝ) 1
  let q : Cell × Cell → UnitAddCircle × UnitAddCircle := fun p => (p.1.val, p.2.val)
  have hCoerce : Continuous (fun t : ℝ => (t : UnitAddCircle)) := AddCircle.continuous_mk' 1
  have hq : Continuous q :=
    (hCoerce.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
      (hCoerce.comp (continuous_subtypeVal.comp continuous_snd))
  have hSurjOne (c : UnitAddCircle) : ∃ t : Cell, (t.val : UnitAddCircle) = c := by
    let r := AddCircle.equivIco (1 : ℝ) (0 : ℝ) c
    exact ⟨⟨r.val, ⟨r.prop.1, (by simpa only [zero_add] using r.prop.2.le)⟩⟩,
      AddCircle.coe_equivIco⟩
  have hSurj : Function.Surjective q := by
    intro p
    obtain ⟨x, hxq⟩ := hSurjOne p.1
    obtain ⟨y, hyq⟩ := hSurjOne p.2
    exact ⟨(x, y), Prod.ext hxq hyq⟩
  have hComp : (lifted ∘ q) = fun p : Cell × Cell => f (p.1.val, p.2.val) :=
    funext fun p => hValue p.1.val p.1.prop p.2.val p.2.prop
  have hLifted : Continuous lifted := by
    apply (hq.isClosedMap.isQuotientMap hq hSurj).continuous_iff.mpr
    rw [hComp]
    exact hf.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  exact ⟨⟨lifted, hLifted⟩, hValue⟩

/-- Zero flux removes the rank-one vertical-edge mismatch and gives a torus section. -/
theorem wannier_cylinder_glue_of_zero_flux {ι : Type*} [Fintype ι]
    (u : ι → ℝ × ℝ → ℂ) (g : ℝ → ℂ)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (hg : ContDiff ℝ 1 g)
    (hUnit : ∀ y, ‖g y‖ = 1)
    (hNorm : ∀ k, ∑ i, conj (u i k) * u i k = 1)
    (hVertical : ∀ i x, u i (x, 1) = u i (x, 0))
    (hSeam : ∀ i y, u i (1, y) = g y * u i (0, y))
    (hFlux : (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), berryConnectionCurl
      (berrySectionConnection u (1, 0)) (berrySectionConnection u (0, 1)) k) = 0) :
    ∃ (v : ι → C(UnitAddCircle × UnitAddCircle, ℂ)) (θ : ℝ → ℝ),
      Continuous θ ∧ θ 1 = θ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ∀ i,
        v i ((x : UnitAddCircle), (y : UnitAddCircle)) =
          Complex.exp ((-x * θ y : ℝ) * Complex.I) * u i (x, y) := by
  let rate (y : ℝ) : ℝ := (conj (g y) * deriv g y).im
  have hRate : Continuous rate :=
    Complex.imCLM.continuous.comp
      ((Complex.conjCLE.continuous.comp hg.continuous).mul (hg.continuous_deriv_one))
  have hMean : (∫ y in (0 : ℝ)..1, rate y) = 0 :=
    (wannier_cylinder_flux_eq_seam_integral u g hu hg hUnit hNorm hVertical hSeam).symm.trans hFlux
  let θ (y : ℝ) : ℝ := (g 0).arg + ∫ t in (0 : ℝ)..y, rate t
  have hθ (y : ℝ) : HasDerivAt θ (rate y) y := by
    have hInt := intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable 0 y)
      (hRate.stronglyMeasurableAtFilter volume (nhds y)) hRate.continuousAt
    exact hInt.const_add _
  have hθCont : Continuous θ := continuous_iff_continuousAt.mpr fun y => (hθ y).continuousAt
  have hθ0 : θ 0 = (g 0).arg := by simp [θ]
  have hθEnd : θ 1 = θ 0 := by simp [θ, hMean]
  have hODE (y : ℝ) : deriv g y = ((rate y : ℝ) : ℂ) * Complex.I * g y := by
    have hd := (hg.differentiable one_ne_zero y).hasDerivAt
    have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hd
    have hProduct : HasDerivAt (fun t => conj (g t) * g t)
        (conj (deriv g y) * g y + conj (g y) * deriv g y) y := hc.fun_mul hd
    have hZero := hProduct.deriv
    rw [show (fun t => conj (g t) * g t) = fun _ => (1 : ℂ) from
      funext fun t => clutching_conj_mul_self _ (hUnit t), deriv_const] at hZero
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
        rw [clutching_conj_mul_self _ (hUnit y), one_mul]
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
    convert hProd using 1
    rw [hODE]
    ring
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
  let f (i : ι) (k : ℝ × ℝ) : ℂ :=
    Complex.exp ((-k.1 * θ k.2 : ℝ) * Complex.I) * u i k
  have hf (i : ι) : Continuous (f i) := by
    apply Continuous.mul _ (hu i).continuous
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_fst.neg.mul (hθCont.comp continuous_snd))).mul
        continuous_const)
  have hx (i : ι) (y : ℝ) : f i (0, y) = f i (1, y) := by
    dsimp only [f]
    simp only [neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      neg_one_mul, Complex.ofReal_neg]
    rw [hSeam i, ← hPhase y, ← mul_assoc, mul_comm (Complex.exp (-(θ y : ℂ) * Complex.I)),
      hNegExp, one_mul]
  have hy (i : ι) (x : ℝ) : f i (x, 0) = f i (x, 1) := by
    simp only [f, hθEnd, hVertical]
  choose v hv using fun i => clutching_descend_square (f i) (hf i) (hx i) (hy i)
  exact ⟨v, θ, hθCont, hθEnd, fun x hxMem y hyMem i => hv i x hxMem y hyMem⟩

end Coelestis.SolidElectronic
