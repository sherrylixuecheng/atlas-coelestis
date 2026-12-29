import Coelestis.ParticlePhysics.AxialAnomalySignedT4Closure
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Periodic zero-field plane and four-torus Dirac graph closure at integral flux

Each rectangular factor has positive periods and carries the periodic spin structure in the
existing constant-field cell model. At zero field, the two spinor components of each
rectangular Fourier mode form a finite invariant block of the Dirac operator. Parseval on
each interval gives totality in the cell completion. At nonzero integral flux, the signed
Landau modes supply the planar blocks.

Tensoring these planar families gives a total finite-block decomposition of the product
operator in the four-component cell Hilbert space. Essential self-adjointness then
identifies its graph closure with the closure of the full jointly smooth graph.

Catalogue id: PP-69.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory Set ComplexConjugate
open scoped ContDiff InnerProductSpace TensorProduct

noncomputable section

private abbrev intervalMeasure (L : ℝ) : Measure ℝ := volume.restrict (Icc 0 L)

private def intervalWave (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  AddCircle.fourier n (x : AddCircle L)

private theorem intervalWave_periodic (L : ℝ) (n : ℤ) (x : ℝ) :
    intervalWave L n (x + L) = intervalWave L n x := by
  unfold intervalWave
  rw [AddCircle.coe_add_period]

private theorem intervalWave_smooth (L : ℝ) (n : ℤ) : ContDiff ℝ ⊤ (intervalWave L n) := by
  have h : intervalWave L n = fun x : ℝ => Complex.exp ((2 * Real.pi * I * n / L) * x) := by
    funext x
    unfold intervalWave
    rw [AddCircle.fourier_coe_apply]
    congr 1
    ring
  rw [h]
  have hExp : ContDiff ℝ ⊤ (Complex.exp : ℂ → ℂ) :=
    Complex.contDiff_exp
  exact hExp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private theorem intervalWave_hasDerivAt (L : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (intervalWave L n) ((2 * Real.pi * I * n / L) * intervalWave L n x) x := by
  exact AddCircle.hasDerivAt_fourier L n x

private theorem intervalWave_memLp (L : ℝ) (n : ℤ) :
    MemLp (intervalWave L n) 2 (intervalMeasure L) := by
  have hCont := (intervalWave_smooth L n).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont.continuousOn
  exact MemLp.of_bound hCont.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hC))

private def intervalWaveLp (L : ℝ) (n : ℤ) : Lp ℂ 2 (intervalMeasure L) :=
  (intervalWave_memLp L n).toLp _

private theorem intervalWaveLp_inner {L : ℝ} [Fact (0 < L)] (m n : ℤ) :
    inner ℂ (intervalWaveLp L m) (intervalWaveLp L n) = if m = n then (L : ℂ) else 0 := by
  have hL : 0 < L := Fact.out
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hHaar := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := L)) m n
  rw [ContinuousMap.inner_toLp] at hHaar
  have hHaarIntegral :
      ∫ x : AddCircle L, conj (AddCircle.fourier m x) * AddCircle.fourier n x ∂AddCircle.haarAddCircle =
        (if m = n then 1 else (0 : ℂ)) := by
    simpa only [mul_comm] using hHaar
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage L 0] at hHaarIntegral
  have hIntegral :
      inner ℂ (intervalWaveLp L m) (intervalWaveLp L n) =
        ∫ x in (0 : ℝ)..L, conj (intervalWave L m x) * intervalWave L n x := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, integral_Icc_eq_integral_Ioc.symm]
    refine integral_congr_ae ?_
    filter_upwards [(intervalWave_memLp L m).coeFn_toLp, (intervalWave_memLp L n).coeFn_toLp]
      with x hm hn
    rw [show intervalWaveLp L m x = intervalWave L m x from hm,
        show intervalWaveLp L n x = intervalWave L n x from hn, RCLike.inner_apply']
  rw [hIntegral]
  have hScaled := congrArg ((L : ℂ) * ·) hHaarIntegral
  simpa only [zero_add, intervalWave, real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hLne,
    one_mul, mul_ite, mul_one, mul_zero] using hScaled

private theorem intervalWaveLp_total {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℂ (range (intervalWaveLp L))).topologicalClosure = ⊤ := by
  classical
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hMeasure : volume.restrict (Ioc (0 : ℝ) L) = intervalMeasure L :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hCoeff (n : ℤ) : AddCircle.fourierCoeffOn hL (g : ℝ → ℂ) n = 0 := by
    have hOrtho := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self n)) hg
    have hIntegral : ∫ x in (0 : ℝ)..L, AddCircle.fourier (-n) (x : AddCircle L) • g x =
        inner ℂ (intervalWaveLp L n) g := by
      rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, show volume.restrict (Ioc 0 L) =
        intervalMeasure L from hMeasure]
      apply integral_congr_ae
      filter_upwards [(intervalWave_memLp L n).coeFn_toLp] with x hx
      rw [show intervalWaveLp L n x = intervalWave L n x from hx, RCLike.inner_apply']
      simp only [smul_eq_mul, intervalWave, AddCircle.fourier_neg]
    rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, hIntegral, hOrtho, smul_zero]
  have hgMem : MemLp (g : ℝ → ℂ) 2 (volume.restrict (Ioc (0 : ℝ) L)) := by
    rw [hMeasure]
    exact Lp.memLp g
  have hParseval := AddCircle.tsum_sq_fourierCoeffOn hL hgMem
  simp only [hCoeff, norm_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, tsum_zero, sub_zero, smul_eq_mul] at hParseval
  have hIntegral : ∫ x, ‖g x‖ ^ 2 ∂intervalMeasure L = 0 := by
    have h := (mul_eq_zero.mp hParseval.symm).resolve_left (inv_ne_zero hL.ne')
    rw [intervalIntegral.integral_of_le hL.le, hMeasure] at h
    exact h
  have hInt : Integrable (fun x => ‖g x‖ ^ 2) (intervalMeasure L) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hZero := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hInt).mp hIntegral
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hZero] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

private abbrev planeMeasure (Lx Ly : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict (torusCell Lx Ly)

private theorem planeMeasure_prod (Lx Ly : ℝ) :
    (intervalMeasure Lx).prod (intervalMeasure Ly) = planeMeasure Lx Ly := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rfl

private def sameMeasureIso {μ ν : Measure (ℝ × ℝ)} (h : μ = ν) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

private theorem sameMeasureIso_ae {μ ν : Measure (ℝ × ℝ)} (h : μ = ν) (v : Lp ℂ 2 μ) :
    (sameMeasureIso h v : ℝ × ℝ → ℂ) =ᵐ[ν] v := by
  subst ν
  rfl

private def rectangularWave (Lx Ly : ℝ) (m : ℤ × ℤ) : torusSmooth 0 Lx Ly :=
  ⟨fun x y => intervalWave Lx m.1 x * intervalWave Ly m.2 y, by
    refine ⟨?_, ?_, ?_⟩
    · exact (((intervalWave_smooth Lx m.1).comp contDiff_fst).mul
        ((intervalWave_smooth Ly m.2).comp contDiff_snd)).of_le le_top
    · intro x y
      change _ * intervalWave Ly m.2 (y + Ly) = _
      rw [intervalWave_periodic]
    · intro x y
      change intervalWave Lx m.1 (x + Lx) * _ = _
      simp only [intervalWave_periodic, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]⟩

private theorem rectangularWave_cell (Lx Ly : ℝ) (m : ℤ × ℤ) :
    cellLp (rectangularWave Lx Ly m) =
      sameMeasureIso (planeMeasure_prod Lx Ly)
        (lpTensor (intervalWaveLp Lx m.1) (intervalWaveLp Ly m.2)) := by
  let f := intervalWaveLp Lx m.1
  let g := intervalWaveLp Ly m.2
  have hProd :
      (lpTensor f g : ℝ × ℝ → ℂ) =ᵐ[planeMeasure Lx Ly]
        fun p => intervalWave Lx m.1 p.1 * intervalWave Ly m.2 p.2 := by
    rw [← planeMeasure_prod]
    filter_upwards [lpTensor_coeFn f g,
      Measure.quasiMeasurePreserving_fst.ae (intervalWave_memLp Lx m.1).coeFn_toLp,
      Measure.quasiMeasurePreserving_snd.ae (intervalWave_memLp Ly m.2).coeFn_toLp]
      with p ht hf hg
    rw [ht, show f p.1 = intervalWave Lx m.1 p.1 from hf,
      show g p.2 = intervalWave Ly m.2 p.2 from hg]
  apply Lp.ext
  exact (cellLp_coeFn _).trans (hProd.symm.trans (sameMeasureIso_ae _ _).symm)

private theorem rectangularWave_cell_total {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) :
    (Submodule.span ℂ (range fun m => cellLp (rectangularWave Lx Ly m))).topologicalClosure = ⊤ := by
  let E := sameMeasureIso (planeMeasure_prod Lx Ly)
  let S := Set.image2 lpTensor (range (intervalWaveLp Lx)) (range (intervalWaveLp Ly))
  have hS : (Submodule.span ℂ S).topologicalClosure = ⊤ :=
    lpTensor_span_dense_of_dense (intervalWaveLp_total hLx) (intervalWaveLp_total hLy)
  have hMap :=
    DenseRange.topologicalClosure_map_submodule (f := E.toContinuousLinearEquiv.toContinuousLinearMap)
      E.surjective.denseRange hS
  have hImage : E '' S = range (fun m => cellLp (rectangularWave Lx Ly m)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(m, n), rectangularWave_cell Lx Ly (m, n)⟩
    · rintro ⟨⟨m, n⟩, rfl⟩
      exact ⟨lpTensor _ _, ⟨_, mem_range_self m, _, mem_range_self n, rfl⟩,
        (rectangularWave_cell Lx Ly (m, n)).symm⟩
  rw [Submodule.map_span] at hMap
  change (Submodule.span ℂ (E '' S)).topologicalClosure = ⊤ at hMap
  rwa [hImage] at hMap

private def waveNormalization (Lx Ly : ℝ) : ℂ := ((Real.sqrt (Lx * Ly) : ℝ) : ℂ)⁻¹

private def normalizedWave (Lx Ly : ℝ) (m : ℤ × ℤ) : torusSmooth 0 Lx Ly :=
  waveNormalization Lx Ly • rectangularWave Lx Ly m

private theorem normalizedWave_cell_inner {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (m n : ℤ × ℤ) :
    inner ℂ (cellLp (normalizedWave Lx Ly m)) (cellLp (normalizedWave Lx Ly n)) =
      if m = n then 1 else 0 := by
  classical
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  have hArea : 0 < Lx * Ly := mul_pos hLx hLy
  have hSqrt : (Real.sqrt (Lx * Ly) : ℂ) ^ 2 = (Lx : ℂ) * Ly := by
    exact_mod_cast Real.sq_sqrt hArea.le
  have hNonzero : (Real.sqrt (Lx * Ly) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hArea).ne'
  rw [normalizedWave, normalizedWave, cellLp_smul, cellLp_smul, inner_smul_left, inner_smul_right,
    rectangularWave_cell, rectangularWave_cell, LinearIsometryEquiv.inner_map_map, inner_lpTensor,
    intervalWaveLp_inner, intervalWaveLp_inner]
  by_cases hx : m.1 = n.1 <;> by_cases hy : m.2 = n.2
  · simp only [hx, hy, Prod.ext_iff, and_self, ite_true, waveNormalization,
      map_inv₀, Complex.conj_ofReal, ← hSqrt, sq]
    field_simp
  all_goals simp [hx, hy, Prod.ext_iff]

private def planarFourierSpinor (Lx Ly : ℝ) (p : Bool × (ℤ × ℤ)) : TorusL2 0 Lx Ly :=
  if p.1 then torusL2Inl 0 Lx Ly (normalizedWave Lx Ly p.2)
  else torusL2Inr 0 Lx Ly (normalizedWave Lx Ly p.2)

private theorem cellLp_zero {Lx Ly : ℝ} : cellLp (0 : torusSmooth 0 Lx Ly) = 0 := by
  apply Lp.ext
  exact (cellLp_coeFn _).trans (Lp.coeFn_zero _ _ _).symm

private theorem planarFourierSpinor_orthonormal {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    Orthonormal ℂ (planarFourierSpinor Lx Ly) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨s, m⟩ ⟨t, n⟩
  rw [← (cellEmbed 0 Lx Ly).inner_map_map]
  unfold planarFourierSpinor
  let u := cellLp (normalizedWave Lx Ly m)
  let v := cellLp (normalizedWave Lx Ly n)
  let z := cellLp (0 : torusSmooth 0 Lx Ly)
  have hZero : z = 0 := cellLp_zero
  have hWave : inner ℂ u v = if m = n then 1 else 0 := normalizedWave_cell_inner m n
  cases s <;> cases t
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true, PiLp.inner_apply,
      Fin.sum_univ_two, Prod.mk.injEq, false_and, true_and, Bool.true_eq_false]
  · change inner ℂ z z + inner ℂ u v = _
    simp [hZero, hWave]
  · change inner ℂ z v + inner ℂ u z = 0
    simp [hZero]
  · change inner ℂ u z + inner ℂ z v = 0
    simp [hZero]
  · change inner ℂ u v + inner ℂ z z = _
    simp [hZero, hWave]

private theorem planarFourierSpinor_total {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (Submodule.span ℂ (range fun p =>
      (planarFourierSpinor Lx Ly p : UniformSpace.Completion (TorusL2 0 Lx Ly)))).topologicalClosure
        = ⊤ := by
  classical
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  let U := cellEmbedCompletion 0 Lx Ly
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  have hFourier (s : Fin 2) (m : ℤ × ℤ) :
      inner ℂ (cellLp (normalizedWave Lx Ly m)) (U z s) = 0 := by
    have hCoeff (b : Bool) := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_range_self (b, m))) hz
    have hTrans (b : Bool) :
        inner ℂ (cellEmbed 0 Lx Ly (planarFourierSpinor Lx Ly (b, m))) (U z) = 0 := by
      have h := U.inner_map_map
        (planarFourierSpinor Lx Ly (b, m) : UniformSpace.Completion (TorusL2 0 Lx Ly)) z
      rw [hCoeff b] at h
      change inner ℂ ((cellEmbed 0 Lx Ly).fromCompletion
        (planarFourierSpinor Lx Ly (b, m) : UniformSpace.Completion (TorusL2 0 Lx Ly))) (U z) = 0 at h
      rwa [LinearIsometry.fromCompletion_apply_coe] at h
    fin_cases s
    · change inner ℂ (cellLp (normalizedWave Lx Ly m)) (U z 0) = 0
      simpa only [planarFourierSpinor, ite_true, PiLp.inner_apply, Fin.sum_univ_two,
        show cellEmbed 0 Lx Ly (torusL2Inl 0 Lx Ly (normalizedWave Lx Ly m)) 0 =
          cellLp (normalizedWave Lx Ly m) from rfl,
        show cellEmbed 0 Lx Ly (torusL2Inl 0 Lx Ly (normalizedWave Lx Ly m)) 1 =
          cellLp (0 : torusSmooth 0 Lx Ly) from rfl, cellLp_zero, inner_zero_left, add_zero]
        using hTrans true
    · change inner ℂ (cellLp (normalizedWave Lx Ly m)) (U z 1) = 0
      simpa only [planarFourierSpinor, Bool.false_eq_true, ite_false, PiLp.inner_apply, Fin.sum_univ_two,
        show cellEmbed 0 Lx Ly (torusL2Inr 0 Lx Ly (normalizedWave Lx Ly m)) 0 =
          cellLp (0 : torusSmooth 0 Lx Ly) from rfl,
        show cellEmbed 0 Lx Ly (torusL2Inr 0 Lx Ly (normalizedWave Lx Ly m)) 1 =
          cellLp (normalizedWave Lx Ly m) from rfl, cellLp_zero, inner_zero_left, zero_add]
        using hTrans false
  have hZ (s : Fin 2) : U z s = 0 := by
    have hS := rectangularWave_cell_total hLx hLy
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff] at hS
    apply hS
    apply (Submodule.mem_orthogonal _ _).mpr
    intro q hq
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hq
    · rintro _ ⟨m, rfl⟩
      have h := hFourier s m
      rw [normalizedWave, cellLp_smul, inner_smul_left] at h
      have hN : conj (waveNormalization Lx Ly) ≠ 0 := by
        simp [waveNormalization,
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (mul_pos hLx hLy)).ne']
      exact (mul_eq_zero.mp h).resolve_left hN
    · intro a b _ _ ha hb
      simp [inner_add_left, ha, hb]
    · intro c a _ ha
      simp [inner_smul_left, ha]
  apply U.injective
  rw [map_zero]
  exact PiLp.ext hZ

private def waveSlope (L : ℝ) (n : ℤ) : ℂ := 2 * Real.pi * I * n / L

private theorem normalizedWave_partial {Lx Ly : ℝ} (m : ℤ × ℤ) (x y : ℝ) :
    partialX (normalizedWave Lx Ly m).1 x y =
      waveSlope Lx m.1 * (normalizedWave Lx Ly m).1 x y ∧
    partialY (normalizedWave Lx Ly m).1 x y =
      waveSlope Ly m.2 * (normalizedWave Lx Ly m).1 x y := by
  let w := normalizedWave Lx Ly m
  have hDiff := ((torusSmooth_le w.2).1.differentiable one_ne_zero).differentiableAt (x := (x, y))
  have hX := ((intervalWave_hasDerivAt Lx m.1 x).mul_const (intervalWave Ly m.2 y)).const_mul
    (waveNormalization Lx Ly)
  have hY := ((intervalWave_hasDerivAt Ly m.2 y).const_mul (intervalWave Lx m.1 x)).const_mul
    (waveNormalization Lx Ly)
  have hx' : HasDerivAt (fun t => w.1 t y) (waveSlope Lx m.1 * w.1 x y) x := by
    have hDerivative :
        waveNormalization Lx Ly * ((waveSlope Lx m.1 * intervalWave Lx m.1 x) *
          intervalWave Ly m.2 y) = waveSlope Lx m.1 * w.1 x y := by
      change _ = waveSlope Lx m.1 *
        (waveNormalization Lx Ly * (intervalWave Lx m.1 x * intervalWave Ly m.2 y))
      ring
    exact hDerivative ▸ hX
  have hy' : HasDerivAt (w.1 x) (waveSlope Ly m.2 * w.1 x y) y := by
    have hDerivative :
        waveNormalization Lx Ly * (intervalWave Lx m.1 x *
          (waveSlope Ly m.2 * intervalWave Ly m.2 y)) = waveSlope Ly m.2 * w.1 x y := by
      change _ = waveSlope Ly m.2 *
        (waveNormalization Lx Ly * (intervalWave Lx m.1 x * intervalWave Ly m.2 y))
      ring
    exact hDerivative ▸ hY
  exact ⟨(hasDerivAt_partialX hDiff).unique hx', (hasDerivAt_partialY hDiff).unique hy'⟩

/-- The two opposite spinor components are coupled at a fixed Fourier momentum. -/
private theorem planarFourierSpinor_dirac {Lx Ly : ℝ} (s : Bool) (m : ℤ × ℤ) :
    l2Dirac 0 Lx Ly (planarFourierSpinor Lx Ly (s, m)) =
      (if s then -I * (waveSlope Lx m.1 + I * waveSlope Ly m.2)
        else I * (-waveSlope Lx m.1 + I * waveSlope Ly m.2)) •
      planarFourierSpinor Lx Ly (!s, m) := by
  let w := normalizedWave Lx Ly m
  have hRaise : smoothRaise 0 Lx Ly w = (-waveSlope Lx m.1 + I * waveSlope Ly m.2) • w := by
    apply Subtype.ext
    funext x y
    have ⟨hx, hy⟩ := normalizedWave_partial (Lx := Lx) (Ly := Ly) m x y
    change landauRaise 0 w.1 x y = (-waveSlope Lx m.1 + I * waveSlope Ly m.2) * w.1 x y
    unfold landauRaise
    rw [hx, hy]
    simp
    ring
  have hLower : smoothLower 0 Lx Ly w = (waveSlope Lx m.1 + I * waveSlope Ly m.2) • w := by
    apply Subtype.ext
    funext x y
    have ⟨hx, hy⟩ := normalizedWave_partial (Lx := Lx) (Ly := Ly) m x y
    change landauLower 0 w.1 x y = (waveSlope Lx m.1 + I * waveSlope Ly m.2) * w.1 x y
    unfold landauLower
    rw [hx, hy]
    simp
    ring
  cases s
  · simp only [planarFourierSpinor, Bool.false_eq_true, ite_false, ite_true, Bool.not_false]
    change ((I • smoothRaise 0 Lx Ly w, (-I) • smoothLower 0 Lx Ly 0) :
      TorusSpinor 0 Lx Ly) = ((I * (-waveSlope Lx m.1 + I * waveSlope Ly m.2)) • w,
        (I * (-waveSlope Lx m.1 + I * waveSlope Ly m.2)) • 0)
    rw [hRaise, smul_smul, map_zero, smul_zero, smul_zero]
  · simp only [planarFourierSpinor, ite_true, ite_false, Bool.not_true,
      Bool.false_eq_true]
    change ((I • smoothRaise 0 Lx Ly 0, (-I) • smoothLower 0 Lx Ly w) :
      TorusSpinor 0 Lx Ly) = ((-I * (waveSlope Lx m.1 + I * waveSlope Ly m.2)) • 0,
        (-I * (waveSlope Lx m.1 + I * waveSlope Ly m.2)) • w)
    rw [hLower, smul_smul, map_zero, smul_zero, smul_zero]

private theorem planarFourierSpinor_dirac_mem {Lx Ly : ℝ} (p : Bool × (ℤ × ℤ)) :
    l2Dirac 0 Lx Ly (planarFourierSpinor Lx Ly p) ∈
      Submodule.span ℂ ((planarFourierSpinor Lx Ly) '' (Prod.snd ⁻¹' {p.2})) := by
  rw [planarFourierSpinor_dirac p.1 p.2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(!p.1, p.2), rfl, rfl⟩)

/-- The zero-momentum planar waves are constant on the cell. -/
private theorem planarFourierSpinor_zero_momentum_constant (Lx Ly : ℝ) (s : Bool) (x y : ℝ) :
    let w := planarFourierSpinor Lx Ly (s, (0, 0))
    (w.1.1 x y, w.2.1 x y) = (w.1.1 0 0, w.2.1 0 0) := by
  have h : ∀ L t : ℝ, intervalWave L 0 t = 1 := by
    intro L t
    unfold intervalWave
    simp
  have hWave : (normalizedWave Lx Ly (0, 0)).1 x y =
      (normalizedWave Lx Ly (0, 0)).1 0 0 := by
    change waveNormalization Lx Ly * (intervalWave Lx 0 x * intervalWave Ly 0 y) =
      waveNormalization Lx Ly * (intervalWave Lx 0 0 * intervalWave Ly 0 0)
    simp only [h]
  cases s
  · exact Prod.ext rfl hWave
  · exact Prod.ext hWave rfl

private theorem planarFourierSpinor_chiral_mem {Lx Ly : ℝ} (p : Bool × (ℤ × ℤ)) :
    l2Chirality 0 Lx Ly (planarFourierSpinor Lx Ly p) ∈
      Submodule.span ℂ {planarFourierSpinor Lx Ly p} := by
  obtain ⟨b, m⟩ := p
  cases b
  · have h : l2Chirality 0 Lx Ly (planarFourierSpinor Lx Ly (false, m)) =
        (-1 : ℂ) • planarFourierSpinor Lx Ly (false, m) := by
      change ((0, -normalizedWave Lx Ly m) : TorusSpinor 0 Lx Ly) =
        ((-1 : ℂ) • 0, (-1 : ℂ) • normalizedWave Lx Ly m)
      exact Prod.ext (smul_zero _).symm (neg_one_smul ℂ _).symm
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have h : l2Chirality 0 Lx Ly (planarFourierSpinor Lx Ly (true, m)) =
        planarFourierSpinor Lx Ly (true, m) := by
      change ((normalizedWave Lx Ly m, -(0 : torusSmooth 0 Lx Ly)) :
        TorusSpinor 0 Lx Ly) = (normalizedWave Lx Ly m, 0)
      simp
    rw [h]
    exact Submodule.mem_span_singleton_self _

private theorem waveSlope_eq_real_mul_I (L : ℝ) (n : ℤ) :
    waveSlope L n = ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * I := by
  unfold waveSlope
  push_cast
  ring

private theorem Fourier_dirac_coefficient_ne_zero {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (s : Bool) (m : ℤ × ℤ) (hm : m ≠ (0, 0)) :
    (if s then -I * (waveSlope Lx m.1 + I * waveSlope Ly m.2)
      else I * (-waveSlope Lx m.1 + I * waveSlope Ly m.2)) ≠ 0 := by
  have hCast (L : ℝ) (hL : 0 < L) (n : ℤ) (h : 2 * Real.pi * (n : ℝ) / L = 0) : n = 0 := by
    have hFactor : 2 * Real.pi ≠ 0 := by positivity
    have hN := (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hL.ne')).resolve_left hFactor
    exact_mod_cast hN
  set a : ℝ := 2 * Real.pi * (m.1 : ℝ) / Lx
  set b : ℝ := 2 * Real.pi * (m.2 : ℝ) / Ly
  rw [waveSlope_eq_real_mul_I, waveSlope_eq_real_mul_I]
  change (if s then -I * ((a : ℂ) * I + I * ((b : ℂ) * I))
    else I * (-((a : ℂ) * I) + I * ((b : ℂ) * I))) ≠ 0
  intro h
  have h' : (a = 0 ∧ b = 0) := by
    cases s
    · simp only [Bool.false_eq_true, ite_false] at h
      have hh := (mul_eq_zero.mp h).resolve_left I_ne_zero
      constructor
      · simpa [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.mul_re] using
          congrArg Complex.im hh
      · simpa [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im] using
          congrArg Complex.re hh
    · simp only [ite_true] at h
      have hh := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr I_ne_zero)
      constructor
      · simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hh
      · simpa [Complex.add_re, Complex.mul_re, Complex.mul_im] using congrArg Complex.re hh
  exact hm (Prod.ext (hCast Lx hLx m.1 h'.1) (hCast Ly hLy m.2 h'.2))

/-- The rectangular Fourier family diagonalizes momentum at zero field. Its Dirac coupling
vanishes exactly at zero momentum. The two zero-momentum spinors are constant, with opposite
chirality, and a spin-component swap exchanges them. -/
theorem exists_zero_flux_planar_fourier_family {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    ∃ (F : Bool × (ℤ × ℤ) → TorusL2 0 Lx Ly) (c : Bool → ℤ × ℤ → ℂ),
      Orthonormal ℂ F ∧
      (Submodule.span ℂ (range fun p =>
        (F p : UniformSpace.Completion (TorusL2 0 Lx Ly)))).topologicalClosure = ⊤ ∧
      (∀ s m, l2Dirac 0 Lx Ly (F (s, m)) = c s m • F (!s, m)) ∧
      (∀ s m, c s m = 0 ↔ m = (0, 0)) ∧
      (∀ s, l2Chirality 0 Lx Ly (F (s, (0, 0))) =
        (if s then (1 : ℂ) else -1) • F (s, (0, 0))) ∧
      (∀ s x y, let w := F (s, (0, 0))
        (w.1.1 x y, w.2.1 x y) = (w.1.1 0 0, w.2.1 0 0)) ∧
      ∀ s, let w := F (s, (0, 0))
        ((w.2, w.1) : TorusL2 0 Lx Ly) = F (!s, (0, 0)) := by
  let c (s : Bool) (m : ℤ × ℤ) :=
    if s then -I * (waveSlope Lx m.1 + I * waveSlope Ly m.2)
    else I * (-waveSlope Lx m.1 + I * waveSlope Ly m.2)
  refine ⟨planarFourierSpinor Lx Ly, c, planarFourierSpinor_orthonormal,
    planarFourierSpinor_total, planarFourierSpinor_dirac, ?_, ?_,
    planarFourierSpinor_zero_momentum_constant Lx Ly, ?_⟩
  · intro s m
    constructor
    · intro hc
      by_contra hm
      exact Fourier_dirac_coefficient_ne_zero Fact.out Fact.out s m hm hc
    · rintro rfl
      simp [c, waveSlope]
  · intro s
    cases s
    · change ((0, -normalizedWave Lx Ly (0, 0)) : TorusSpinor 0 Lx Ly) =
        ((-1 : ℂ) • 0, (-1 : ℂ) • normalizedWave Lx Ly (0, 0))
      exact Prod.ext (smul_zero _).symm (neg_one_smul ℂ _).symm
    · change ((normalizedWave Lx Ly (0, 0), -(0 : torusSmooth 0 Lx Ly)) : TorusSpinor 0 Lx Ly) =
        ((1 : ℂ) • normalizedWave Lx Ly (0, 0), (1 : ℂ) • 0)
      simp
  · intro s
    cases s <;> rfl

private theorem planarFourierBlock_finite (m : ℤ × ℤ) :
    (Prod.snd ⁻¹' {m} : Set (Bool × (ℤ × ℤ))).Finite := by
  refine (Set.toFinite ({true, false} ×ˢ {m} : Set (Bool × (ℤ × ℤ)))).subset ?_
  rintro ⟨b, n⟩ hn
  exact ⟨by cases b <;> simp, hn⟩


variable {K Lx Ly : ℝ}

private theorem signed_planar_blocks [Fact (0 < Lx)] [Fact (0 < Ly)]
    (n : ℤ) (hn : n ≠ 0) (hFlux : K * Lx * Ly = 2 * Real.pi * n) :
    ∃ w : (Bool × (ℕ × Fin n.natAbs)) → TorusL2 K Lx Ly,
      Orthonormal ℂ w ∧
      (Submodule.span ℂ (Set.range fun i =>
        (w i : UniformSpace.Completion (TorusL2 K Lx Ly)))).topologicalClosure = ⊤ ∧
      (∀ i, l2Dirac K Lx Ly (w i) ∈ Submodule.span ℂ
        (w '' ((torusLandauBlock n.natAbs) ⁻¹' {torusLandauBlock n.natAbs i}))) ∧
      ∀ i, l2Chirality K Lx Ly (w i) ∈ Submodule.span ℂ {w i} := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  cases n with
  | ofNat N =>
    have hN : 0 < N := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
    have hFluxPos : K * Lx * Ly = 2 * Real.pi * (N : ℝ) := by simpa using hFlux
    have hK : 0 < K := by
      have h : 0 < K * (Lx * Ly) := by rw [← mul_assoc, hFluxPos]; positivity
      exact pos_of_mul_pos_left h (mul_nonneg hLx.le hLy.le)
    refine ⟨torusLandauSpinor hK N hN hFluxPos,
      torusLandauSpinor_orthonormal hK N hN hFluxPos,
      torusLandauSpinor_total hK N hN hFluxPos,
      torusLandauSpinor_dirac_mem hK N hN hFluxPos, ?_⟩
    intro i
    rw [torusLandauSpinor_chirality]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | negSucc m =>
    let N := m + 1
    have hN : 0 < N := Nat.succ_pos m
    have hFluxNeg : K * Lx * Ly = -(2 * Real.pi * (N : ℝ)) := by
      rw [hFlux]
      simp [Int.negSucc_eq, N]; ring
    have hK : K < 0 := by
      have h : K * (Lx * Ly) < 0 := by
        rw [← mul_assoc, hFluxNeg]
        exact neg_lt_zero.mpr (by positivity)
      exact neg_of_mul_neg_left h (mul_nonneg hLx.le hLy.le)
    have hFluxPos : (-K) * Lx * Ly = 2 * Real.pi * (N : ℝ) := by
      rw [neg_mul, neg_mul, hFluxNeg, neg_neg]
    obtain ⟨R, hSurj, hDirac, hChirality⟩ :=
      exists_l2_spinor_reflection (Lx := Lx) (Ly := Ly) (neg_neg K).symm
    let w := torusLandauSpinor (Lx := Lx) (Ly := Ly) (neg_pos.mpr hK) N hN hFluxPos
    refine ⟨R ∘ w, ?_, ?_, ?_, ?_⟩
    · exact (torusLandauSpinor_orthonormal (neg_pos.mpr hK) N hN hFluxPos).comp_linearIsometryEquiv R
    · let U := R.toLinearIsometry.completion.toContinuousLinearMap
      have hMap := Submodule.topologicalClosure_map U (Submodule.span ℂ (Set.range fun i =>
        (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly))))
      have hTotal := torusLandauSpinor_total (neg_pos.mpr hK) N hN hFluxPos
      have hRange : LinearMap.range U.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hSurj
      rw [show (Submodule.span ℂ (Set.range fun i =>
          (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly)))).topologicalClosure = ⊤ from hTotal,
        Submodule.map_top, hRange, Submodule.map_span, ← Set.range_comp] at hMap
      have hComp : (U.toLinearMap ∘ fun i =>
          (w i : UniformSpace.Completion (TorusL2 (-K) Lx Ly))) =
          fun i => (R (w i) : UniformSpace.Completion (TorusL2 K Lx Ly)) :=
        funext fun i => R.toLinearIsometry.completion_apply_coe (w i)
      rw [hComp] at hMap
      exact eq_top_iff.2 hMap
    · intro i
      have hMem := torusLandauSpinor_dirac_mem (neg_pos.mpr hK) N hN hFluxPos i
      have hMapped := Submodule.mem_map_of_mem (f := R.toLinearEquiv.toLinearMap) hMem
      rw [Submodule.map_span, Set.image_image] at hMapped
      change l2Dirac K Lx Ly (R (w i)) ∈ _
      rw [hDirac]
      exact hMapped
    · intro i
      change l2Chirality K Lx Ly (R (w i)) ∈ Submodule.span ℂ {R (w i)}
      rw [hChirality, show l2Chirality (-K) Lx Ly (w i) =
        (if i.1 then (1 : ℂ) else -1) • w i from
        torusLandauSpinor_chirality (neg_pos.mpr hK) N hN hFluxPos i, _root_.map_smul, ← neg_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Smooth eigenspinors for the zero-field periodic planar Dirac operator, total
in the Hilbert completion. -/
theorem exists_zero_flux_planar_eigenbasis {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (UniformSpace.Completion (TorusL2 0 Lx Ly)))
        (u : κ → TorusL2 0 Lx Ly) (lam : κ → ℝ),
      (∀ i, (u i : UniformSpace.Completion (TorusL2 0 Lx Ly)) = b i) ∧
      ∀ i, l2Dirac 0 Lx Ly (u i) = (lam i : ℂ) • u i :=
    exists_eigenbasis_of_blocks (l2Dirac 0 Lx Ly) l2Dirac_isSymmetric
      UniformSpace.Completion.toComplₗᵢ (planarFourierSpinor Lx Ly)
      planarFourierSpinor_orthonormal planarFourierSpinor_total Prod.snd
      planarFourierBlock_finite planarFourierSpinor_dirac_mem

/-- At zero field the periodic two-torus Dirac operator is essentially self-adjoint. -/
theorem torus_dirac_zero_flux_esa {Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)] :
    (transportOp (l2Dirac 0 Lx Ly) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint := by
  obtain ⟨_, b, u, lam, hu, heig⟩ := exists_zero_flux_planar_eigenbasis (Lx := Lx) (Ly := Ly)
  exact (transportOp_closure_eq (l2Dirac 0 Lx Ly) l2Dirac_isSymmetric
    UniformSpace.Completion.toComplₗᵢ b u hu lam heig).2

private theorem integral_planar_blocks {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]
    (n : ℤ) (hFlux : K * Lx * Ly = 2 * Real.pi * n) :
    ∃ (ι A : Type) (w : ι → TorusL2 K Lx Ly) (β : ι → A),
      Orthonormal ℂ w ∧
      (Submodule.span ℂ (range fun i => (w i :
        UniformSpace.Completion (TorusL2 K Lx Ly)))).topologicalClosure = ⊤ ∧
      (∀ a, (β ⁻¹' {a}).Finite) ∧
      (∀ i, l2Dirac K Lx Ly (w i) ∈ Submodule.span ℂ (w '' (β ⁻¹' {β i}))) ∧
      ∀ i, l2Chirality K Lx Ly (w i) ∈ Submodule.span ℂ {w i} := by
  by_cases hn : n = 0
  · have hLx : 0 < Lx := Fact.out
    have hLy : 0 < Ly := Fact.out
    have hK : K = 0 := by
      have h : K * Lx * Ly = 0 := by simpa [hn] using hFlux
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hLy.ne')).resolve_right hLx.ne'
    subst K
    exact ⟨_, _, planarFourierSpinor Lx Ly, Prod.snd, planarFourierSpinor_orthonormal,
      planarFourierSpinor_total, planarFourierBlock_finite, planarFourierSpinor_dirac_mem,
      planarFourierSpinor_chiral_mem⟩
  · obtain ⟨w, hOrth, hTotal, hDirac, hChiral⟩ := signed_planar_blocks n hn hFlux
    exact ⟨_, _, w, torusLandauBlock n.natAbs, hOrth, hTotal, torusLandauBlock_finite _,
      hDirac, hChiral⟩

/-- Smooth eigenspinors for the product Dirac operator, total in the four-component cell space. -/
theorem exists_integral_torus_four_dim_cell_eigenbasis {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ (CellL2Four L₀ L₁ L₂ L₃))
        (u : κ → TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) (lam : κ → ℝ),
      (∀ i, t4Embed K₁ L₀ L₁ K₂ L₂ L₃ (u i) = b i) ∧
      ∀ i, dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (u i) =
        (lam i : ℂ) • u i := by
  classical
  obtain ⟨ι₁, A₁, w₁, β₁, hon₁, htot₁, hfin₁, hblock₁, hChiral₁⟩ :=
    integral_planar_blocks n₁ hFlux₁
  obtain ⟨ι₂, A₂, w₂, β₂, hon₂, htot₂, hfin₂, hblock₂, _⟩ :=
    integral_planar_blocks n₂ hFlux₂
  obtain ⟨hon, htot⟩ := tensor_orthonormal_total w₁ w₂ hon₁ hon₂ htot₁ htot₂
  let w : _ → TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃ :=
    fun p : ι₁ × ι₂ => w₁ p.1 ⊗ₜ[ℂ] w₂ p.2
  let β := fun p : ι₁ × ι₂ => (β₁ p.1, β₂ p.2)
  have hfin : ∀ a, (β ⁻¹' {a}).Finite := by
    rintro ⟨a₁, a₂⟩
    have h : β ⁻¹' {(a₁, a₂)} = (β₁ ⁻¹' {a₁}) ×ˢ (β₂ ⁻¹' {a₂}) := by
      ext p
      simp [β, Prod.ext_iff]
    rw [h]
    exact (hfin₁ a₁).prod (hfin₂ a₂)
  have hblock : ∀ p, dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (w p) ∈
      Submodule.span ℂ (w '' (β ⁻¹' {β p})) := by
    rintro ⟨i, k⟩
    have hgen : ∀ x ∈ w₁ '' (β₁ ⁻¹' {β₁ i}), ∀ y ∈ w₂ '' (β₂ ⁻¹' {β₂ k}),
        x ⊗ₜ[ℂ] y ∈ Submodule.span ℂ (w '' (β ⁻¹' {β (i, k)})) := by
      rintro _ ⟨i', hi', rfl⟩ _ ⟨k', hk', rfl⟩
      refine Submodule.subset_span ⟨(i', k'), ?_, rfl⟩
      have hi' : β₁ i' = β₁ i := hi'
      have hk' : β₂ k' = β₂ k := hk'
      show (β₁ i', β₂ k') = (β₁ i, β₂ k)
      rw [hi', hk']
    have hwk : w₂ k ∈ Submodule.span ℂ (w₂ '' (β₂ ⁻¹' {β₂ k})) :=
      Submodule.subset_span ⟨k, rfl, rfl⟩
    have hΓi : l2Chirality K₁ L₀ L₁ (w₁ i) ∈ Submodule.span ℂ (w₁ '' (β₁ ⁻¹' {β₁ i})) := by
      refine Submodule.span_mono ?_ (hChiral₁ i)
      rintro _ rfl
      exact ⟨i, rfl, rfl⟩
    have he : dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) (w (i, k)) =
        l2Dirac K₁ L₀ L₁ (w₁ i) ⊗ₜ[ℂ] w₂ k +
          l2Chirality K₁ L₀ L₁ (w₁ i) ⊗ₜ[ℂ] l2Dirac K₂ L₂ L₃ (w₂ k) := by
      simp [dirac4, w]
    rw [he]
    exact Submodule.add_mem _ (axial_tmul_mem_of_mem_span hgen (hblock₁ i) hwk)
      (axial_tmul_mem_of_mem_span hgen hΓi (hblock₂ k))
  -- totality of the product family in `L²(T⁴ cell)`
  have hsurj := t4EmbedCompletion_surjective (K₁ := K₁) (L₀ := L₀) (L₁ := L₁) (K₂ := K₂)
    (L₂ := L₂) (L₃ := L₃) n₁ n₂ hFlux₁ hFlux₂
  have htot' : (Submodule.span ℂ (Set.range ((t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ∘ w))).topologicalClosure
      = ⊤ := by
    let U := (t4EmbedCompletion K₁ L₀ L₁ K₂ L₂ L₃).toContinuousLinearMap
    have hmap := Submodule.topologicalClosure_map U (Submodule.span ℂ (Set.range fun p =>
      ((w p : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
        UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃))))
    have hrange : LinearMap.range (U : UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗ[ℂ]
        CellL2Four L₀ L₁ L₂ L₃) = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [htot, Submodule.map_top, hrange, Submodule.map_span, ← Set.range_comp] at hmap
    have hfun : (⇑(U : UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) →ₗ[ℂ]
        CellL2Four L₀ L₁ L₂ L₃) ∘ fun p =>
        ((w p : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
          UniformSpace.Completion (TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃))) =
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃) ∘ w := by
      funext p
      exact LinearIsometry.fromCompletion_apply_coe _ _
    rw [hfun] at hmap
    exact eq_top_iff.2 hmap
  let D := dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)
  let j := t4Embed K₁ L₀ L₁ K₂ L₂ L₃
  have hD : D.IsSymmetric :=
    dirac4_isSymmetric l2Dirac_isSymmetric l2Chirality_isSymmetric l2Dirac_isSymmetric
  exact exists_eigenbasis_of_blocks D hD j w hon htot' β hfin hblock

private theorem integral_torus_four_dim_cell_esa {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ) (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint := by
  obtain ⟨_, b, u, lam, hu, heig⟩ :=
    exists_integral_torus_four_dim_cell_eigenbasis n₁ n₂ hFlux₁ hFlux₂
  exact (transportOp_closure_eq _ (dirac4_isSymmetric l2Dirac_isSymmetric
    l2Chirality_isSymmetric l2Dirac_isSymmetric) _ b u hu lam heig).2

/-- The full jointly smooth graph closes to the self-adjoint product Dirac graph for
any integer flux in each plane, including either or both planes with zero flux. -/
theorem smooth_twisted_torus_dirac_graph_closure_integral_flux
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ}
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (n₁ n₂ : ℤ)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * n₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * n₂) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  exact smooth_twisted_torus_dirac_graph_closure_of_esa
    (integral_torus_four_dim_cell_esa n₁ n₂ hFlux₁ hFlux₂)

end

end Coelestis.ParticlePhysics
