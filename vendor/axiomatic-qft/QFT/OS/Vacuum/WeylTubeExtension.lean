import QFT.OS.Reconstruction
import QFT.OS.Vacuum.FourMomentumSpectral

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma fourMomentumS_two_euclidTwoPointSpatial (q : Fin 4 → ℝ) (v : Fin 3 → ℝ) :
    fourMomentumS q 2 default (euclidTwoPointSpatial v) =
      Complex.exp (-(q 0 : ℂ) -
        Complex.I * ((q 1 * v 0 + q 2 * v 1 + q 3 * v 2 : ℝ) : ℂ)) := by
  rw [fourMomentumS_apply, fourMomentumH, ite_eq_left rfl]
  unfold vladimirov_kernel
  rw [Fin.sum_univ_two]
  congr 1
  have h0 : alternatingMomentum 2 q 0 = q := by simp [alternatingMomentum]
  have h1 : alternatingMomentum 2 q 1 = -q := by simp [alternatingMomentum]
  rw [h0, h1]
  simp [minkowskiInnerC, wickEmbed, euclidTwoPointSpatial]
  linear_combination (q 0 : ℂ) * Complex.I_sq

lemma eq_zero_of_exp_neg_q0_phase_neg_eq (a b : ℝ)
    (h : ∀ t : ℝ,
      Complex.exp (-(a : ℂ) - Complex.I * ((-(b * t) : ℝ) : ℂ)) =
        Complex.exp (-(a : ℂ) - Complex.I * ((b * t : ℝ) : ℂ))) :
    b = 0 := by
  by_contra hb
  have ht := h (Real.pi / (2 * b))
  have hbt : b * (Real.pi / (2 * b)) = Real.pi / 2 := by field_simp
  rw [hbt] at ht
  have h_fac1 : -(a : ℂ) - Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) =
      -(a : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h_fac2 : -(a : ℂ) - Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      -(a : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h_fac1, h_fac2, Complex.exp_add, Complex.exp_add] at ht
  have h_cancel := mul_left_cancel₀ (Complex.exp_ne_zero (-(a : ℂ))) ht
  have h_im := congrArg Complex.im h_cancel
  rw [Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h_im
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add,
    Real.sin_neg, Real.sin_pi_div_two] at h_im
  linarith

theorem osScalarRotInvariant_fourMomentumS_iff (q : Fin 4 → ℝ) :
    OSScalarRotInvariant (fourMomentumS q) ↔ q = euclidTimeVec (q 0) := by
  refine ⟨fun hrot => ?_, fun hq => ?_⟩
  · have h1 : q 1 = 0 := by
      refine eq_zero_of_exp_neg_q0_phase_neg_eq (q 0) (q 1) (fun t => ?_)
      have h_eq := hrot 2 diagImagSU2 default (euclidTwoPointSpatial ![t, 0, 0])
        (euclidTwoPointSpatial_mem_orderedEuclidN ![t, 0, 0])
      rw [euclidRotN_diagImagSU2_euclidTwoPointSpatial,
          fourMomentumS_two_euclidTwoPointSpatial,
          fourMomentumS_two_euclidTwoPointSpatial] at h_eq
      simpa using h_eq
    have h2 : q 2 = 0 := by
      refine eq_zero_of_exp_neg_q0_phase_neg_eq (q 0) (q 2) (fun t => ?_)
      have h_eq := hrot 2 diagImagSU2 default (euclidTwoPointSpatial ![0, t, 0])
        (euclidTwoPointSpatial_mem_orderedEuclidN ![0, t, 0])
      rw [euclidRotN_diagImagSU2_euclidTwoPointSpatial,
          fourMomentumS_two_euclidTwoPointSpatial,
          fourMomentumS_two_euclidTwoPointSpatial] at h_eq
      simpa using h_eq
    have h3 : q 3 = 0 := by
      refine eq_zero_of_exp_neg_q0_phase_neg_eq (q 0) (q 3) (fun t => ?_)
      have h_eq := hrot 2 symplecticSU2 default (euclidTwoPointSpatial ![0, 0, t])
        (euclidTwoPointSpatial_mem_orderedEuclidN ![0, 0, t])
      rw [euclidRotN_symplecticSU2_euclidTwoPointSpatial,
          fourMomentumS_two_euclidTwoPointSpatial,
          fourMomentumS_two_euclidTwoPointSpatial] at h_eq
      simpa using h_eq
    ext μ
    fin_cases μ <;> simp [euclidTimeVec, h1, h2, h3]
  · rw [hq]
    exact fourMomentumS_euclidTimeVec_scalarRotInvariant (q 0)

theorem osSpinorRotCovariant_fourMomentumS_iff (q : Fin 4 → ℝ) :
    OSSpinorRotCovariant trivialRep (fourMomentumS q) ↔ q = euclidTimeVec (q 0) := by
  refine ⟨fun hrot => (osScalarRotInvariant_fourMomentumS_iff q).mp ?_, fun hq => ?_⟩
  · intro n U α x hx
    have h_eq := hrot n U α x hx
    have h_prod :
        (∏ i : Fin n, osSpinorRotMatrix trivialRep U (α i) (α i)) = 1 :=
      Finset.prod_eq_one (fun i _ => rfl)
    rw [Fintype.sum_unique, h_prod, one_mul] at h_eq
    exact h_eq
  · rw [hq]
    exact fourMomentumS_euclidTimeVec_spinorRotCovariant (q 0)

theorem not_osScalarRotInvariant_sampleFourMomentum :
    ¬ OSScalarRotInvariant (fourMomentumS sampleFourMomentum) := by
  rw [osScalarRotInvariant_fourMomentumS_iff]
  intro h
  have h1 := congr_fun h 1
  simp [sampleFourMomentum, euclidTimeVec] at h1

theorem not_osSpinorRotCovariant_sampleFourMomentum :
    ¬ OSSpinorRotCovariant trivialRep (fourMomentumS sampleFourMomentum) := by
  rw [osSpinorRotCovariant_fourMomentumS_iff]
  intro h
  have h1 := congr_fun h 1
  simp [sampleFourMomentum, euclidTimeVec] at h1

theorem not_euclidRotCovariant_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ¬ EuclidRotCovariant trivialRep (fourMomentumS q) := by
  intro hrot
  by_cases hq0 : q 0 = 0
  · have h_vec := (osSpinorRotCovariant_fourMomentumS_iff q).mp hrot.osSpinorRotCovariant
    rw [hq0, euclidTimeVec_zero] at h_vec
    exact hq h_vec
  · exact not_euclidRotCovariant_fourMomentumS_of_zero_apply_ne_zero hq0 hrot

theorem not_osAxioms_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) (η : ℂ) :
    ¬ OSAxioms trivialRep trivialStarStructure η (fourMomentumS q) :=
  fun hOS => not_euclidRotCovariant_fourMomentumS hq hOS.os1_rotation

theorem not_tubeCovariant_fourMomentumTubeExtension
    {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ¬ TubeCovariant trivialRep (fourMomentumTubeExtension q) :=
  fun hcov => not_euclidRotCovariant_fourMomentumS hq
    (schwingerFromTube_euclidCovariant trivialRep (fourMomentumW q)
      (fourMomentumTubeExtension q) hcov)

theorem not_tubeCovariant_sampleFourMomentum :
    ¬ TubeCovariant trivialRep (fourMomentumTubeExtension sampleFourMomentum) :=
  not_tubeCovariant_fourMomentumTubeExtension sampleFourMomentum_ne_zero

lemma inner_osTimeShiftLM_fourMomentumOneParticlePre_self
    (q : Fin 4 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    ⟪osTimeShiftLM (fourMomentumOSData q) τ hτ (fourMomentumOneParticlePre q),
      osTimeShiftLM (fourMomentumOSData q) τ hτ (fourMomentumOneParticlePre q)⟫_ℂ =
    ((Real.exp (-(2 * τ * q 0)) : ℝ) : ℂ) := by
  unfold fourMomentumOneParticlePre osTimeShiftLM
  rw [map_smul, osLiftConfigMap_osBasisPre, inner_smul_left, inner_smul_right,
      inner_osBasisPre_fourMomentumOSData,
      fourMomentumEvenConfigTerm_timeShift,
      fourMomentumOddConfigTerm_timeShift,
      fourMomentumEvenConfigTerm_osBaseConfig_one,
      fourMomentumOddConfigTerm_osBaseConfig_one]
  simp only [star_zero, zero_mul, zero_add, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 1
  congr 1
  ring

lemma norm_osTimeShiftLM_fourMomentumOneParticlePre
    (q : Fin 4 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖osTimeShiftLM (fourMomentumOSData q) τ hτ (fourMomentumOneParticlePre q)‖ =
      Real.exp (-(τ * q 0)) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_osTimeShiftLM_fourMomentumOneParticlePre_self]
  change Real.sqrt (Real.exp (-(2 * τ * q 0))) = Real.exp (-(τ * q 0))
  have h_sq : Real.exp (-(2 * τ * q 0)) = Real.exp (-(τ * q 0)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h_sq, Real.sqrt_sq (Real.exp_pos _).le]

theorem osContractionCondition_fourMomentumOSData_iff (q : Fin 4 → ℝ) :
    OSContractionCondition (fourMomentumOSData q) ↔ 0 ≤ q 0 := by
  refine ⟨fun hcontr => ?_, fourMomentumOSContraction⟩
  have h1 := hcontr 1 zero_le_one (fourMomentumOneParticlePre q)
  have h_norm0 : ‖fourMomentumOneParticlePre q‖ = 1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fourMomentumOneParticlePre_self]
    simp
  rw [norm_osTimeShiftLM_fourMomentumOneParticlePre, h_norm0, Real.exp_le_one_iff] at h1
  linarith

theorem osDiagonalKernelBounded_fourMomentumS_iff (q : Fin 4 → ℝ) :
    OSDiagonalKernelBounded trivialStarStructure (fourMomentumS q) ↔ 0 ≤ q 0 := by
  refine ⟨fun hdiag => ?_, fourMomentumOSDiagonalKernelBounded⟩
  exact (osContractionCondition_fourMomentumOSData_iff q).mp
    (osContractionCondition_of_diagonalKernelBounded (fourMomentumOSData q)
      (fourMomentumOSTranslationInvariant q) hdiag)

theorem osTimeClusterDecomposition_fourMomentumOSData_iff (q : Fin 4 → ℝ) :
    OSTimeClusterDecomposition (fourMomentumOSData q) ↔ 0 < q 0 := by
  refine ⟨fun hcluster => ?_, fourMomentumOSTimeCluster⟩
  have hcontr : OSContractionCondition (fourMomentumOSData q) :=
    osContractionCondition_of_timeCluster (fourMomentumOSData q)
      (fourMomentumOSTranslationInvariant q) hcluster
  have hq0 : 0 ≤ q 0 := (osContractionCondition_fourMomentumOSData_iff q).mp hcontr
  refine lt_of_le_of_ne hq0 (fun h0 => ?_)
  have h_fixed : ∀ (τ : ℝ) (hτ : 0 ≤ τ),
      osContractionSemigroup (fourMomentumOSData q) (fourMomentumOSContraction hq0) τ hτ
        (fourMomentumOneParticle q) = fourMomentumOneParticle q := by
    intro τ hτ
    rw [osContractionSemigroup_fourMomentumOneParticle hq0 τ hτ, ← h0,
        laplaceExp_zero_left, one_smul]
  have h_eq := eq_smul_osVacuum_of_osContractionSemigroup_fixed
    (fourMomentumOSData q) (fourMomentumOSContraction hq0) hcluster h_fixed
  rw [inner_osVacuum_fourMomentumOneParticle, zero_smul] at h_eq
  exact fourMomentumOneParticle_ne_zero q h_eq

lemma zero_apply_nonneg_of_mem_closed_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closed_forward_light_cone) :
    0 ≤ q 0 :=
  hq.1

lemma zero_apply_nonneg_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    0 ≤ q 0 :=
  zero_apply_nonneg_of_mem_closed_forward_light_cone
    (closure_forward_light_cone_subset hq)

lemma zero_apply_pos_of_mem_closed_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closed_forward_light_cone) (hne : q ≠ 0) :
    0 < q 0 :=
  lt_of_le_of_ne (zero_apply_nonneg_of_mem_closed_forward_light_cone hq)
    (zero_apply_ne_zero_of_mem_closed_forward_light_cone hq hne).symm

lemma zero_apply_pos_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) (hne : q ≠ 0) :
    0 < q 0 :=
  zero_apply_pos_of_mem_closed_forward_light_cone
    (closure_forward_light_cone_subset hq) hne

theorem fourMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSDiagonalKernelBounded trivialStarStructure (fourMomentumS q) :=
  fourMomentumOSDiagonalKernelBounded
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

theorem fourMomentumOSContraction_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSContractionCondition (fourMomentumOSData q) :=
  fourMomentumOSContraction
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

noncomputable def fourMomentumOSSpectralDecomposition_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSSpectralDecomposition (fourMomentumOSData q)
      (fourMomentumOSContraction_of_mem_closure_forward_light_cone hq) 2 :=
  fourMomentumOSSpectralDecomposition
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

noncomputable def fourMomentumOSHolomorphicSemigroup_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSHolomorphicSemigroup (fourMomentumOSData q)
      (fourMomentumOSContraction_of_mem_closure_forward_light_cone hq) :=
  fourMomentumOSHolomorphicSemigroup
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

noncomputable def fourMomentumOSSpectralMeasure_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    OSSpectralMeasure (fourMomentumOSData q)
      (fourMomentumOSContraction_of_mem_closure_forward_light_cone hq) (Fin 2) :=
  fourMomentumOSSpectralMeasure
    (zero_apply_nonneg_of_mem_closure_forward_light_cone hq)

theorem fourMomentumOSTimeCluster_of_mem_closure_forward_light_cone
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) (hne : q ≠ 0) :
    OSTimeClusterDecomposition (fourMomentumOSData q) :=
  fourMomentumOSTimeCluster
    (zero_apply_pos_of_mem_closure_forward_light_cone hq hne)

theorem minkowskiFourier_comp_rev (n : ℕ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x)
    (p : Fin n → Fin 4 → ℝ) :
    minkowskiFourier f p = minkowskiFourier f' (fun i => p (Fin.rev i)) := by
  unfold minkowskiFourier
  rw [← integral_comp_rev n (fun x : Fin n → Fin 4 → ℝ =>
    f' x * Complex.exp (-(Complex.I *
      ((∑ i : Fin n, minkowskiInner (p (Fin.rev i)) (x i) : ℝ) : ℂ))))]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  have h_sum : (∑ k : Fin n, minkowskiInner (p k) (x k)) =
      ∑ i : Fin n, minkowskiInner (p (Fin.rev i)) (x (Fin.rev i)) :=
    (Equiv.sum_comp Fin.revPerm
      (fun i : Fin n => minkowskiInner (p i) (x i))).symm
  rw [hf' x, h_sum]

theorem fourMomentumW_rev_eq_neg (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x (Fin.rev i)) = f x) :
    fourMomentumW q n α f = fourMomentumW (-q) n (α ∘ Fin.rev) f' := by
  rw [fourMomentumW_apply, fourMomentumW_apply]
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, minkowskiFourier_comp_rev n f f' hf']
    congr 1
    ext i μ
    rw [alternatingMomentum_rev_of_even n hn q i, alternatingMomentum_neg]
    rfl
  · simp [hn]

theorem fourMomentumH_rev_eq_neg (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (z : Fin n → Fin 4 → ℂ) :
    fourMomentumH q n α (z ∘ Fin.rev) = fourMomentumH (-q) n (α ∘ Fin.rev) z := by
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn]
    unfold vladimirov_kernel
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h_rev : Fin.revPerm i = Fin.rev i := rfl
    have h_z : (z ∘ Fin.rev) (Fin.rev i) = z i := by
      change z (Fin.rev (Fin.rev i)) = z i
      rw [Fin.rev_rev]
    have h_p : alternatingMomentum n q (Fin.rev i) = alternatingMomentum n (-q) i := by
      rw [alternatingMomentum_rev_of_even n hn q i, alternatingMomentum_neg]
      rfl
    rw [h_rev, h_z, h_p]
  · simp [hn]

theorem fourMomentumW_translationInvariant (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    fourMomentumW q n α f' = fourMomentumW q n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant
    (fourMomentumTubeExtension q) (fourMomentumTubeTranslationInvariant q) n α a f f' hf'

theorem fourMomentumWeakLocality_zero :
    WeakLocality 1 (fourMomentumW 0) := by
  intro n α f f' _hf_jost hf'
  rw [one_pow, one_mul, fourMomentumW_rev_eq_neg 0 n α f f' hf', neg_zero]

@[simp]
lemma alternatingMomentum_zero_momentum (n : ℕ) :
    alternatingMomentum n 0 = 0 := by
  ext i μ
  dsimp [alternatingMomentum]
  split_ifs <;> simp

@[simp]
theorem fourMomentumH_zero_momentum_eq (n : ℕ) (α : Fin n → Unit)
    (z : Fin n → Fin 4 → ℂ) :
    fourMomentumH 0 n α z = z2FreeCoeff n := by
  unfold fourMomentumH vladimirov_kernel
  rw [z2FreeCoeff_eq_ite]
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, alternatingMomentum_zero_momentum]
    simp [minkowskiInnerC]
  · simp [hn]

@[simp]
theorem fourMomentumS_zero_momentum_eq :
    fourMomentumS 0 = z2FreeS := by
  ext n α x
  rw [fourMomentumS_apply, fourMomentumH_zero_momentum_eq]
  rfl

@[simp]
theorem fourMomentumW_zero_momentum_eq :
    fourMomentumW 0 = z2FreeW := by
  ext n α f
  unfold z2FreeW
  rw [fourMomentumW_apply, momentW_apply, z2FreeCoeff_eq_ite]
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, one_mul, alternatingMomentum_zero_momentum,
        minkowskiFourier_eval_zero_n]
  · simp [hn]

theorem zeroMomentumSpectrumCondition_fourMomentumW_iff (q : Fin 4 → ℝ) :
    ZeroMomentumSpectrumCondition (fourMomentumW q) ↔ q = 0 := by
  refine ⟨fun hspec => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact not_zeroMomentumSpectrumCondition_fourMomentumW hne hspec
  · subst h0
    rw [fourMomentumW_zero_momentum_eq]
    exact momentZeroMomentumSpectrumCondition z2FreeCoeff

theorem euclidRotCovariant_fourMomentumS_iff (q : Fin 4 → ℝ) :
    EuclidRotCovariant trivialRep (fourMomentumS q) ↔ q = 0 := by
  refine ⟨fun hrot => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact not_euclidRotCovariant_fourMomentumS hne hrot
  · subst h0
    rw [fourMomentumS_zero_momentum_eq]
    exact z2FreeOSReconstructedWightman.osAxioms.os1_rotation

theorem tubeCovariant_fourMomentumTubeExtension_iff (q : Fin 4 → ℝ) :
    TubeCovariant trivialRep (fourMomentumTubeExtension q) ↔ q = 0 := by
  refine ⟨fun hcov => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact not_tubeCovariant_fourMomentumTubeExtension hne hcov
  · subst h0
    intro n A z hz hAz α
    change fourMomentumH 0 n α (spinorPhi (A, sl2c_conj A) • z) = _
    rw [fourMomentumH_zero_momentum_eq]
    have h_rhs := momentTubeCovariant z2FreeCoeff n A z hz hAz α
    simpa [momentTubeExtension, momentH, fourMomentumH_zero_momentum_eq] using h_rhs

theorem osAxioms_one_fourMomentumS_iff (q : Fin 4 → ℝ) :
    OSAxioms trivialRep trivialStarStructure 1 (fourMomentumS q) ↔ q = 0 := by
  refine ⟨fun hOS => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact not_osAxioms_fourMomentumS hne 1 hOS
  · subst h0
    rw [fourMomentumS_zero_momentum_eq]
    exact z2FreeOSReconstructedWightman.osAxioms

noncomputable def fourMomentumZeroEuclideanTubeBridge :
    OSEuclideanTubeBridge trivialRep trivialStarStructure 1 (fourMomentumS 0) :=
  Eq.mp (congrArg (OSEuclideanTubeBridge trivialRep trivialStarStructure 1)
    fourMomentumS_zero_momentum_eq.symm) z2FreeEuclideanTubeBridgeOfOSData

theorem eqMp_osEuclideanTubeBridge_W {s t : SchwingerFamily Unit} (h : s = t)
    (B : OSEuclideanTubeBridge trivialRep trivialStarStructure 1 s) :
    (Eq.mp (congrArg (OSEuclideanTubeBridge trivialRep trivialStarStructure 1) h) B).W = B.W := by
  subst h
  rfl

theorem eqMp_osEuclideanTubeBridge_E_H {s t : SchwingerFamily Unit} (h : s = t)
    (B : OSEuclideanTubeBridge trivialRep trivialStarStructure 1 s) :
    (Eq.mp (congrArg (OSEuclideanTubeBridge trivialRep trivialStarStructure 1) h) B).E.H =
      B.E.H := by
  subst h
  rfl

@[simp]
theorem fourMomentumZeroEuclideanTubeBridge_W :
    fourMomentumZeroEuclideanTubeBridge.W = fourMomentumW 0 := by
  unfold fourMomentumZeroEuclideanTubeBridge
  rw [eqMp_osEuclideanTubeBridge_W fourMomentumS_zero_momentum_eq.symm]
  exact fourMomentumW_zero_momentum_eq.symm

@[simp]
theorem fourMomentumZeroEuclideanTubeBridge_H :
    fourMomentumZeroEuclideanTubeBridge.E.H = fourMomentumH 0 := by
  unfold fourMomentumZeroEuclideanTubeBridge
  rw [eqMp_osEuclideanTubeBridge_E_H fourMomentumS_zero_momentum_eq.symm]
  ext n α z
  change vladimirov_H (momentW z2FreeCoeff) n α z = fourMomentumH 0 n α z
  rw [vladimirov_H_eq_zero_eval (momentZeroMomentumSpectrumCondition z2FreeCoeff) n α z,
      vladimirov_H_zero_momentW, fourMomentumH_zero_momentum_eq]

noncomputable def fourMomentumZeroForwardConeEuclideanTubeBridge :
    ForwardConeOSEuclideanTubeBridge trivialRep trivialStarStructure 1 (fourMomentumS 0) :=
  fourMomentumZeroEuclideanTubeBridge.toForwardConeOSEuclideanTubeBridge

@[simp]
theorem fourMomentumZeroForwardConeEuclideanTubeBridge_W :
    fourMomentumZeroForwardConeEuclideanTubeBridge.W = fourMomentumW 0 :=
  fourMomentumZeroEuclideanTubeBridge_W

@[simp]
theorem fourMomentumZeroForwardConeEuclideanTubeBridge_H :
    fourMomentumZeroForwardConeEuclideanTubeBridge.E.H = fourMomentumH 0 :=
  fourMomentumZeroEuclideanTubeBridge_H

noncomputable def fourMomentumZeroOSReconstructedWightman :
    ScalarOSReconstructedWightman 1 (fourMomentumS 0) :=
  Eq.mp (congrArg (ScalarOSReconstructedWightman 1) fourMomentumS_zero_momentum_eq.symm)
    z2FreeOSReconstructedWightman

theorem eqMp_scalarOSReconstructedWightman_W {s t : SchwingerFamily Unit} (h : s = t)
    (P : ScalarOSReconstructedWightman 1 s) :
    (Eq.mp (congrArg (ScalarOSReconstructedWightman 1) h) P).W = P.W := by
  subst h
  rfl

theorem eqMp_scalarOSReconstructedWightman_E_H {s t : SchwingerFamily Unit} (h : s = t)
    (P : ScalarOSReconstructedWightman 1 s) :
    (Eq.mp (congrArg (ScalarOSReconstructedWightman 1) h) P).E.H = P.E.H := by
  subst h
  rfl

@[simp]
theorem fourMomentumZeroOSReconstructedWightman_W :
    fourMomentumZeroOSReconstructedWightman.W = fourMomentumW 0 := by
  unfold fourMomentumZeroOSReconstructedWightman
  rw [eqMp_scalarOSReconstructedWightman_W fourMomentumS_zero_momentum_eq.symm]
  exact fourMomentumW_zero_momentum_eq.symm

@[simp]
theorem fourMomentumZeroOSReconstructedWightman_H :
    fourMomentumZeroOSReconstructedWightman.E.H = fourMomentumH 0 := by
  unfold fourMomentumZeroOSReconstructedWightman
  rw [eqMp_scalarOSReconstructedWightman_E_H fourMomentumS_zero_momentum_eq.symm]
  ext n α z
  exact (fourMomentumH_zero_momentum_eq n α z).symm

noncomputable def fourMomentumZeroForwardConeOSReconstructedWightman :
    ForwardConeOSReconstructedWightman trivialRep trivialStarStructure 1 (fourMomentumS 0) :=
  fourMomentumZeroOSReconstructedWightman.toForwardConeOSReconstructedWightman

@[simp]
theorem fourMomentumZeroForwardConeOSReconstructedWightman_W :
    fourMomentumZeroForwardConeOSReconstructedWightman.W = fourMomentumW 0 :=
  fourMomentumZeroOSReconstructedWightman_W

@[simp]
theorem fourMomentumZeroForwardConeOSReconstructedWightman_H :
    fourMomentumZeroForwardConeOSReconstructedWightman.E.H = fourMomentumH 0 :=
  fourMomentumZeroOSReconstructedWightman_H

theorem tubeCovariant_of_tubeExtension_eq
    (R : HolomorphicLorentzRep ι) {W₁ W₂ : WightmanFamily ι}
    (E₁ : TubeExtension W₁) (E₂ : TubeExtension W₂)
    (hH : ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → E₁.H n α z = E₂.H n α z)
    (hcov : TubeCovariant R E₂) :
    TubeCovariant R E₁ := by
  intro n A z hz hAz α
  rw [hH n α (spinorPhi (A, sl2c_conj A) • z) hAz, hcov n A z hz hAz α]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [hH n β z hz]

theorem not_tubeCovariant_of_schwingerFromTube_eq_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) {W : WightmanFamily Unit} (E : TubeExtension W)
    (hS : ∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → fourMomentumS q n α x = schwingerFromTube E n α x) :
    ¬ TubeCovariant trivialRep E := by
  intro hcov
  exact not_tubeCovariant_fourMomentumTubeExtension hq
    (tubeCovariant_of_tubeExtension_eq trivialRep (fourMomentumTubeExtension q) E
      (tubeExtension_eq_of_schwingerFromTube_eq (fourMomentumTubeExtension q) E hS) hcov)

theorem isEmpty_forwardConeOSEuclideanTubeBridge_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) (η : ℂ) :
    IsEmpty (ForwardConeOSEuclideanTubeBridge trivialRep trivialStarStructure η
      (fourMomentumS q)) :=
  ⟨fun B => not_tubeCovariant_of_schwingerFromTube_eq_fourMomentumS hq B.E
    B.schwinger_eq B.tube_covariant⟩

theorem isEmpty_osEuclideanTubeBridge_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) (η : ℂ) :
    IsEmpty (OSEuclideanTubeBridge trivialRep trivialStarStructure η (fourMomentumS q)) :=
  ⟨fun B => (isEmpty_forwardConeOSEuclideanTubeBridge_fourMomentumS hq η).false
    B.toForwardConeOSEuclideanTubeBridge⟩

theorem isEmpty_forwardConeOSReconstructedWightman_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) (η : ℂ) :
    IsEmpty (ForwardConeOSReconstructedWightman trivialRep trivialStarStructure η
      (fourMomentumS q)) :=
  ⟨fun P => not_tubeCovariant_of_schwingerFromTube_eq_fourMomentumS hq P.E
    P.schwinger_eq P.tube_covariant⟩

theorem isEmpty_osReconstructedWightman_fourMomentumS
    {q : Fin 4 → ℝ} (hq : q ≠ 0) (η : ℂ) :
    IsEmpty (OSReconstructedWightman trivialRep trivialStarStructure η (fourMomentumS q)) :=
  ⟨fun P => (isEmpty_forwardConeOSReconstructedWightman_fourMomentumS hq η).false
    P.toForwardConeOSReconstructedWightman⟩

theorem nonempty_forwardConeOSEuclideanTubeBridge_one_fourMomentumS_iff
    (q : Fin 4 → ℝ) :
    Nonempty (ForwardConeOSEuclideanTubeBridge trivialRep trivialStarStructure 1
      (fourMomentumS q)) ↔ q = 0 := by
  refine ⟨fun ⟨B⟩ => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact (isEmpty_forwardConeOSEuclideanTubeBridge_fourMomentumS hne 1).false B
  · subst h0
    exact ⟨fourMomentumZeroForwardConeEuclideanTubeBridge⟩

theorem nonempty_osEuclideanTubeBridge_one_fourMomentumS_iff (q : Fin 4 → ℝ) :
    Nonempty (OSEuclideanTubeBridge trivialRep trivialStarStructure 1
      (fourMomentumS q)) ↔ q = 0 := by
  refine ⟨fun ⟨B⟩ => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact (isEmpty_osEuclideanTubeBridge_fourMomentumS hne 1).false B
  · subst h0
    exact ⟨fourMomentumZeroEuclideanTubeBridge⟩

theorem nonempty_forwardConeOSReconstructedWightman_one_fourMomentumS_iff
    (q : Fin 4 → ℝ) :
    Nonempty (ForwardConeOSReconstructedWightman trivialRep trivialStarStructure 1
      (fourMomentumS q)) ↔ q = 0 := by
  refine ⟨fun ⟨P⟩ => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact (isEmpty_forwardConeOSReconstructedWightman_fourMomentumS hne 1).false P
  · subst h0
    exact ⟨fourMomentumZeroForwardConeOSReconstructedWightman⟩

theorem nonempty_scalarOSReconstructedWightman_one_fourMomentumS_iff
    (q : Fin 4 → ℝ) :
    Nonempty (ScalarOSReconstructedWightman 1 (fourMomentumS q)) ↔ q = 0 := by
  refine ⟨fun ⟨P⟩ => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact (isEmpty_osReconstructedWightman_fourMomentumS hne 1).false P
  · subst h0
    exact ⟨fourMomentumZeroOSReconstructedWightman⟩

lemma contDiffBump_complex_hasCompactSupport {n : ℕ} {c : Fin n → Fin 4 → ℝ}
    (b : ContDiffBump c) :
    HasCompactSupport (fun x : Fin n → Fin 4 → ℝ => ((b x : ℝ) : ℂ)) :=
  b.hasCompactSupport.comp_left Complex.ofReal_zero

lemma contDiffBump_complex_contDiff {n : ℕ} {c : Fin n → Fin 4 → ℝ}
    (b : ContDiffBump c) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → Fin 4 → ℝ => ((b x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp b.contDiff

noncomputable def contDiffBumpSchwartz {n : ℕ} {c : Fin n → Fin 4 → ℝ}
    (b : ContDiffBump c) : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ :=
  (contDiffBump_complex_hasCompactSupport b).toSchwartzMap
    (contDiffBump_complex_contDiff b)

lemma contDiffBumpSchwartz_apply {n : ℕ} {c : Fin n → Fin 4 → ℝ}
    (b : ContDiffBump c) (x : Fin n → Fin 4 → ℝ) :
    contDiffBumpSchwartz b x = ((b x : ℝ) : ℂ) := rfl

lemma apply_zero_mem_closure_of_mem_forwardConeSpectralRegion_two
    {p : Fin 2 → Fin 4 → ℝ} (hp : p ∈ forwardConeSpectralRegion 2) :
    p 0 ∈ closure forward_light_cone := by
  have h0 := hp.2 0
  have hsum : (∑ i ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), p i) = p 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp
  rwa [hsum] at h0

theorem not_forwardConeSpectrumCondition_fourMomentumW
    {q : Fin 4 → ℝ} (hq : q ∉ closure forward_light_cone) :
    ¬ ForwardConeSpectrumCondition (fourMomentumW q) := by
  intro hspec
  let p₀ : Fin 2 → Fin 4 → ℝ := twoPointMomentum q
  let V : Set (Fin 2 → Fin 4 → ℝ) :=
    (fun p : Fin 2 → Fin 4 → ℝ => p 0) ⁻¹' (closure forward_light_cone)ᶜ
  have hV_open : IsOpen V := isClosed_closure.isOpen_compl.preimage (continuous_apply 0)
  have hp₀ : p₀ ∈ V := by
    change twoPointMomentum q 0 ∉ closure forward_light_cone
    rw [twoPointMomentum_zero]
    exact hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open p₀ hp₀
  let b : ContDiffBump p₀ := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  let f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ :=
    invMinkowskiFourierCLM 2 (contDiffBumpSchwartz b)
  let U : Set (Fin 2 → Fin 4 → ℝ) := {p | ε / 2 < dist p p₀}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hU_sub : forwardConeSpectralRegion 2 ⊆ U := by
    intro p hp
    by_contra hnot
    have hdist : dist p p₀ ≤ ε / 2 := not_lt.mp hnot
    have hmem_ball : p ∈ Metric.ball p₀ ε :=
      Metric.mem_ball.mpr (by linarith)
    have hmem_V : p 0 ∉ closure forward_light_cone :=
      hball hmem_ball
    exact hmem_V (apply_zero_mem_closure_of_mem_forwardConeSpectralRegion_two hp)
  have hU_zero : ∀ p ∈ U, minkowskiFourier f p = 0 := by
    intro p hp
    dsimp [f]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all, contDiffBumpSchwartz_apply,
        b.zero_of_le_dist (le_of_lt hp), Complex.ofReal_zero]
  have hW_zero : fourMomentumW q 2 default f = 0 :=
    hspec 2 default f ⟨U, hU_open, hU_sub, hU_zero⟩
  have hW_one : fourMomentumW q 2 default f = 1 := by
    rw [fourMomentumW_two_apply]
    dsimp [f]
    rw [minkowskiFourier_invMinkowskiFourierCLM_all, contDiffBumpSchwartz_apply]
    change ((b p₀ : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
        Complex.ofReal_one]
  exact one_ne_zero (hW_one.symm.trans hW_zero)

theorem forwardConeSpectrumCondition_fourMomentumW_iff (q : Fin 4 → ℝ) :
    ForwardConeSpectrumCondition (fourMomentumW q) ↔ q ∈ closure forward_light_cone :=
  ⟨fun hspec => by_contra (fun hq => not_forwardConeSpectrumCondition_fourMomentumW hq hspec),
   fourMomentumW_forwardConeSpectrumCondition⟩

lemma eq_of_forall_minkowskiFourier_eq {n : ℕ} {p₁ p₂ : Fin n → Fin 4 → ℝ}
    (h : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      minkowskiFourier f p₁ = minkowskiFourier f p₂) :
    p₁ = p₂ := by
  by_contra hne
  have hd : 0 < dist p₂ p₁ := dist_pos.mpr (Ne.symm hne)
  let b : ContDiffBump p₁ := ⟨dist p₂ p₁ / 3, dist p₂ p₁ / 2, by positivity, by linarith⟩
  let ψ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := contDiffBumpSchwartz b
  have h_eq := h (invMinkowskiFourierCLM n ψ)
  rw [minkowskiFourier_invMinkowskiFourierCLM_all,
      minkowskiFourier_invMinkowskiFourierCLM_all] at h_eq
  change ((b p₁ : ℝ) : ℂ) = ((b p₂ : ℝ) : ℂ) at h_eq
  have hb1 : b p₁ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hb2 : b p₂ = 0 := b.zero_of_le_dist (by change dist p₂ p₁ / 2 ≤ dist p₂ p₁; linarith)
  rw [hb1, hb2] at h_eq
  norm_num at h_eq

noncomputable def boostTwoMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2, 0; 0, 2⁻¹]

noncomputable def boostTwoSL2C : SL2C :=
  ⟨boostTwoMatrix, by
    unfold boostTwoMatrix
    rw [Matrix.det_fin_two_of]
    norm_num⟩

lemma vec_to_spinor_fixed_of_lorentzOfSL2C_mulVec_eq
    {q : Fin 4 → ℝ} (A : SL2C) (hA : (lorentzOfSL2C A).mulVec q = q) :
    A.1 * vec_to_spinor (fun μ => (q μ : ℂ)) * (sl2c_conj A).1ᵀ =
      vec_to_spinor (fun μ => (q μ : ℂ)) := by
  have hC : ((lorentzOfSL2C A).map (algebraMap ℝ ℂ)).mulVec (fun μ => (q μ : ℂ)) =
      fun μ => (q μ : ℂ) := by
    ext μ
    have hμ := congrArg (fun r : ℝ => (r : ℂ)) (congr_fun hA μ)
    dsimp [Matrix.mulVec, dotProduct] at hμ
    push_cast at hμ
    exact hμ
  rw [lorentzOfSL2C_map A] at hC
  change spinorPhi_matrix A (sl2c_conj A) *ᵥ (fun μ => (q μ : ℂ)) = _ at hC
  rw [spinorPhi_matrix_mulVec] at hC
  have h_spin := congrArg vec_to_spinor hC
  simpa [spinor_action, vec_to_spinor_right_inv] using h_spin

lemma eq_zero_of_forall_lorentzOfSL2C_mulVec_eq
    {q : Fin 4 → ℝ} (h : ∀ A : SL2C, (lorentzOfSL2C A).mulVec q = q) :
    q = 0 := by
  have hb := vec_to_spinor_fixed_of_lorentzOfSL2C_mulVec_eq boostTwoSL2C (h boostTwoSL2C)
  have hb00 := congrArg Complex.re (congr_fun (congr_fun hb 0) 0)
  have hb11 := congrArg Complex.re (congr_fun (congr_fun hb 1) 1)
  simp only [boostTwoSL2C, boostTwoMatrix, sl2c_conj, vec_to_spinor, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.transpose_apply,
    add_zero, zero_mul, zero_add, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hb00 hb11
  norm_num at hb00 hb11
  have hd := vec_to_spinor_fixed_of_lorentzOfSL2C_mulVec_eq diagImagSL2C (h diagImagSL2C)
  have hds : (diagImagSL2C : Matrix (Fin 2) (Fin 2) ℂ) = diagImagMatrix := rfl
  have hdc : (sl2c_conj diagImagSL2C : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-Complex.I, 0; 0, Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2c_conj, diagImagSL2C, diagImagMatrix]
  rw [hds, hdc] at hd
  have hd01 : (q 1 : ℂ) - (q 2 : ℂ) * Complex.I = 0 := by
    have h01 := congr_fun (congr_fun hd 0) 1
    simp only [diagImagMatrix, vec_to_spinor_apply_01,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_apply,
      zero_mul] at h01
    linear_combination (h01 - Complex.I_sq * ((q 1 : ℂ) - (q 2 : ℂ) * Complex.I)) / (-2)
  have h0 : q 0 = 0 := by linarith
  have h1 : q 1 = 0 := by simpa using congrArg Complex.re hd01
  have h2 : q 2 = 0 := by
    have him := congrArg Complex.im hd01
    simp at him
    linarith
  have h3 : q 3 = 0 := by linarith
  ext μ
  fin_cases μ <;> assumption

theorem not_poincareCovariant_fourMomentumW
    {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ¬ PoincareCovariant trivialRep (fourMomentumW q) := by
  intro hP
  apply hq
  refine eq_zero_of_forall_lorentzOfSL2C_mulVec_eq (fun A => ?_)
  have h_all : ∀ f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ,
      minkowskiFourier f ((lorentzEquiv 2 A) (twoPointMomentum q)) =
        minkowskiFourier f (twoPointMomentum q) := by
    intro f
    have hcov := wightman_lorentz_cov trivialRep (fourMomentumW q) hP 2 A⁻¹ f default
    have h_prod : (∏ i : Fin 2, trivialRep.rep A⁻¹ ((default : Fin 2 → Unit) i)
        ((default : Fin 2 → Unit) i)) = 1 :=
      Finset.prod_eq_one (fun _ _ => rfl)
    rw [Fintype.sum_unique, h_prod, one_mul] at hcov
    change fourMomentumW q 2 default (schwartzLorentzCLM 2 A⁻¹⁻¹ f) =
      fourMomentumW q 2 default f at hcov
    rw [fourMomentumW_two_apply, fourMomentumW_two_apply,
        minkowskiFourier_schwartzLorentzCLM_n 2 A⁻¹ f (twoPointMomentum q),
        inv_inv] at hcov
    exact hcov
  have h_eq := congr_fun (eq_of_forall_minkowskiFourier_eq h_all) 0
  simpa [lorentzEquiv, lorentzActLM, twoPointMomentum] using h_eq

theorem poincareCovariant_fourMomentumW_iff (q : Fin 4 → ℝ) :
    PoincareCovariant trivialRep (fourMomentumW q) ↔ q = 0 := by
  refine ⟨fun hP => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact not_poincareCovariant_fourMomentumW hne hP
  · subst h0
    rw [fourMomentumW_zero_momentum_eq]
    exact momentPoincareCovariant z2FreeCoeff

lemma exists_spacelike_pos_inner {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ∃ d : Fin 4 → ℝ, is_spacelike d ∧ 0 < minkowskiInner q d := by
  by_cases hs : q 1 = 0 ∧ q 2 = 0 ∧ q 3 = 0
  · obtain ⟨h1, h2, h3⟩ := hs
    have h0 : q 0 ≠ 0 := by
      intro h0
      apply hq
      ext μ
      fin_cases μ <;> assumption
    have hp : 0 < q 0 * q 0 := mul_self_pos.mpr h0
    refine ⟨![q 0, 2 * q 0, 0, 0], ?_, ?_⟩
    · unfold is_spacelike
      rw [minkowskiInner_explicit]
      change q 0 * q 0 - (2 * q 0) * (2 * q 0) - 0 * 0 - 0 * 0 < 0
      nlinarith
    · rw [minkowskiInner_explicit]
      change 0 < q 0 * q 0 - q 1 * (2 * q 0) - q 2 * 0 - q 3 * 0
      rw [h1]
      nlinarith
  · have hpos : 0 < q 1 * q 1 + q 2 * q 2 + q 3 * q 3 := by
      by_contra hle
      push Not at hle
      apply hs
      refine ⟨mul_self_eq_zero.mp ?_, mul_self_eq_zero.mp ?_, mul_self_eq_zero.mp ?_⟩ <;>
        nlinarith [mul_self_nonneg (q 1), mul_self_nonneg (q 2), mul_self_nonneg (q 3)]
    refine ⟨![0, -q 1, -q 2, -q 3], ?_, ?_⟩
    · unfold is_spacelike
      rw [minkowskiInner_explicit]
      change (0 : ℝ) * 0 - (-q 1) * (-q 1) - (-q 2) * (-q 2) - (-q 3) * (-q 3) < 0
      nlinarith
    · rw [minkowskiInner_explicit]
      change 0 < q 0 * 0 - q 1 * (-q 1) - q 2 * (-q 2) - q 3 * (-q 3)
      nlinarith

lemma sum_alternatingMomentum_two_inner (q : Fin 4 → ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    (∑ k : Fin 2, minkowskiInner (alternatingMomentum 2 q k) (x k)) =
      minkowskiInner q (x 0 - x 1) := by
  rw [Fin.sum_univ_two]
  have h0 : alternatingMomentum 2 q 0 = q := by simp [alternatingMomentum]
  have h1 : alternatingMomentum 2 q 1 = -q := by simp [alternatingMomentum]
  rw [h0, h1, minkowskiInner_explicit, minkowskiInner_explicit, minkowskiInner_explicit]
  simp only [Pi.neg_apply, Pi.sub_apply]
  ring

lemma mem_jost_points_two_of_minkowskiInner_sub_lt_zero
    {x : Fin 2 → Fin 4 → ℝ} (hsl : minkowskiInner (x 0 - x 1) (x 0 - x 1) < 0) :
    x ∈ jost_points_n 2 := by
  intro v hv
  have hsub : jost_differences_n 2 x ⊆ {x 0 - x 1} := by
    rintro v ⟨i, hi, rfl⟩
    have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
    subst hi0
    exact rfl
  have hv' := convexHull_mono hsub hv
  rw [convexHull_singleton] at hv'
  rw [hv']
  exact hsl

theorem not_weakLocality_fourMomentumW_any {q : Fin 4 → ℝ} (hq : q ≠ 0) (η : ℂ) :
    ¬ WeakLocality η (fourMomentumW q) := by
  intro hWL
  obtain ⟨d, hd, ha⟩ := exists_spacelike_pos_inner hq
  let lam : ℝ := Real.pi / (4 * minkowskiInner q d)
  have hlam : 0 < lam := div_pos Real.pi_pos (by linarith)
  let φ : (Fin 2 → Fin 4 → ℝ) → ℝ := fun x => minkowskiInner q (x 0 - x 1)
  have hφ_cont : Continuous φ := by
    simp only [φ, minkowskiInner_explicit, Pi.sub_apply]
    fun_prop
  let sp : (Fin 2 → Fin 4 → ℝ) → ℝ := fun x => minkowskiInner (x 0 - x 1) (x 0 - x 1)
  have hsp_cont : Continuous sp := by
    simp only [sp, minkowskiInner_explicit, Pi.sub_apply]
    fun_prop
  let U : Set (Fin 2 → Fin 4 → ℝ) := {x | sp x < 0 ∧ 0 < φ x ∧ φ x < Real.pi / 2}
  have hU : IsOpen U := by
    have h1 : IsOpen {x | sp x < 0} := isOpen_lt hsp_cont continuous_const
    have h2 : IsOpen {x | 0 < φ x} := isOpen_lt continuous_const hφ_cont
    have h3 : IsOpen {x | φ x < Real.pi / 2} := isOpen_lt hφ_cont continuous_const
    exact h1.inter (h2.inter h3)
  let c : Fin 2 → Fin 4 → ℝ := fun i => if i = 0 then lam • d else 0
  have hc0 : c 0 - c 1 = lam • d := by
    ext μ
    simp [c]
  have hφc : φ c = Real.pi / 4 := by
    have h1 : φ c = lam * minkowskiInner q d := by
      simp only [φ, hc0, minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    simp only [lam]
    field_simp
  have hcU : c ∈ U := by
    have hsl : minkowskiInner (lam • d) (lam • d) = lam ^ 2 * minkowskiInner d d := by
      simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [sp, hc0, hsl]
      exact mul_neg_of_pos_of_neg (pow_pos hlam 2) hd
    · rw [hφc]
      positivity
    · rw [hφc]
      linarith [Real.pi_pos]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hcU
  let b : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : ∀ x, b x ≠ 0 → x ∈ U := by
    intro x hx
    apply hball
    have hx' : x ∈ Function.support b := hx
    rw [b.support_eq] at hx'
    change x ∈ Metric.ball c (ε / 2) at hx'
    exact Metric.ball_subset_ball (by linarith) hx'
  let g : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ := contDiffBumpSchwartz b
  let f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ := schwartzRevCLM 2 g
  have hrev_fg : ∀ x : Fin 2 → Fin 4 → ℝ, g (fun i => x (Fin.rev i)) = f x :=
    fun x => (schwartzRevCLM_apply 2 g x).symm
  have hrev_gf : ∀ x : Fin 2 → Fin 4 → ℝ, f (fun i => x (Fin.rev i)) = g x := by
    intro x
    rw [← hrev_fg (fun i => x (Fin.rev i))]
    congr 1
    ext i μ
    rw [Fin.rev_rev]
  have hg_cb : tsupport (g : (Fin 2 → Fin 4 → ℝ) → ℂ) ⊆ Metric.closedBall c (ε / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have hb : x ∈ Function.support b := by
      intro h0
      apply hx
      change ((b x : ℝ) : ℂ) = 0
      rw [h0]
      simp
    rw [b.support_eq] at hb
    change x ∈ Metric.ball c (ε / 2) at hb
    exact Metric.ball_subset_closedBall hb
  have hjost_g : tsupport (g : (Fin 2 → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n 2 := by
    intro x hx
    have hxU : x ∈ U :=
      hball (Metric.closedBall_subset_ball (by linarith) (hg_cb hx))
    exact mem_jost_points_two_of_minkowskiInner_sub_lt_zero hxU.1
  have hf_cb : tsupport (f : (Fin 2 → Fin 4 → ℝ) → ℂ) ⊆
      (fun x : Fin 2 → Fin 4 → ℝ => fun i => x (Fin.rev i)) ⁻¹'
        Metric.closedBall c (ε / 2) := by
    refine closure_minimal (fun x hx => ?_)
      (Metric.isClosed_closedBall.preimage (continuous_pi fun i => continuous_apply (Fin.rev i)))
    have hxg : (fun i => x (Fin.rev i)) ∈ Function.support (g : (Fin 2 → Fin 4 → ℝ) → ℂ) := by
      change g (fun i => x (Fin.rev i)) ≠ 0
      rwa [hrev_fg x]
    exact hg_cb (subset_tsupport _ hxg)
  have hjost_f : tsupport (f : (Fin 2 → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n 2 := by
    intro x hx
    have hyU : (fun i => x (Fin.rev i)) ∈ U :=
      hball (Metric.closedBall_subset_ball (by linarith) (hf_cb hx))
    have hsl : minkowskiInner (x 0 - x 1) (x 0 - x 1) < 0 := by
      have h : minkowskiInner (x 1 - x 0) (x 1 - x 0) < 0 := hyU.1
      simp only [minkowskiInner_explicit, Pi.sub_apply] at h ⊢
      nlinarith [h]
    exact mem_jost_points_two_of_minkowskiInner_sub_lt_zero hsl
  have hWL1 := hWL 2 default f g hjost_f hrev_fg
  have hWL2 := hWL 2 default g f hjost_g hrev_gf
  have h_def : ((default : Fin 2 → Unit) ∘ Fin.rev) = default := rfl
  rw [two_mul_two_sub_one_div_two, pow_one, h_def] at hWL1 hWL2
  have hneg := fourMomentumW_rev_eq_neg q 2 default f g hrev_fg
  rw [h_def] at hneg
  have hsum1 : ∀ x : Fin 2 → Fin 4 → ℝ,
      (∑ k : Fin 2, minkowskiInner (alternatingMomentum 2 q k) (x k)) = φ x :=
    fun x => sum_alternatingMomentum_two_inner q x
  have hsum2 : ∀ x : Fin 2 → Fin 4 → ℝ,
      (∑ k : Fin 2, minkowskiInner (alternatingMomentum 2 (-q) k) (x k)) = -φ x := by
    intro x
    rw [sum_alternatingMomentum_two_inner]
    simp only [φ, minkowskiInner_explicit, Pi.neg_apply]
    ring
  have hi1 : Integrable (fun x : Fin 2 → Fin 4 → ℝ =>
      g x * Complex.exp (-(Complex.I * ((φ x : ℝ) : ℂ)))) := by
    have h := integrable_f_mul_exp_phase 2 g (alternatingMomentum 2 q)
    simp only [hsum1] at h
    exact h
  have hi2 : Integrable (fun x : Fin 2 → Fin 4 → ℝ =>
      g x * Complex.exp (-(Complex.I * ((-φ x : ℝ) : ℂ)))) := by
    have h := integrable_f_mul_exp_phase 2 g (alternatingMomentum 2 (-q))
    simp only [hsum2] at h
    exact h
  have hWg : fourMomentumW q 2 default g =
      ∫ x : Fin 2 → Fin 4 → ℝ, g x * Complex.exp (-(Complex.I * ((φ x : ℝ) : ℂ))) := by
    rw [fourMomentumW_apply, ite_eq_left rfl]
    unfold minkowskiFourier
    simp only [hsum1]
  have hWf : fourMomentumW q 2 default f =
      ∫ x : Fin 2 → Fin 4 → ℝ, g x * Complex.exp (-(Complex.I * ((-φ x : ℝ) : ℂ))) := by
    rw [hneg, fourMomentumW_apply, ite_eq_left rfl]
    unfold minkowskiFourier
    simp only [hsum2]
  have hpt_sub : ∀ x : Fin 2 → Fin 4 → ℝ,
      g x * Complex.exp (-(Complex.I * ((φ x : ℝ) : ℂ))) -
        g x * Complex.exp (-(Complex.I * ((-φ x : ℝ) : ℂ))) =
      ((-2 * (b x * Real.sin (φ x)) : ℝ) : ℂ) * Complex.I := by
    intro x
    have e1 : Complex.exp (-(Complex.I * ((φ x : ℝ) : ℂ))) =
        ((Real.cos (φ x) : ℝ) : ℂ) - ((Real.sin (φ x) : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((φ x : ℝ) : ℂ)) = ((-φ x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have e2 : Complex.exp (-(Complex.I * ((-φ x : ℝ) : ℂ))) =
        ((Real.cos (φ x) : ℝ) : ℂ) + ((Real.sin (φ x) : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((-φ x : ℝ) : ℂ)) = ((φ x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change ((b x : ℝ) : ℂ) * _ - ((b x : ℝ) : ℂ) * _ = _
    rw [e1, e2]
    push_cast
    ring
  have hpt_add : ∀ x : Fin 2 → Fin 4 → ℝ,
      g x * Complex.exp (-(Complex.I * ((φ x : ℝ) : ℂ))) +
        g x * Complex.exp (-(Complex.I * ((-φ x : ℝ) : ℂ))) =
      ((2 * (b x * Real.cos (φ x)) : ℝ) : ℂ) := by
    intro x
    have e1 : Complex.exp (-(Complex.I * ((φ x : ℝ) : ℂ))) =
        ((Real.cos (φ x) : ℝ) : ℂ) - ((Real.sin (φ x) : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((φ x : ℝ) : ℂ)) = ((-φ x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have e2 : Complex.exp (-(Complex.I * ((-φ x : ℝ) : ℂ))) =
        ((Real.cos (φ x) : ℝ) : ℂ) + ((Real.sin (φ x) : ℝ) : ℂ) * Complex.I := by
      rw [show -(Complex.I * ((-φ x : ℝ) : ℂ)) = ((φ x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change ((b x : ℝ) : ℂ) * _ + ((b x : ℝ) : ℂ) * _ = _
    rw [e1, e2]
    push_cast
    ring
  have h_sin_pos : 0 < ∫ x : Fin 2 → Fin 4 → ℝ, b x * Real.sin (φ x) := by
    have hcont : Continuous (fun x : Fin 2 → Fin 4 → ℝ => b x * Real.sin (φ x)) :=
      b.continuous.mul (Real.continuous_sin.comp hφ_cont)
    have hcs : HasCompactSupport (fun x : Fin 2 → Fin 4 → ℝ => b x * Real.sin (φ x)) :=
      b.hasCompactSupport.mul_right
    have hnn : 0 ≤ (fun x : Fin 2 → Fin 4 → ℝ => b x * Real.sin (φ x)) := by
      intro x
      change 0 ≤ b x * Real.sin (φ x)
      by_cases hbx : b x = 0
      · rw [hbx, zero_mul]
      · have hU' := hsupp x hbx
        exact mul_nonneg b.nonneg
          (Real.sin_pos_of_pos_of_lt_pi hU'.2.1 (by linarith [hU'.2.2, Real.pi_pos])).le
    have hc1 : b c * Real.sin (φ c) ≠ 0 := by
      have hb1 : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
      rw [hb1, hφc, Real.sin_pi_div_four]
      exact mul_ne_zero one_ne_zero (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero)
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs hnn hc1
  have h_cos_pos : 0 < ∫ x : Fin 2 → Fin 4 → ℝ, b x * Real.cos (φ x) := by
    have hcont : Continuous (fun x : Fin 2 → Fin 4 → ℝ => b x * Real.cos (φ x)) :=
      b.continuous.mul (Real.continuous_cos.comp hφ_cont)
    have hcs : HasCompactSupport (fun x : Fin 2 → Fin 4 → ℝ => b x * Real.cos (φ x)) :=
      b.hasCompactSupport.mul_right
    have hnn : 0 ≤ (fun x : Fin 2 → Fin 4 → ℝ => b x * Real.cos (φ x)) := by
      intro x
      change 0 ≤ b x * Real.cos (φ x)
      by_cases hbx : b x = 0
      · rw [hbx, zero_mul]
      · have hU' := hsupp x hbx
        exact mul_nonneg b.nonneg
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hU'.2.1, Real.pi_pos], hU'.2.2⟩).le
    have hc1 : b c * Real.cos (φ c) ≠ 0 := by
      have hb1 : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
      rw [hb1, hφc, Real.cos_pi_div_four]
      exact mul_ne_zero one_ne_zero (div_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) two_ne_zero)
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs hnn hc1
  have h_sub_ne : fourMomentumW q 2 default g - fourMomentumW q 2 default f ≠ 0 := by
    intro h0
    rw [hWg, hWf, ← integral_sub hi1 hi2] at h0
    have h3 : (∫ x : Fin 2 → Fin 4 → ℝ,
        (((-2 * (b x * Real.sin (φ x)) : ℝ) : ℂ) * Complex.I)) = 0 :=
      (integral_congr_ae (Filter.Eventually.of_forall (fun x => (hpt_sub x).symm))).trans h0
    rw [integral_mul_const, integral_complex_ofReal] at h3
    have h4 : ∫ x : Fin 2 → Fin 4 → ℝ, -2 * (b x * Real.sin (φ x)) = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact_mod_cast h
      · exact absurd h Complex.I_ne_zero
    rw [integral_const_mul] at h4
    linarith
  have h_add_ne : fourMomentumW q 2 default g + fourMomentumW q 2 default f ≠ 0 := by
    intro h0
    rw [hWg, hWf, ← integral_add hi1 hi2] at h0
    have h3 : (∫ x : Fin 2 → Fin 4 → ℝ,
        ((2 * (b x * Real.cos (φ x)) : ℝ) : ℂ)) = 0 :=
      (integral_congr_ae (Filter.Eventually.of_forall (fun x => (hpt_add x).symm))).trans h0
    rw [integral_complex_ofReal] at h3
    have h4 : ∫ x : Fin 2 → Fin 4 → ℝ, 2 * (b x * Real.cos (φ x)) = 0 := by
      exact_mod_cast h3
    rw [integral_const_mul] at h4
    linarith
  have h_sub_eq : (1 + η) * (fourMomentumW q 2 default g - fourMomentumW q 2 default f) = 0 := by
    linear_combination hWL2 - hWL1
  have h_add_eq : (1 - η) * (fourMomentumW q 2 default g + fourMomentumW q 2 default f) = 0 := by
    linear_combination hWL2 + hWL1
  have h_eta1 : 1 + η = 0 := (mul_eq_zero.mp h_sub_eq).resolve_right h_sub_ne
  have h_eta2 : 1 - η = 0 := (mul_eq_zero.mp h_add_eq).resolve_right h_add_ne
  exact one_ne_zero (by linear_combination (1 / 2 : ℂ) * h_eta1 + (1 / 2 : ℂ) * h_eta2)

theorem not_weakLocality_fourMomentumW {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    ¬ WeakLocality 1 (fourMomentumW q) :=
  not_weakLocality_fourMomentumW_any hq 1

theorem weakLocality_one_fourMomentumW_iff (q : Fin 4 → ℝ) :
    WeakLocality 1 (fourMomentumW q) ↔ q = 0 := by
  refine ⟨fun hWL => ?_, fun h0 => ?_⟩
  · by_contra hne
    exact not_weakLocality_fourMomentumW hne hWL
  · subst h0
    exact fourMomentumWeakLocality_zero

theorem fourMomentum_closure_forward_light_cone_master
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) (hne : q ≠ 0) :
    ForwardConeSpectrumCondition (fourMomentumW q) ∧
    ¬ ZeroMomentumSpectrumCondition (fourMomentumW q) ∧
    ¬ PoincareCovariant trivialRep (fourMomentumW q) ∧
    (∀ η : ℂ, ¬ WeakLocality η (fourMomentumW q)) ∧
    Positivity trivialStarStructure (fourMomentumW q) ∧
    WightmanPCT 1 trivialRep (fourMomentumW q) ∧
    TubeTranslationInvariant (fourMomentumTubeExtension q) ∧
    TubeWickHermiticity trivialStarStructure (fourMomentumTubeExtension q) ∧
    TubeWeakLocality 1 (fourMomentumTubeExtension q) ∧
    ¬ TubeCovariant trivialRep (fourMomentumTubeExtension q) ∧
    OSTranslationInvariant (fourMomentumS q) ∧
    OSHermiticity trivialStarStructure (fourMomentumS q) ∧
    OSReflectionPositive trivialStarStructure (fourMomentumS q) ∧
    OSVacuumNormalized (fourMomentumS q) ∧
    OSTimeClusterDecomposition (fourMomentumOSData q) ∧
    OSDiagonalKernelBounded trivialStarStructure (fourMomentumS q) ∧
    OSContractionCondition (fourMomentumOSData q) ∧
    (∀ η : ℂ, ¬ OSAxioms trivialRep trivialStarStructure η (fourMomentumS q)) ∧
    (∀ η : ℂ,
      IsEmpty (ForwardConeOSReconstructedWightman trivialRep trivialStarStructure η
        (fourMomentumS q))) :=
  ⟨fourMomentumW_forwardConeSpectrumCondition hq,
   not_zeroMomentumSpectrumCondition_fourMomentumW hne,
   not_poincareCovariant_fourMomentumW hne,
   not_weakLocality_fourMomentumW_any hne,
   fourMomentumW_positivity q,
   fourMomentumW_pct q,
   fourMomentumTubeTranslationInvariant q,
   fourMomentumTubeWickHermiticity q,
   fourMomentumTubeWeakLocality_one q,
   not_tubeCovariant_fourMomentumTubeExtension hne,
   fourMomentumOSTranslationInvariant q,
   fourMomentumOSHermiticity q,
   fourMomentumOSReflectionPositive q,
   fourMomentumS_vacuumNormalized q,
   fourMomentumOSTimeCluster_of_mem_closure_forward_light_cone hq hne,
   fourMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone hq,
   fourMomentumOSContraction_of_mem_closure_forward_light_cone hq,
   not_osAxioms_fourMomentumS hne,
   isEmpty_forwardConeOSReconstructedWightman_fourMomentumS hne⟩

theorem fourMomentum_closure_forward_light_cone_hilbert
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone) :
    Nonempty (OSHilbert (fourMomentumOSData q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
    Nonempty (OSSpectralDecomposition (fourMomentumOSData q)
      (fourMomentumOSContraction_of_mem_closure_forward_light_cone hq) 2) ∧
    Nonempty (OSHolomorphicSemigroup (fourMomentumOSData q)
      (fourMomentumOSContraction_of_mem_closure_forward_light_cone hq)) ∧
    Nonempty (OSSpectralMeasure (fourMomentumOSData q)
      (fourMomentumOSContraction_of_mem_closure_forward_light_cone hq) (Fin 2)) :=
  ⟨⟨fourMomentumHilbertLinearIsometryEquiv q⟩,
   ⟨fourMomentumOSSpectralDecomposition_of_mem_closure_forward_light_cone hq⟩,
   ⟨fourMomentumOSHolomorphicSemigroup_of_mem_closure_forward_light_cone hq⟩,
   ⟨fourMomentumOSSpectralMeasure_of_mem_closure_forward_light_cone hq⟩⟩

theorem fourMomentum_axiom_characterization_master (q : Fin 4 → ℝ) :
    (ForwardConeSpectrumCondition (fourMomentumW q) ↔ q ∈ closure forward_light_cone) ∧
    (ZeroMomentumSpectrumCondition (fourMomentumW q) ↔ q = 0) ∧
    (PoincareCovariant trivialRep (fourMomentumW q) ↔ q = 0) ∧
    (WeakLocality 1 (fourMomentumW q) ↔ q = 0) ∧
    (TubeCovariant trivialRep (fourMomentumTubeExtension q) ↔ q = 0) ∧
    (OSScalarRotInvariant (fourMomentumS q) ↔ q = euclidTimeVec (q 0)) ∧
    (OSSpinorRotCovariant trivialRep (fourMomentumS q) ↔ q = euclidTimeVec (q 0)) ∧
    (EuclidRotCovariant trivialRep (fourMomentumS q) ↔ q = 0) ∧
    (OSDiagonalKernelBounded trivialStarStructure (fourMomentumS q) ↔ 0 ≤ q 0) ∧
    (OSContractionCondition (fourMomentumOSData q) ↔ 0 ≤ q 0) ∧
    (OSTimeClusterDecomposition (fourMomentumOSData q) ↔ 0 < q 0) ∧
    (OSAxioms trivialRep trivialStarStructure 1 (fourMomentumS q) ↔ q = 0) ∧
    (Nonempty (ForwardConeOSEuclideanTubeBridge trivialRep trivialStarStructure 1
      (fourMomentumS q)) ↔ q = 0) ∧
    (Nonempty (OSEuclideanTubeBridge trivialRep trivialStarStructure 1
      (fourMomentumS q)) ↔ q = 0) ∧
    (Nonempty (ForwardConeOSReconstructedWightman trivialRep trivialStarStructure 1
      (fourMomentumS q)) ↔ q = 0) ∧
    (Nonempty (ScalarOSReconstructedWightman 1 (fourMomentumS q)) ↔ q = 0) :=
  ⟨forwardConeSpectrumCondition_fourMomentumW_iff q,
   zeroMomentumSpectrumCondition_fourMomentumW_iff q,
   poincareCovariant_fourMomentumW_iff q,
   weakLocality_one_fourMomentumW_iff q,
   tubeCovariant_fourMomentumTubeExtension_iff q,
   osScalarRotInvariant_fourMomentumS_iff q,
   osSpinorRotCovariant_fourMomentumS_iff q,
   euclidRotCovariant_fourMomentumS_iff q,
   osDiagonalKernelBounded_fourMomentumS_iff q,
   osContractionCondition_fourMomentumOSData_iff q,
   osTimeClusterDecomposition_fourMomentumOSData_iff q,
   osAxioms_one_fourMomentumS_iff q,
   nonempty_forwardConeOSEuclideanTubeBridge_one_fourMomentumS_iff q,
   nonempty_osEuclideanTubeBridge_one_fourMomentumS_iff q,
   nonempty_forwardConeOSReconstructedWightman_one_fourMomentumS_iff q,
   nonempty_scalarOSReconstructedWightman_one_fourMomentumS_iff q⟩

theorem analyticAt_fourMomentumH (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (fourMomentumH q n α) z := by
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · simp only [ite_eq_left hn]
    exact vladimirov_kernel_analyticAt n (alternatingMomentum n q) z
  · simp only [ite_eq_right hn]
    exact analyticAt_const

theorem integrable_fourMomentumH_line_mul_f (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ =>
      fourMomentumH q n α (tubeBoundaryLine n x v t) * f x) volume := by
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · simp only [ite_eq_left hn]
    exact integrable_vladimirov_kernel_line_mul_f n f (alternatingMomentum n q) v t
  · simp only [ite_eq_right hn, zero_mul]
    exact integrable_zero _ _ _

noncomputable def multiMomentumSpectralFamily (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    ForwardConeSpectralFamily Unit where
  m _ := m
  c n _ k := if n % 2 = 0 then (w k : ℂ) else 0
  p n _ k := if n % 2 = 0 then alternatingMomentum n (q k) else 0
  mem_forwardCone n _ k := by
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn]
      exact alternatingMomentum_mem_forwardConeSpectralRegion n hn (hq k)
    · rw [ite_eq_right hn]
      exact zero_mem_forwardConeSpectralRegion n

noncomputable def multiMomentumW (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ) :
    WightmanFamily Unit :=
  fun n α => ∑ r : Fin m, (w r : ℂ) • fourMomentumW (q r) n α

@[simp]
theorem multiMomentumW_apply (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    multiMomentumW m w q n α f =
      ∑ r : Fin m, (w r : ℂ) * fourMomentumW (q r) n α f := by
  dsimp [multiMomentumW]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [_root_.smul_apply]
  rfl

noncomputable def multiMomentumH (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  ∑ r : Fin m, (w r : ℂ) * fourMomentumH (q r) n α z

@[simp]
theorem multiMomentumSpectralFamily_toWightmanFamily
    {m : ℕ} (w : Fin m → ℝ) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    (multiMomentumSpectralFamily m w q hq).toWightmanFamily =
      multiMomentumW m w q := by
  ext n α f
  rw [ForwardConeSpectralFamily.toWightmanFamily_apply, multiMomentumW_apply]
  unfold multiMomentumSpectralFamily
  dsimp only
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [fourMomentumW_apply]
  split_ifs <;> simp

@[simp]
theorem multiMomentumSpectralFamily_H
    {m : ℕ} (w : Fin m → ℝ) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) :
    (multiMomentumSpectralFamily m w q hq).H n α z =
      multiMomentumH m w q n α z := by
  unfold ForwardConeSpectralFamily.H multiMomentumSpectralFamily multiMomentumH
  dsimp only
  refine Finset.sum_congr rfl (fun r _ => ?_)
  unfold fourMomentumH
  split_ifs <;> simp

theorem analyticAt_multiMomentumH (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (multiMomentumH m w q n α) z := by
  unfold multiMomentumH
  refine analyticAt_finset_sum_normed Finset.univ (fun r _ => ?_)
  exact analyticAt_const.mul (analyticAt_fourMomentumH (q r) n α z)

theorem analyticOnNhd_multiMomentumH (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (multiMomentumH m w q n α) s :=
  fun z _ => analyticAt_multiMomentumH m w q n α z

theorem analyticOn_multiMomentumH (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (multiMomentumH m w q n α) s :=
  (analyticOnNhd_multiMomentumH m w q n α s).analyticOn

theorem tendsto_integral_multiMomentumH_line_mul_f (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) (v : Fin 4 → ℝ)
    (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        multiMomentumH m w q n α (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (multiMomentumW m w q n α f)) := by
  have h_eq : (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        multiMomentumH m w q n α (tubeBoundaryLine n x v t) * f x) =
      (fun t : ℝ => ∑ r : Fin m, (w r : ℂ) *
        (∫ x : Fin n → Fin 4 → ℝ,
          fourMomentumH (q r) n α (tubeBoundaryLine n x v t) * f x)) := by
    ext t
    have h_int : (fun x : Fin n → Fin 4 → ℝ =>
          multiMomentumH m w q n α (tubeBoundaryLine n x v t) * f x) =
        (fun x : Fin n → Fin 4 → ℝ =>
          ∑ r : Fin m, (w r : ℂ) *
            (fourMomentumH (q r) n α (tubeBoundaryLine n x v t) * f x)) := by
      ext x
      dsimp [multiMomentumH]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => mul_assoc _ _ _)
    rw [h_int, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun r _ => integral_const_mul _ _)
    · intro r _
      exact (integrable_fourMomentumH_line_mul_f (q r) n α f v t).const_mul (w r : ℂ)
  rw [h_eq, multiMomentumW_apply]
  refine tendsto_finsetSum Finset.univ (fun r _ => ?_)
  exact ((fourMomentumTubeExtension (q r)).boundary n α f v hv).const_mul (w r : ℂ)

noncomputable def multiMomentumTubeExtension (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    TubeExtension (multiMomentumW m w q) where
  H := multiMomentumH m w q
  analytic n α := analyticOn_multiMomentumH m w q n α (forward_tube_n n)
  boundary n α f v hv := tendsto_integral_multiMomentumH_line_mul_f m w q n α f v hv

@[simp]
theorem multiMomentumTubeExtension_H (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ) :
    (multiMomentumTubeExtension m w q).H = multiMomentumH m w q := rfl

noncomputable def multiMomentumS (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ) :
    SchwingerFamily Unit :=
  schwingerFromTube (multiMomentumTubeExtension m w q)

@[simp]
theorem multiMomentumS_apply (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ) :
    multiMomentumS m w q n α x =
      ∑ r : Fin m, (w r : ℂ) * fourMomentumS (q r) n α x := rfl

@[simp]
theorem multiMomentumH_zero (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (α : Fin 0 → Unit) (z : Fin 0 → Fin 4 → ℂ) :
    multiMomentumH m w q 0 α z = ((∑ r : Fin m, w r : ℝ) : ℂ) := by
  unfold multiMomentumH
  simp

@[simp]
theorem multiMomentumS_zero (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (α : Fin 0 → Unit) (x : Fin 0 → Fin 4 → ℝ) :
    multiMomentumS m w q 0 α x = ((∑ r : Fin m, w r : ℝ) : ℂ) := by
  rw [multiMomentumS_apply]
  simp

theorem multiMomentumS_vacuumNormalized_iff (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    OSVacuumNormalized (multiMomentumS m w q) ↔ ∑ r : Fin m, w r = 1 := by
  unfold OSVacuumNormalized
  rw [multiMomentumS_zero]
  exact_mod_cast Iff.rfl

theorem multiMomentumS_vacuumNormalized {m : ℕ} {w : Fin m → ℝ}
    (hw : ∑ r : Fin m, w r = 1) (q : Fin m → Fin 4 → ℝ) :
    OSVacuumNormalized (multiMomentumS m w q) :=
  (multiMomentumS_vacuumNormalized_iff m w q).mpr hw

@[simp]
theorem multiMomentumW_one_const_one (q₀ : Fin 4 → ℝ) :
    multiMomentumW 1 (fun _ => 1) (fun _ => q₀) = fourMomentumW q₀ := by
  ext n α f
  rw [multiMomentumW_apply, Fin.sum_univ_one]
  simp

@[simp]
theorem multiMomentumH_one_const_one (q₀ : Fin 4 → ℝ) :
    multiMomentumH 1 (fun _ => 1) (fun _ => q₀) = fourMomentumH q₀ := by
  ext n α z
  unfold multiMomentumH
  rw [Fin.sum_univ_one]
  simp

@[simp]
theorem multiMomentumS_one_const_one (q₀ : Fin 4 → ℝ) :
    multiMomentumS 1 (fun _ => 1) (fun _ => q₀) = fourMomentumS q₀ := by
  ext n α x
  rw [multiMomentumS_apply, Fin.sum_univ_one]
  simp

@[simp]
theorem multiMomentumH_two_euclidTimeVec (m : ℕ) (w E : Fin m → ℝ)
    (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    multiMomentumH m w (fun r => euclidTimeVec (E r)) 2 α z =
      discreteKallenLehmannTube m w E z := by
  unfold multiMomentumH discreteKallenLehmannTube
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [fourMomentumH_two_euclidTimeVec]

@[simp]
theorem multiMomentumS_two_euclidTimeVec (m : ℕ) (w E : Fin m → ℝ)
    (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ) :
    multiMomentumS m w (fun r => euclidTimeVec (E r)) 2 α x =
      discreteKallenLehmannEuclid m w E x := by
  rw [multiMomentumS_apply]
  unfold discreteKallenLehmannEuclid
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [fourMomentumS_two_euclidTimeVec]

theorem multiMomentumH_two_euclidTimeVec_eq_measureKallenLehmannTube
    (m : ℕ) (w E : Fin m → ℝ) (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    multiMomentumH m w (fun r => euclidTimeVec (E r)) 2 α z =
      measureKallenLehmannTube Measure.count w E z := by
  rw [multiMomentumH_two_euclidTimeVec,
      measureKallenLehmannTube_count_eq_discreteKallenLehmannTube]

theorem multiMomentumS_two_euclidTimeVec_eq_measureKallenLehmannEuclid
    (m : ℕ) (w E : Fin m → ℝ) (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ) :
    multiMomentumS m w (fun r => euclidTimeVec (E r)) 2 α x =
      measureKallenLehmannEuclid Measure.count w E x := by
  rw [multiMomentumS_two_euclidTimeVec,
      measureKallenLehmannEuclid_count_eq_discreteKallenLehmannEuclid]

theorem multiMomentumTubeTranslationInvariant (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    TubeTranslationInvariant (multiMomentumTubeExtension m w q) := by
  intro n α z a hz
  change multiMomentumH m w q n α (fun i => z i + a) = multiMomentumH m w q n α z
  unfold multiMomentumH
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr : fourMomentumH (q r) n α (fun i => z i + a) = fourMomentumH (q r) n α z :=
    fourMomentumTubeTranslationInvariant (q r) n α z a hz
  rw [hr]

theorem multiMomentumOSTranslationInvariant (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    OSTranslationInvariant (multiMomentumS m w q) :=
  schwingerFromTube_translation_invariant (multiMomentumTubeExtension m w q)
    (multiMomentumTubeTranslationInvariant m w q)

theorem multiMomentumW_translationInvariant (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    multiMomentumW m w q n α f' = multiMomentumW m w q n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant
    (multiMomentumTubeExtension m w q)
    (multiMomentumTubeTranslationInvariant m w q) n α a f f' hf'

theorem multiMomentumTubeWickHermiticity (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    TubeWickHermiticity trivialStarStructure (multiMomentumTubeExtension m w q) := by
  intro n α z hz hstar
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, multiMomentumTubeExtension_H, multiMomentumH,
    star_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr := fourMomentumTubeWickHermiticity (q r) n α z hz hstar
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, fourMomentumTubeExtension_H] at hr
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hr]

theorem multiMomentumOSHermiticity (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    OSHermiticity trivialStarStructure (multiMomentumS m w q) :=
  schwingerFromTube_os_hermiticity trivialStarStructure
    (multiMomentumTubeExtension m w q)
    (multiMomentumTubeWickHermiticity m w q)

theorem multiMomentumTubeWeakLocality_one (m : ℕ) (w : Fin m → ℝ)
    (q : Fin m → Fin 4 → ℝ) :
    TubeWeakLocality 1 (multiMomentumTubeExtension m w q) := by
  intro n α z hz
  rw [one_pow, one_mul]
  change multiMomentumH m w q n α (-(z ∘ Fin.rev)) =
    multiMomentumH m w q n (α ∘ Fin.rev) z
  unfold multiMomentumH
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr := fourMomentumTubeWeakLocality_one (q r) n α z hz
  rw [one_pow, one_mul] at hr
  exact congrArg ((w r : ℂ) * ·) hr

theorem multiMomentumOSSymmetric (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    multiMomentumS m w q n α (-(x ∘ Fin.rev)) =
      (1 : ℂ) ^ (n * (n - 1) / 2) * multiMomentumS m w q n (α ∘ Fin.rev) x :=
  schwingerFromTube_weakLocality (multiMomentumTubeExtension m w q)
    (multiMomentumTubeWeakLocality_one m w q) n α x hx

theorem multiMomentumW_pct (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ) :
    WightmanPCT 1 trivialRep (multiMomentumW m w q) :=
  wightman_pct_trivialRep_of_tube (multiMomentumTubeExtension m w q)
    (multiMomentumTubeTranslationInvariant m w q)
    (multiMomentumTubeWeakLocality_one m w q)

theorem multiMomentumS_contDiffOn (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Unit) :
    ContDiffOn ℝ (⊤ : ℕ∞) (multiMomentumS m w q n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn (multiMomentumTubeExtension m w q) n α

theorem osScalarRotInvariant_multiMomentumS_of_forall_eq_euclidTimeVec
    (m : ℕ) (w : Fin m → ℝ) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r = euclidTimeVec (q r 0)) :
    OSScalarRotInvariant (multiMomentumS m w q) := by
  intro n U α x hx
  rw [multiMomentumS_apply, multiMomentumS_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hr : OSScalarRotInvariant (fourMomentumS (q r)) := by
    rw [hq r]
    exact fourMomentumS_euclidTimeVec_scalarRotInvariant (q r 0)
  rw [hr n U α x hx]

theorem osSpinorRotCovariant_multiMomentumS_of_forall_eq_euclidTimeVec
    (m : ℕ) (w : Fin m → ℝ) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r = euclidTimeVec (q r 0)) :
    OSSpinorRotCovariant trivialRep (multiMomentumS m w q) := by
  intro n U α x hx
  have h_prod :
      (∏ i : Fin n, osSpinorRotMatrix trivialRep U (α i) (α i)) = 1 :=
    Finset.prod_eq_one (fun i _ => rfl)
  rw [Fintype.sum_unique, h_prod, one_mul]
  exact osScalarRotInvariant_multiMomentumS_of_forall_eq_euclidTimeVec m w hq n U α x hx

theorem osScalarRotInvariant_multiMomentumS_euclidTimeVec
    (m : ℕ) (w E : Fin m → ℝ) :
    OSScalarRotInvariant (multiMomentumS m w (fun r => euclidTimeVec (E r))) :=
  osScalarRotInvariant_multiMomentumS_of_forall_eq_euclidTimeVec m w
    (fun r => by simp [euclidTimeVec])

theorem osSpinorRotCovariant_multiMomentumS_euclidTimeVec
    (m : ℕ) (w E : Fin m → ℝ) :
    OSSpinorRotCovariant trivialRep
      (multiMomentumS m w (fun r => euclidTimeVec (E r))) :=
  osSpinorRotCovariant_multiMomentumS_of_forall_eq_euclidTimeVec m w
    (fun r => by simp [euclidTimeVec])

lemma sum_sum_sum_fin_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (m : ℕ) (f : α → β → Fin m → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ r : Fin m, f a b r) =
      ∑ r : Fin m, ∑ a ∈ s, ∑ b ∈ t, f a b r := by
  have h1 : ∀ a ∈ s,
      (∑ b ∈ t, ∑ r : Fin m, f a b r) = ∑ r : Fin m, ∑ b ∈ t, f a b r :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

theorem multiMomentumW_sesquilinear_eq (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (N : ℕ) (G : ∀ j k : ℕ, (Fin j → Unit) → (Fin k → Unit) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
        (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
          multiMomentumW m w q (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      ∑ r : Fin m, (w r : ℂ) *
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          ∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
            (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
              fourMomentumW (q r) (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) := by
  have h_inner : ∀ j k : ℕ,
      (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
        (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
          multiMomentumW m w q (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      ∑ r : Fin m, (w r : ℂ) *
        (∑ α : Fin j → Unit, ∑ α' : Fin k → Unit, ∑ β : Fin j → Unit,
          (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
            fourMomentumW (q r) (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) := by
    intro j k
    simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
      Finset.prod_const_one, one_mul, multiMomentumW_apply]
  simp_rw [h_inner]
  rw [sum_sum_sum_fin_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp_rw [Finset.mul_sum]

theorem multiMomentumW_positivity {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    Positivity trivialStarStructure (multiMomentumW m w q) := by
  intro N F G hG
  rw [multiMomentumW_sesquilinear_eq]
  refine Finset.sum_nonneg (fun r _ => ?_)
  have h_wr : (0 : ℂ) ≤ (w r : ℂ) := by exact_mod_cast hw r
  exact mul_nonneg h_wr (fourMomentumW_positivity (q r) N F G hG)

theorem osKernel_multiMomentumS_eq (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (A B : OSConfig Unit) :
    osKernel trivialStarStructure (multiMomentumS m w q) A B =
      ∑ r : Fin m, (w r : ℂ) * osKernel trivialStarStructure (fourMomentumS (q r)) A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold osKernel
  simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
    Finset.prod_const_one, one_mul, multiMomentumS_apply]

theorem osPreInner_multiMomentumS_eq (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (Ψ Φ : OSConfig Unit →₀ ℂ) :
    osPreInner trivialStarStructure (multiMomentumS m w q) Ψ Φ =
      ∑ r : Fin m, (w r : ℂ) * osPreInner trivialStarStructure (fourMomentumS (q r)) Ψ Φ := by
  unfold osPreInner Finsupp.sum
  simp_rw [osKernel_multiMomentumS_eq, Finset.mul_sum]
  rw [sum_sum_sum_fin_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  ring

theorem multiMomentumOSReflectionPositive {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    OSReflectionPositive trivialStarStructure (multiMomentumS m w q) := by
  intro Ψ
  rw [osPreInner_multiMomentumS_eq, Complex.re_sum]
  refine Finset.sum_nonneg (fun r _ => ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hw r) (fourMomentumOSReflectionPositive (q r) Ψ)

noncomputable def multiMomentumOSData {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    OSReflectionPositiveData trivialRep trivialStarStructure where
  𝒮 := multiMomentumS m w q
  hermiticity := multiMomentumOSHermiticity m w q
  positivity := multiMomentumOSReflectionPositive hw q

@[simp]
lemma multiMomentumOSData_S {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (q : Fin m → Fin 4 → ℝ) :
    (multiMomentumOSData hw q).𝒮 = multiMomentumS m w q := rfl

theorem multiMomentumW_forwardConeSpectrumCondition {m : ℕ} (w : Fin m → ℝ)
    {q : Fin m → Fin 4 → ℝ} (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (multiMomentumW m w q) := by
  rw [← multiMomentumSpectralFamily_toWightmanFamily w hq]
  exact (multiMomentumSpectralFamily m w q hq).forwardConeSpectrumCondition

theorem norm_multiMomentumH_le_sum {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → Unit) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖multiMomentumH m w q n α z‖ ≤ ∑ r : Fin m, w r := by
  unfold multiMomentumH
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun r _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw r)]
  have h_le := norm_fourMomentumH_le_one (hq r) n α hz
  nlinarith [hw r]

theorem multiMomentumOSDiagonalKernelBounded {m : ℕ} (w : Fin m → ℝ)
    {q : Fin m → Fin 4 → ℝ} (hq0 : ∀ r : Fin m, 0 ≤ q r 0) :
    OSDiagonalKernelBounded trivialStarStructure (multiMomentumS m w q) := by
  intro A
  choose c hc using fun r : Fin m => fourMomentumOSDiagonalKernelBounded (hq0 r) A
  refine ⟨∑ r : Fin m, ‖w r‖ * c r, fun τ hτ => ?_⟩
  rw [osKernel_multiMomentumS_eq]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun r _ => ?_))
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hc r τ hτ) (norm_nonneg (w r))

theorem multiMomentumOSContraction {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) {q : Fin m → Fin 4 → ℝ}
    (hq0 : ∀ r : Fin m, 0 ≤ q r 0) :
    OSContractionCondition (multiMomentumOSData hw q) :=
  osContractionCondition_of_diagonalKernelBounded (multiMomentumOSData hw q)
    (multiMomentumOSTranslationInvariant m w q)
    (multiMomentumOSDiagonalKernelBounded w hq0)

theorem multiMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone
    {m : ℕ} (w : Fin m → ℝ) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    OSDiagonalKernelBounded trivialStarStructure (multiMomentumS m w q) :=
  multiMomentumOSDiagonalKernelBounded w
    (fun r => (closure_forward_light_cone_subset (hq r)).1)

theorem multiMomentumOSContraction_of_mem_closure_forward_light_cone
    {m : ℕ} {w : Fin m → ℝ} (hw : ∀ r : Fin m, 0 ≤ w r)
    {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    OSContractionCondition (multiMomentumOSData hw q) :=
  multiMomentumOSContraction hw
    (fun r => (closure_forward_light_cone_subset (hq r)).1)

theorem tendsto_osKernel_multiMomentumS_timeShift {m : ℕ} (w : Fin m → ℝ)
    {q : Fin m → Fin 4 → ℝ} (hq0 : ∀ r : Fin m, 0 < q r 0)
    (A B : OSConfig Unit) :
    Tendsto
      (fun τ : ℝ =>
        osKernel trivialStarStructure (multiMomentumS m w q) A
          (osConfigTimeShift (max τ 0) (le_max_right τ 0) B))
      atTop
      (𝓝 (∑ r : Fin m, (w r : ℂ) *
        (osKernel trivialStarStructure (fourMomentumS (q r)) A (osVacuumConfig Unit) *
          osKernel trivialStarStructure (fourMomentumS (q r)) (osVacuumConfig Unit) B))) := by
  have h_eq :
      (fun τ : ℝ =>
        osKernel trivialStarStructure (multiMomentumS m w q) A
          (osConfigTimeShift (max τ 0) (le_max_right τ 0) B)) =
      (fun τ : ℝ =>
        ∑ r : Fin m, (w r : ℂ) *
          osKernel trivialStarStructure (fourMomentumS (q r)) A
            (osConfigTimeShift (max τ 0) (le_max_right τ 0) B)) := by
    ext τ
    exact osKernel_multiMomentumS_eq m w q A (osConfigTimeShift (max τ 0) (le_max_right τ 0) B)
  rw [h_eq]
  refine tendsto_finsetSum Finset.univ (fun r _ => ?_)
  exact (fourMomentumOSTimeCluster (hq0 r) A B).const_mul (w r : ℂ)

theorem multiMomentum_master {m : ℕ} {w : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) {q : Fin m → Fin 4 → ℝ}
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (multiMomentumW m w q) ∧
    Positivity trivialStarStructure (multiMomentumW m w q) ∧
    WightmanPCT 1 trivialRep (multiMomentumW m w q) ∧
    TubeTranslationInvariant (multiMomentumTubeExtension m w q) ∧
    TubeWickHermiticity trivialStarStructure (multiMomentumTubeExtension m w q) ∧
    TubeWeakLocality 1 (multiMomentumTubeExtension m w q) ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → ‖multiMomentumH m w q n α z‖ ≤ ∑ r : Fin m, w r) ∧
    OSTranslationInvariant (multiMomentumS m w q) ∧
    OSHermiticity trivialStarStructure (multiMomentumS m w q) ∧
    OSReflectionPositive trivialStarStructure (multiMomentumS m w q) ∧
    (OSVacuumNormalized (multiMomentumS m w q) ↔ ∑ r : Fin m, w r = 1) ∧
    OSDiagonalKernelBounded trivialStarStructure (multiMomentumS m w q) ∧
    OSContractionCondition (multiMomentumOSData hw q) :=
  ⟨multiMomentumW_forwardConeSpectrumCondition w hq,
   multiMomentumW_positivity hw q,
   multiMomentumW_pct m w q,
   multiMomentumTubeTranslationInvariant m w q,
   multiMomentumTubeWickHermiticity m w q,
   multiMomentumTubeWeakLocality_one m w q,
   fun n α _z hz => norm_multiMomentumH_le_sum hw hq n α hz,
   multiMomentumOSTranslationInvariant m w q,
   multiMomentumOSHermiticity m w q,
   multiMomentumOSReflectionPositive hw q,
   multiMomentumS_vacuumNormalized_iff m w q,
   multiMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone w hq,
   multiMomentumOSContraction_of_mem_closure_forward_light_cone hw hq⟩

theorem multiMomentum_kallenLehmann_master {m : ℕ} {w E : Fin m → ℝ}
    (hw : ∀ r : Fin m, 0 ≤ w r) (hE : ∀ r : Fin m, 0 ≤ E r) :
    (∀ (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ),
      multiMomentumH m w (fun r => euclidTimeVec (E r)) 2 α z =
        discreteKallenLehmannTube m w E z) ∧
    (∀ (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ),
      multiMomentumS m w (fun r => euclidTimeVec (E r)) 2 α x =
        discreteKallenLehmannEuclid m w E x) ∧
    ForwardConeSpectrumCondition
      (multiMomentumW m w (fun r => euclidTimeVec (E r))) ∧
    Positivity trivialStarStructure
      (multiMomentumW m w (fun r => euclidTimeVec (E r))) ∧
    OSReflectionPositive trivialStarStructure
      (multiMomentumS m w (fun r => euclidTimeVec (E r))) ∧
    OSScalarRotInvariant
      (multiMomentumS m w (fun r => euclidTimeVec (E r))) ∧
    OSSpinorRotCovariant trivialRep
      (multiMomentumS m w (fun r => euclidTimeVec (E r))) ∧
    OSDiagonalKernelBounded trivialStarStructure
      (multiMomentumS m w (fun r => euclidTimeVec (E r))) ∧
    OSContractionCondition
      (multiMomentumOSData hw (fun r => euclidTimeVec (E r))) := by
  have hq : ∀ r : Fin m, euclidTimeVec (E r) ∈ closure forward_light_cone :=
    fun r => euclidTimeVec_mem_closure_forward_light_cone (hE r)
  exact ⟨multiMomentumH_two_euclidTimeVec m w E,
   multiMomentumS_two_euclidTimeVec m w E,
   multiMomentumW_forwardConeSpectrumCondition w hq,
   multiMomentumW_positivity hw (fun r => euclidTimeVec (E r)),
   multiMomentumOSReflectionPositive hw (fun r => euclidTimeVec (E r)),
   osScalarRotInvariant_multiMomentumS_euclidTimeVec m w E,
   osSpinorRotCovariant_multiMomentumS_euclidTimeVec m w E,
   multiMomentumOSDiagonalKernelBounded_of_mem_closure_forward_light_cone w hq,
   multiMomentumOSContraction_of_mem_closure_forward_light_cone hw hq⟩

lemma fourMomentumW_odd_eq_zero (q : Fin 4 → ℝ) {n : ℕ} (hn : n % 2 = 1)
    (α : Fin n → Unit) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    fourMomentumW q n α f = 0 := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [fourMomentumW_apply, ite_eq_right hne]

lemma fourMomentumH_odd_eq_zero (q : Fin 4 → ℝ) {n : ℕ} (hn : n % 2 = 1)
    (α : Fin n → Unit) (z : Fin n → Fin 4 → ℂ) :
    fourMomentumH q n α z = 0 := by
  have hne : ¬ n % 2 = 0 := by omega
  unfold fourMomentumH
  rw [ite_eq_right hne]

lemma fourMomentumS_odd_eq_zero (q : Fin 4 → ℝ) {n : ℕ} (hn : n % 2 = 1)
    (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ) :
    fourMomentumS q n α x = 0 :=
  fourMomentumH_odd_eq_zero q hn α (wickEmbedN n x)

theorem star_fourMomentumH_eq (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    (z : Fin n → Fin 4 → ℂ) :
    star (fourMomentumH q n α z) =
      fourMomentumH q n α (fun i μ => star (z (Fin.rev i) μ)) := by
  unfold fourMomentumH
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn, ite_eq_left hn, star_vladimirov_kernel_eq]
    congr 1
    ext i μ
    rw [alternatingMomentum_rev_of_even n hn q i, Pi.neg_apply, Pi.neg_apply, neg_neg]
  · simp [hn]

theorem fourMomentumW_pct_scalar (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Unit)
    {f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ}
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => -x (Fin.rev i)) = f x) :
    fourMomentumW q n α f = fourMomentumW q n α f' := by
  have hpct := wightman_pct_scalar_of_tubeWeakLocality (fourMomentumTubeExtension q)
    (fourMomentumTubeTranslationInvariant q) (fourMomentumTubeWeakLocality_one q)
    n α f f' hf'
  have hα : α ∘ Fin.rev = α := Subsingleton.elim _ _
  simpa [hα] using hpct

noncomputable def coeffMomentumW (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) : WightmanFamily ι :=
  fun n α => C n α • fourMomentumW q n default

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumW_apply (C : ∀ n : ℕ, (Fin n → ι) → ℂ) (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    coeffMomentumW C q n α f = C n α * fourMomentumW q n default f := by
  change (C n α • fourMomentumW q n default) f = _
  rw [_root_.smul_apply, smul_eq_mul]

noncomputable def coeffMomentumH (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  C n α * fourMomentumH q n default z

omit [Fintype ι] [DecidableEq ι] in
theorem analyticAt_coeffMomentumH (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (coeffMomentumH C q n α) z :=
  analyticAt_const.mul (analyticAt_fourMomentumH q n default z)

omit [Fintype ι] [DecidableEq ι] in
theorem analyticOnNhd_coeffMomentumH (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (coeffMomentumH C q n α) s :=
  fun z _ => analyticAt_coeffMomentumH C q n α z

omit [Fintype ι] [DecidableEq ι] in
theorem analyticOn_coeffMomentumH (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (coeffMomentumH C q n α) s :=
  (analyticOnNhd_coeffMomentumH C q n α s).analyticOn

omit [Fintype ι] [DecidableEq ι] in
noncomputable def coeffMomentumTubeExtension (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) : TubeExtension (coeffMomentumW C q) where
  H := coeffMomentumH C q
  analytic n α := analyticOn_coeffMomentumH C q n α (forward_tube_n n)
  boundary n α f v hv := by
    have h_eq :
        (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
          coeffMomentumH C q n α
            (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x) =
          fun t : ℝ =>
            C n α * ∫ x : Fin n → Fin 4 → ℝ,
              fourMomentumH q n default
                (fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)) * f x := by
      ext t
      unfold coeffMomentumH
      simp_rw [mul_assoc]
      exact integral_const_mul (C n α) _
    rw [h_eq, coeffMomentumW_apply]
    exact ((fourMomentumTubeExtension q).boundary n default f v hv).const_mul (C n α)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumTubeExtension_H (C : ∀ n : ℕ, (Fin n → ι) → ℂ) (q : Fin 4 → ℝ) :
    (coeffMomentumTubeExtension C q).H = coeffMomentumH C q := rfl

noncomputable def coeffMomentumS (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) : SchwingerFamily ι :=
  schwingerFromTube (coeffMomentumTubeExtension C q)

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumS_apply (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    coeffMomentumS C q n α x = C n α * fourMomentumS q n default x := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumH_zero (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (α : Fin 0 → ι) (z : Fin 0 → Fin 4 → ℂ) :
    coeffMomentumH C q 0 α z = C 0 α := by
  simp [coeffMomentumH]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumS_zero (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (α : Fin 0 → ι) (x : Fin 0 → Fin 4 → ℝ) :
    coeffMomentumS C q 0 α x = C 0 α := by
  simp [coeffMomentumS_apply]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumH_two_euclidTimeVec (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (E : ℝ) (α : Fin 2 → ι) (z : Fin 2 → Fin 4 → ℂ) :
    coeffMomentumH C (euclidTimeVec E) 2 α z =
      C 2 α * spectralTwoPointTube E z := by
  rw [coeffMomentumH, fourMomentumH_two_euclidTimeVec]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
lemma coeffMomentumS_two_euclidTimeVec (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (E : ℝ) (α : Fin 2 → ι) (x : Fin 2 → Fin 4 → ℝ) :
    coeffMomentumS C (euclidTimeVec E) 2 α x =
      C 2 α * euclidSpectralTwoPoint E x := by
  rw [coeffMomentumS_apply, fourMomentumS_two_euclidTimeVec]

omit [Fintype ι] [DecidableEq ι] in
lemma coeffMomentumW_odd_eq_zero (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) {n : ℕ} (hn : n % 2 = 1) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    coeffMomentumW C q n α f = 0 := by
  rw [coeffMomentumW_apply, fourMomentumW_odd_eq_zero q hn default f, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma coeffMomentumH_odd_eq_zero (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) {n : ℕ} (hn : n % 2 = 1) (α : Fin n → ι)
    (z : Fin n → Fin 4 → ℂ) :
    coeffMomentumH C q n α z = 0 := by
  rw [coeffMomentumH, fourMomentumH_odd_eq_zero q hn default z, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma coeffMomentumS_odd_eq_zero (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) {n : ℕ} (hn : n % 2 = 1) (α : Fin n → ι)
    (x : Fin n → Fin 4 → ℝ) :
    coeffMomentumS C q n α x = 0 := by
  rw [coeffMomentumS_apply, fourMomentumS_odd_eq_zero q hn default x, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumTubeTranslationInvariant (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) :
    TubeTranslationInvariant (coeffMomentumTubeExtension C q) := by
  intro n α z a hz
  change coeffMomentumH C q n α (fun i => z i + a) = coeffMomentumH C q n α z
  unfold coeffMomentumH
  have h4 : fourMomentumH q n default (fun i => z i + a) =
      fourMomentumH q n default z :=
    fourMomentumTubeTranslationInvariant q n default z a hz
  rw [h4]

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumOSTranslationInvariant (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) :
    OSTranslationInvariant (coeffMomentumS C q) :=
  schwingerFromTube_translation_invariant (coeffMomentumTubeExtension C q)
    (coeffMomentumTubeTranslationInvariant C q)

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumW_translationInvariant (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    coeffMomentumW C q n α f' = coeffMomentumW C q n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant
    (coeffMomentumTubeExtension C q) (coeffMomentumTubeTranslationInvariant C q)
    n α a f f' hf'

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumS_contDiffOn (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coeffMomentumS C q n α) (orderedEuclidN n) :=
  schwingerFromTube_contDiffOn (coeffMomentumTubeExtension C q) n α

theorem coeffMomentumTubeWickHermiticity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {C : ∀ n : ℕ, (Fin n → ι) → ℂ}
    (hC : ∀ (n : ℕ) (α : Fin n → ι),
      (∑ β : Fin n → ι, (∏ i : Fin n, S.C (α i) (β i)) * C n (β ∘ Fin.rev)) =
        star (C n α))
    (q : Fin 4 → ℝ) :
    TubeWickHermiticity S (coeffMomentumTubeExtension C q) := by
  intro n α z _hz _hstar
  have h_sum : ∀ β : Fin n → ι,
      (∏ i : Fin n, S.C (α i) (β i)) *
        (coeffMomentumTubeExtension C q).H n (β ∘ Fin.rev)
          (fun i μ => star (z (Fin.rev i) μ)) =
      ((∏ i : Fin n, S.C (α i) (β i)) * C n (β ∘ Fin.rev)) *
        fourMomentumH q n default (fun i μ => star (z (Fin.rev i) μ)) := by
    intro β
    rw [coeffMomentumTubeExtension_H, coeffMomentumH, mul_assoc]
  simp_rw [h_sum, ← Finset.sum_mul, hC n α, coeffMomentumTubeExtension_H,
    coeffMomentumH, star_mul', star_fourMomentumH_eq]

theorem coeffMomentumOSHermiticity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {C : ∀ n : ℕ, (Fin n → ι) → ℂ}
    (hC : ∀ (n : ℕ) (α : Fin n → ι),
      (∑ β : Fin n → ι, (∏ i : Fin n, S.C (α i) (β i)) * C n (β ∘ Fin.rev)) =
        star (C n α))
    (q : Fin 4 → ℝ) :
    OSHermiticity S (coeffMomentumS C q) :=
  schwingerFromTube_os_hermiticity S (coeffMomentumTubeExtension C q)
    (coeffMomentumTubeWickHermiticity S hC q)

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumTubeWeakLocality {C : ∀ n : ℕ, (Fin n → ι) → ℂ} {η : ℂ}
    (hC : ∀ (n : ℕ) (α : Fin n → ι),
      C n α = η ^ (n * (n - 1) / 2) * C n (α ∘ Fin.rev))
    (q : Fin 4 → ℝ) :
    TubeWeakLocality η (coeffMomentumTubeExtension C q) := by
  intro n α z hz
  change coeffMomentumH C q n α (-(z ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * coeffMomentumH C q n (α ∘ Fin.rev) z
  unfold coeffMomentumH
  have h4 := fourMomentumTubeWeakLocality_one q n default z hz
  change fourMomentumH q n default (-(z ∘ Fin.rev)) =
    (1 : ℂ) ^ (n * (n - 1) / 2) *
      fourMomentumH q n (default ∘ Fin.rev) z at h4
  have hdef : (default : Fin n → Unit) ∘ Fin.rev = default := Subsingleton.elim _ _
  rw [one_pow, one_mul, hdef] at h4
  rw [h4, hC n α, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumOSSymmetric {C : ∀ n : ℕ, (Fin n → ι) → ℂ} {η : ℂ}
    (hC : ∀ (n : ℕ) (α : Fin n → ι),
      C n α = η ^ (n * (n - 1) / 2) * C n (α ∘ Fin.rev))
    (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    coeffMomentumS C q n α (-(x ∘ Fin.rev)) =
      η ^ (n * (n - 1) / 2) * coeffMomentumS C q n (α ∘ Fin.rev) x :=
  schwingerFromTube_weakLocality (coeffMomentumTubeExtension C q)
    (coeffMomentumTubeWeakLocality hC q) n α x hx

theorem coeffMomentumW_pct_of_sum_sigma (R : HolomorphicLorentzRep ι)
    {C : ∀ n : ℕ, (Fin n → ι) → ℂ} {η : ℂ}
    (hC_loc : ∀ (n : ℕ) (α : Fin n → ι),
      C n α = η ^ (n * (n - 1) / 2) * C n (α ∘ Fin.rev))
    (hC_pt : ∀ (n : ℕ) (α : Fin n → ι),
      (∑ β : Fin n → ι, (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) * C n β) = C n α)
    (q : Fin 4 → ℝ) :
    WightmanPCT η R (coeffMomentumW C q) := by
  intro n α f f' hf'
  rw [coeffMomentumW_apply, fourMomentumW_pct_scalar q n default hf', hC_loc n α]
  have h_sum : ∀ β : Fin n → ι,
      (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) *
        coeffMomentumW C q n (β ∘ Fin.rev) f' =
      ((∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) * C n (β ∘ Fin.rev)) *
        fourMomentumW q n default f' := by
    intro β
    rw [coeffMomentumW_apply, mul_assoc]
  simp_rw [h_sum, ← Finset.sum_mul,
    ← sum_prod_revIndex n (R.σ (-1, 1)) (C n) α, hC_pt n (α ∘ Fin.rev), mul_assoc]

theorem coeffMomentumW_pct_of_sigma_pt_eq_neg_one (R : HolomorphicLorentzRep ι)
    {C : ∀ n : ℕ, (Fin n → ι) → ℂ} {η : ℂ} {q : Fin 4 → ℝ}
    (hσ : R.σ (-1, 1) = (-1 : ℂ) • (1 : Matrix ι ι ℂ))
    (hloc : TubeWeakLocality η (coeffMomentumTubeExtension C q)) :
    WightmanPCT η R (coeffMomentumW C q) := by
  intro n α f f' hf'
  rw [sum_prod_sigma_pt_eq_of_smul_one hσ n α
    (fun β => coeffMomentumW C q n (β ∘ Fin.rev) f')]
  rcases Nat.even_or_odd n with hn | hn
  · rw [Even.neg_one_pow hn, one_mul]
    exact wightman_pct_scalar_of_tubeWeakLocality (coeffMomentumTubeExtension C q)
      (coeffMomentumTubeTranslationInvariant C q) hloc n α f f' hf'
  · have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
    rw [coeffMomentumW_odd_eq_zero C q hodd α f,
        coeffMomentumW_odd_eq_zero C q hodd (α ∘ Fin.rev) f',
        mul_zero, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem coeffMomentumW_forwardConeSpectrumCondition
    (C : ∀ n : ℕ, (Fin n → ι) → ℂ) {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (coeffMomentumW C q) := by
  intro n α f hf
  rw [coeffMomentumW_apply,
      fourMomentumW_forwardConeSpectrumCondition hq n default f hf, mul_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_coeffMomentumH_le (C : ∀ n : ℕ, (Fin n → ι) → ℂ)
    {q : Fin 4 → ℝ} (hq : q ∈ closure forward_light_cone)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖coeffMomentumH C q n α z‖ ≤ ‖C n α‖ := by
  unfold coeffMomentumH
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_fourMomentumH_le_one hq n default hz)

omit [Fintype ι] [DecidableEq ι] in
theorem osScalarRotInvariant_coeffMomentumS_euclidTimeVec
    (C : ∀ n : ℕ, (Fin n → ι) → ℂ) (E : ℝ) :
    OSScalarRotInvariant (coeffMomentumS C (euclidTimeVec E)) := by
  intro n U α x _hx
  rw [coeffMomentumS_apply, coeffMomentumS_apply,
      fourMomentumS_euclidTimeVec_euclidRotN_su2Conj E n U default x]

theorem osSpinorRotCovariant_coeffMomentumS_euclidTimeVec
    (R : HolomorphicLorentzRep ι) {C : ∀ n : ℕ, (Fin n → ι) → ℂ}
    (hC : ∀ (n : ℕ) (p : SL2C × SL2C) (α : Fin n → ι),
      (∑ β : Fin n → ι, (∏ i : Fin n, R.σ p (α i) (β i)) * C n β) = C n α)
    (E : ℝ) :
    OSSpinorRotCovariant R (coeffMomentumS C (euclidTimeVec E)) := by
  intro n U α x _hx
  have h_sum : ∀ β : Fin n → ι,
      (∏ i : Fin n, osSpinorRotMatrix R U (α i) (β i)) *
        coeffMomentumS C (euclidTimeVec E) n β x =
      ((∏ i : Fin n, R.σ (su2ToSL2C U, su2ToSL2C (su2Conj U)) (α i) (β i)) * C n β) *
        fourMomentumS (euclidTimeVec E) n default x := by
    intro β
    rw [coeffMomentumS_apply, mul_assoc]
    rfl
  simp_rw [h_sum, ← Finset.sum_mul,
    hC n (su2ToSL2C U, su2ToSL2C (su2Conj U)) α, coeffMomentumS_apply,
    fourMomentumS_euclidTimeVec_euclidRotN_su2Conj E n U default x]

lemma weylFermionConst_mul_z2FreeCoeff (n : ℕ) (α : Fin n → Fin 2) :
    weylFermionConst n α * z2FreeCoeff n = weylFermionConst n α := by
  match n with
  | 0 => simp [weylFermionConst, z2FreeCoeff_eq_ite]
  | 1 => simp [weylFermionConst]
  | 2 => simp [weylFermionConst, z2FreeCoeff_eq_ite]
  | m + 3 => simp [weylFermionConst]

lemma norm_weylEpsilon_le_one (α : Fin 2 → Fin 2) :
    ‖weylEpsilon α‖ ≤ 1 := by
  rw [finTwo_eq_vecCons α]
  generalize α 0 = a
  generalize α 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [weylEpsilon_zero_zero, weylEpsilon_zero_one,
          weylEpsilon_one_zero, weylEpsilon_one_one]

lemma norm_weylFermionConst_le_one (n : ℕ) (α : Fin n → Fin 2) :
    ‖weylFermionConst n α‖ ≤ 1 := by
  match n with
  | 0 => simp [weylFermionConst]
  | 1 => simp [weylFermionConst]
  | 2 => exact norm_weylEpsilon_le_one α
  | m + 3 => simp [weylFermionConst]

noncomputable def weylMomentumW (q : Fin 4 → ℝ) : WightmanFamily (Fin 2) :=
  coeffMomentumW weylFermionConst q

noncomputable def weylMomentumH (q : Fin 4 → ℝ) :
    ∀ n : ℕ, (Fin n → Fin 2) → (Fin n → Fin 4 → ℂ) → ℂ :=
  coeffMomentumH weylFermionConst q

noncomputable def weylMomentumTubeExtension (q : Fin 4 → ℝ) :
    TubeExtension (weylMomentumW q) :=
  coeffMomentumTubeExtension weylFermionConst q

noncomputable def weylMomentumS (q : Fin 4 → ℝ) : SchwingerFamily (Fin 2) :=
  coeffMomentumS weylFermionConst q

@[simp]
lemma weylMomentumTubeExtension_H (q : Fin 4 → ℝ) :
    (weylMomentumTubeExtension q).H = weylMomentumH q := rfl

@[simp]
lemma weylMomentumW_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 2)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    weylMomentumW q n α f = weylFermionConst n α * fourMomentumW q n default f :=
  coeffMomentumW_apply weylFermionConst q n α f

@[simp]
lemma weylMomentumH_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 2)
    (z : Fin n → Fin 4 → ℂ) :
    weylMomentumH q n α z = weylFermionConst n α * fourMomentumH q n default z := rfl

@[simp]
lemma weylMomentumS_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 2)
    (x : Fin n → Fin 4 → ℝ) :
    weylMomentumS q n α x = weylFermionConst n α * fourMomentumS q n default x := rfl

@[simp]
theorem weylMomentumW_zero_momentum : weylMomentumW 0 = weylFermionW := by
  ext n α f
  rw [weylMomentumW_apply, fourMomentumW_zero_momentum_eq]
  change weylFermionConst n α * momentW z2FreeCoeff n default f = weylFermionW n α f
  rw [momentW_apply, weylFermionW_apply, ← mul_assoc, weylFermionConst_mul_z2FreeCoeff]

@[simp]
theorem weylMomentumH_zero_momentum : weylMomentumH 0 = weylFermionH := by
  ext n α z
  change weylFermionConst n α * fourMomentumH 0 n default z = weylFermionConst n α
  rw [fourMomentumH_zero_momentum_eq, weylFermionConst_mul_z2FreeCoeff]

@[simp]
theorem weylMomentumS_zero_momentum : weylMomentumS 0 = weylFermionS := by
  ext n α x
  change weylFermionConst n α * fourMomentumS 0 n default x = weylFermionConst n α
  rw [fourMomentumS_zero_momentum_eq]
  change weylFermionConst n α * z2FreeCoeff n = weylFermionConst n α
  exact weylFermionConst_mul_z2FreeCoeff n α

@[simp]
theorem weylMomentumH_two_euclidTimeVec (E : ℝ) (α : Fin 2 → Fin 2)
    (z : Fin 2 → Fin 4 → ℂ) :
    weylMomentumH (euclidTimeVec E) 2 α z =
      weylEpsilon α * spectralTwoPointTube E z :=
  coeffMomentumH_two_euclidTimeVec weylFermionConst E α z

@[simp]
theorem weylMomentumS_two_euclidTimeVec (E : ℝ) (α : Fin 2 → Fin 2)
    (x : Fin 2 → Fin 4 → ℝ) :
    weylMomentumS (euclidTimeVec E) 2 α x =
      weylEpsilon α * euclidSpectralTwoPoint E x :=
  coeffMomentumS_two_euclidTimeVec weylFermionConst E α x

theorem weylMomentumS_two_base_ne_doubleBase {q : Fin 4 → ℝ} (hq0 : q 0 ≠ 0) :
    weylMomentumS q 2 ![0, 1] (euclidOrderedBasePoint 2) ≠
      weylMomentumS q 2 ![0, 1] euclidTwoPointDoubleBase := by
  rw [weylMomentumS_apply, weylMomentumS_apply, weylFermionConst_two,
      weylEpsilon_zero_one, one_mul, one_mul]
  exact fourMomentumS_two_base_ne_doubleBase hq0 default

theorem weylMomentumH_two_not_const {q : Fin 4 → ℝ} (hq0 : q 0 ≠ 0) :
    ∃ z₁ z₂ : Fin 2 → Fin 4 → ℂ,
      z₁ ∈ forward_tube_n 2 ∧ z₂ ∈ forward_tube_n 2 ∧
      weylMomentumH q 2 ![0, 1] z₁ ≠ weylMomentumH q 2 ![0, 1] z₂ := by
  refine ⟨wickEmbedN 2 (euclidOrderedBasePoint 2),
    wickEmbedN 2 euclidTwoPointDoubleBase,
    wickEmbedN_mem_forward_tube_n 2 (euclidOrderedBasePoint_mem_orderedEuclidN 2),
    wickEmbedN_mem_forward_tube_n 2 euclidTwoPointDoubleBase_mem_orderedEuclidN,
    weylMomentumS_two_base_ne_doubleBase hq0⟩

theorem weylMomentumTubeTranslationInvariant (q : Fin 4 → ℝ) :
    TubeTranslationInvariant (weylMomentumTubeExtension q) :=
  coeffMomentumTubeTranslationInvariant weylFermionConst q

theorem weylMomentumOSTranslationInvariant (q : Fin 4 → ℝ) :
    OSTranslationInvariant (weylMomentumS q) :=
  coeffMomentumOSTranslationInvariant weylFermionConst q

theorem weylMomentumW_translationInvariant (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 2) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    weylMomentumW q n α f' = weylMomentumW q n α f :=
  coeffMomentumW_translationInvariant weylFermionConst q n α a f f' hf'

theorem weylMomentumTubeWeakLocality (q : Fin 4 → ℝ) :
    TubeWeakLocality (-1) (weylMomentumTubeExtension q) :=
  coeffMomentumTubeWeakLocality weylFermionConst_eq_neg_one_pow_mul_rev q

theorem weylMomentumOSSymmetric (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 2) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    weylMomentumS q n α (-(x ∘ Fin.rev)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * weylMomentumS q n (α ∘ Fin.rev) x :=
  coeffMomentumOSSymmetric weylFermionConst_eq_neg_one_pow_mul_rev q n α x hx

theorem weylFermionPCT :
    WightmanPCT (-1) leftWeylRep weylFermionW :=
  wightman_pct_leftWeylRep_of_tube weylFermionTubeExtension
    weylFermionTubeTranslationInvariant weylFermionTubeCovariant
    weylFermionTubeWeakLocality

theorem weylMomentumW_pct (q : Fin 4 → ℝ) :
    WightmanPCT (-1) leftWeylRep (weylMomentumW q) :=
  coeffMomentumW_pct_of_sum_sigma leftWeylRep
    weylFermionConst_eq_neg_one_pow_mul_rev
    (fun n α => sum_leftWeylRep_mul_weylFermionConst n (-1, 1) α) q

theorem weylMomentumW_forwardConeSpectrumCondition {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (weylMomentumW q) :=
  coeffMomentumW_forwardConeSpectrumCondition weylFermionConst hq

theorem norm_weylMomentumH_le_one {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (n : ℕ) (α : Fin n → Fin 2)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖weylMomentumH q n α z‖ ≤ 1 :=
  (norm_coeffMomentumH_le weylFermionConst hq n α hz).trans
    (norm_weylFermionConst_le_one n α)

theorem osScalarRotInvariant_weylMomentumS_euclidTimeVec (E : ℝ) :
    OSScalarRotInvariant (weylMomentumS (euclidTimeVec E)) :=
  osScalarRotInvariant_coeffMomentumS_euclidTimeVec weylFermionConst E

theorem osSpinorRotCovariant_weylMomentumS_euclidTimeVec (E : ℝ) :
    OSSpinorRotCovariant leftWeylRep (weylMomentumS (euclidTimeVec E)) :=
  osSpinorRotCovariant_coeffMomentumS_euclidTimeVec leftWeylRep
    sum_leftWeylRep_mul_weylFermionConst E

theorem weylMomentum_master {E : ℝ} (hE : 0 ≤ E) :
    (∀ (α : Fin 2 → Fin 2) (z : Fin 2 → Fin 4 → ℂ),
      weylMomentumH (euclidTimeVec E) 2 α z =
        weylEpsilon α * spectralTwoPointTube E z) ∧
    (∀ (α : Fin 2 → Fin 2) (x : Fin 2 → Fin 4 → ℝ),
      weylMomentumS (euclidTimeVec E) 2 α x =
        weylEpsilon α * euclidSpectralTwoPoint E x) ∧
    TubeTranslationInvariant (weylMomentumTubeExtension (euclidTimeVec E)) ∧
    OSTranslationInvariant (weylMomentumS (euclidTimeVec E)) ∧
    TubeWeakLocality (-1) (weylMomentumTubeExtension (euclidTimeVec E)) ∧
    WightmanPCT (-1) leftWeylRep (weylMomentumW (euclidTimeVec E)) ∧
    ForwardConeSpectrumCondition (weylMomentumW (euclidTimeVec E)) ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → ‖weylMomentumH (euclidTimeVec E) n α z‖ ≤ 1) ∧
    OSScalarRotInvariant (weylMomentumS (euclidTimeVec E)) ∧
    OSSpinorRotCovariant leftWeylRep (weylMomentumS (euclidTimeVec E)) := by
  have hq : euclidTimeVec E ∈ closure forward_light_cone :=
    euclidTimeVec_mem_closure_forward_light_cone hE
  exact ⟨weylMomentumH_two_euclidTimeVec E,
    weylMomentumS_two_euclidTimeVec E,
    weylMomentumTubeTranslationInvariant (euclidTimeVec E),
    weylMomentumOSTranslationInvariant (euclidTimeVec E),
    weylMomentumTubeWeakLocality (euclidTimeVec E),
    weylMomentumW_pct (euclidTimeVec E),
    weylMomentumW_forwardConeSpectrumCondition hq,
    fun n α z hz => norm_weylMomentumH_le_one hq n α hz,
    osScalarRotInvariant_weylMomentumS_euclidTimeVec E,
    osSpinorRotCovariant_weylMomentumS_euclidTimeVec E⟩

lemma diracFermionConst_mul_z2FreeCoeff (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) :
    diracFermionConst n α * z2FreeCoeff n = diracFermionConst n α := by
  match n with
  | 0 => simp [diracFermionConst, z2FreeCoeff_eq_ite]
  | 1 => simp [diracFermionConst]
  | 2 => simp [diracFermionConst, z2FreeCoeff_eq_ite]
  | m + 3 => simp [diracFermionConst]

lemma norm_diracEpsilon_le_one (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    ‖diracEpsilon α‖ ≤ 1 := by
  unfold diracEpsilon
  rcases α 0 with i | i <;> rcases α 1 with j | j <;>
    simp only [Complex.norm_mul, Complex.norm_I, one_mul, norm_zero, zero_le_one]
  · exact norm_weylEpsilon_le_one ![i, j]
  · exact norm_weylEpsilon_le_one ![i, j]

lemma norm_diracFermionConst_le_one (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) :
    ‖diracFermionConst n α‖ ≤ 1 := by
  match n with
  | 0 => simp [diracFermionConst]
  | 1 => simp [diracFermionConst]
  | 2 => exact norm_diracEpsilon_le_one α
  | m + 3 => simp [diracFermionConst]

lemma sum_prod_diracStarStructure_C_mul_diracFermionConst
    (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) :
    (∑ β : Fin n → Fin 2 ⊕ Fin 2,
      (∏ i : Fin n, diracStarStructure.C (α i) (β i)) *
        diracFermionConst n (β ∘ Fin.rev)) =
      star (diracFermionConst n α) := by
  dsimp [diracStarStructure]
  rw [sum_prod_chiralDoubleStarStructure_C_mul leftWeylRep leftWeylRep_hasRealConj
      n α (fun β => diracFermionConst n (β ∘ Fin.rev))]
  exact (star_diracFermionConst n α).symm

noncomputable def diracMomentumW (q : Fin 4 → ℝ) : WightmanFamily (Fin 2 ⊕ Fin 2) :=
  coeffMomentumW diracFermionConst q

noncomputable def diracMomentumH (q : Fin 4 → ℝ) :
    ∀ n : ℕ, (Fin n → Fin 2 ⊕ Fin 2) → (Fin n → Fin 4 → ℂ) → ℂ :=
  coeffMomentumH diracFermionConst q

noncomputable def diracMomentumTubeExtension (q : Fin 4 → ℝ) :
    TubeExtension (diracMomentumW q) :=
  coeffMomentumTubeExtension diracFermionConst q

noncomputable def diracMomentumS (q : Fin 4 → ℝ) : SchwingerFamily (Fin 2 ⊕ Fin 2) :=
  coeffMomentumS diracFermionConst q

@[simp]
lemma diracMomentumTubeExtension_H (q : Fin 4 → ℝ) :
    (diracMomentumTubeExtension q).H = diracMomentumH q := rfl

@[simp]
lemma diracMomentumW_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    diracMomentumW q n α f = diracFermionConst n α * fourMomentumW q n default f :=
  coeffMomentumW_apply diracFermionConst q n α f

@[simp]
lemma diracMomentumH_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2)
    (z : Fin n → Fin 4 → ℂ) :
    diracMomentumH q n α z = diracFermionConst n α * fourMomentumH q n default z := rfl

@[simp]
lemma diracMomentumS_apply (q : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2)
    (x : Fin n → Fin 4 → ℝ) :
    diracMomentumS q n α x = diracFermionConst n α * fourMomentumS q n default x := rfl

@[simp]
theorem diracMomentumW_zero_momentum : diracMomentumW 0 = diracFermionW := by
  ext n α f
  rw [diracMomentumW_apply, fourMomentumW_zero_momentum_eq]
  change diracFermionConst n α * momentW z2FreeCoeff n default f = diracFermionW n α f
  rw [momentW_apply, diracFermionW_apply, ← mul_assoc, diracFermionConst_mul_z2FreeCoeff]

@[simp]
theorem diracMomentumH_zero_momentum : diracMomentumH 0 = diracFermionH := by
  ext n α z
  change diracFermionConst n α * fourMomentumH 0 n default z = diracFermionConst n α
  rw [fourMomentumH_zero_momentum_eq, diracFermionConst_mul_z2FreeCoeff]

@[simp]
theorem diracMomentumS_zero_momentum : diracMomentumS 0 = diracFermionS := by
  ext n α x
  change diracFermionConst n α * fourMomentumS 0 n default x = diracFermionConst n α
  rw [fourMomentumS_zero_momentum_eq]
  change diracFermionConst n α * z2FreeCoeff n = diracFermionConst n α
  exact diracFermionConst_mul_z2FreeCoeff n α

@[simp]
theorem diracMomentumH_two_euclidTimeVec (E : ℝ) (α : Fin 2 → Fin 2 ⊕ Fin 2)
    (z : Fin 2 → Fin 4 → ℂ) :
    diracMomentumH (euclidTimeVec E) 2 α z =
      diracEpsilon α * spectralTwoPointTube E z :=
  coeffMomentumH_two_euclidTimeVec diracFermionConst E α z

@[simp]
theorem diracMomentumS_two_euclidTimeVec (E : ℝ) (α : Fin 2 → Fin 2 ⊕ Fin 2)
    (x : Fin 2 → Fin 4 → ℝ) :
    diracMomentumS (euclidTimeVec E) 2 α x =
      diracEpsilon α * euclidSpectralTwoPoint E x :=
  coeffMomentumS_two_euclidTimeVec diracFermionConst E α x

theorem diracMomentumS_two_base_ne_doubleBase {q : Fin 4 → ℝ} (hq0 : q 0 ≠ 0) :
    diracMomentumS q 2 ![Sum.inl 0, Sum.inl 1] (euclidOrderedBasePoint 2) ≠
      diracMomentumS q 2 ![Sum.inl 0, Sum.inl 1] euclidTwoPointDoubleBase := by
  rw [diracMomentumS_apply, diracMomentumS_apply, diracFermionConst_two,
      diracEpsilon_inl_inl, weylEpsilon_zero_one, mul_one]
  intro h_eq
  exact fourMomentumS_two_base_ne_doubleBase hq0 default
    (mul_left_cancel₀ Complex.I_ne_zero h_eq)

theorem diracMomentumH_two_not_const {q : Fin 4 → ℝ} (hq0 : q 0 ≠ 0) :
    ∃ z₁ z₂ : Fin 2 → Fin 4 → ℂ,
      z₁ ∈ forward_tube_n 2 ∧ z₂ ∈ forward_tube_n 2 ∧
      diracMomentumH q 2 ![Sum.inl 0, Sum.inl 1] z₁ ≠
        diracMomentumH q 2 ![Sum.inl 0, Sum.inl 1] z₂ := by
  refine ⟨wickEmbedN 2 (euclidOrderedBasePoint 2),
    wickEmbedN 2 euclidTwoPointDoubleBase,
    wickEmbedN_mem_forward_tube_n 2 (euclidOrderedBasePoint_mem_orderedEuclidN 2),
    wickEmbedN_mem_forward_tube_n 2 euclidTwoPointDoubleBase_mem_orderedEuclidN,
    diracMomentumS_two_base_ne_doubleBase hq0⟩

theorem diracMomentumTubeTranslationInvariant (q : Fin 4 → ℝ) :
    TubeTranslationInvariant (diracMomentumTubeExtension q) :=
  coeffMomentumTubeTranslationInvariant diracFermionConst q

theorem diracMomentumOSTranslationInvariant (q : Fin 4 → ℝ) :
    OSTranslationInvariant (diracMomentumS q) :=
  coeffMomentumOSTranslationInvariant diracFermionConst q

theorem diracMomentumW_translationInvariant (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    diracMomentumW q n α f' = diracMomentumW q n α f :=
  coeffMomentumW_translationInvariant diracFermionConst q n α a f f' hf'

theorem diracMomentumTubeWickHermiticity (q : Fin 4 → ℝ) :
    TubeWickHermiticity diracStarStructure (diracMomentumTubeExtension q) :=
  coeffMomentumTubeWickHermiticity diracStarStructure
    sum_prod_diracStarStructure_C_mul_diracFermionConst q

theorem diracMomentumOSHermiticity (q : Fin 4 → ℝ) :
    OSHermiticity diracStarStructure (diracMomentumS q) :=
  coeffMomentumOSHermiticity diracStarStructure
    sum_prod_diracStarStructure_C_mul_diracFermionConst q

theorem diracMomentumTubeWeakLocality (q : Fin 4 → ℝ) :
    TubeWeakLocality (-1) (diracMomentumTubeExtension q) :=
  coeffMomentumTubeWeakLocality diracFermionConst_eq_neg_one_pow_mul_rev q

theorem diracMomentumOSSymmetric (q : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ)
    (hx : x ∈ orderedEuclidN n) :
    diracMomentumS q n α (-(x ∘ Fin.rev)) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * diracMomentumS q n (α ∘ Fin.rev) x :=
  coeffMomentumOSSymmetric diracFermionConst_eq_neg_one_pow_mul_rev q n α x hx

theorem diracMomentumW_pct (q : Fin 4 → ℝ) :
    WightmanPCT (-1) diracRep (diracMomentumW q) :=
  coeffMomentumW_pct_of_sum_sigma diracRep
    diracFermionConst_eq_neg_one_pow_mul_rev
    (fun n α => sum_diracRep_mul_diracFermionConst n (-1, 1) α) q

theorem diracMomentumW_forwardConeSpectrumCondition {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition (diracMomentumW q) :=
  coeffMomentumW_forwardConeSpectrumCondition diracFermionConst hq

theorem norm_diracMomentumH_le_one {q : Fin 4 → ℝ}
    (hq : q ∈ closure forward_light_cone) (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖diracMomentumH q n α z‖ ≤ 1 :=
  (norm_coeffMomentumH_le diracFermionConst hq n α hz).trans
    (norm_diracFermionConst_le_one n α)

theorem osScalarRotInvariant_diracMomentumS_euclidTimeVec (E : ℝ) :
    OSScalarRotInvariant (diracMomentumS (euclidTimeVec E)) :=
  osScalarRotInvariant_coeffMomentumS_euclidTimeVec diracFermionConst E

theorem osSpinorRotCovariant_diracMomentumS_euclidTimeVec (E : ℝ) :
    OSSpinorRotCovariant diracRep (diracMomentumS (euclidTimeVec E)) :=
  osSpinorRotCovariant_coeffMomentumS_euclidTimeVec diracRep
    sum_diracRep_mul_diracFermionConst E

theorem diracMomentum_master {E : ℝ} (hE : 0 ≤ E) :
    (∀ (α : Fin 2 → Fin 2 ⊕ Fin 2) (z : Fin 2 → Fin 4 → ℂ),
      diracMomentumH (euclidTimeVec E) 2 α z =
        diracEpsilon α * spectralTwoPointTube E z) ∧
    (∀ (α : Fin 2 → Fin 2 ⊕ Fin 2) (x : Fin 2 → Fin 4 → ℝ),
      diracMomentumS (euclidTimeVec E) 2 α x =
        diracEpsilon α * euclidSpectralTwoPoint E x) ∧
    TubeTranslationInvariant (diracMomentumTubeExtension (euclidTimeVec E)) ∧
    OSTranslationInvariant (diracMomentumS (euclidTimeVec E)) ∧
    TubeWickHermiticity diracStarStructure
      (diracMomentumTubeExtension (euclidTimeVec E)) ∧
    OSHermiticity diracStarStructure (diracMomentumS (euclidTimeVec E)) ∧
    TubeWeakLocality (-1) (diracMomentumTubeExtension (euclidTimeVec E)) ∧
    WightmanPCT (-1) diracRep (diracMomentumW (euclidTimeVec E)) ∧
    ForwardConeSpectrumCondition (diracMomentumW (euclidTimeVec E)) ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (z : Fin n → Fin 4 → ℂ),
      z ∈ forward_tube_n n → ‖diracMomentumH (euclidTimeVec E) n α z‖ ≤ 1) ∧
    OSScalarRotInvariant (diracMomentumS (euclidTimeVec E)) ∧
    OSSpinorRotCovariant diracRep (diracMomentumS (euclidTimeVec E)) := by
  have hq : euclidTimeVec E ∈ closure forward_light_cone :=
    euclidTimeVec_mem_closure_forward_light_cone hE
  exact ⟨diracMomentumH_two_euclidTimeVec E,
    diracMomentumS_two_euclidTimeVec E,
    diracMomentumTubeTranslationInvariant (euclidTimeVec E),
    diracMomentumOSTranslationInvariant (euclidTimeVec E),
    diracMomentumTubeWickHermiticity (euclidTimeVec E),
    diracMomentumOSHermiticity (euclidTimeVec E),
    diracMomentumTubeWeakLocality (euclidTimeVec E),
    diracMomentumW_pct (euclidTimeVec E),
    diracMomentumW_forwardConeSpectrumCondition hq,
    fun n α z hz => norm_diracMomentumH_le_one hq n α hz,
    osScalarRotInvariant_diracMomentumS_euclidTimeVec E,
    osSpinorRotCovariant_diracMomentumS_euclidTimeVec E⟩

def vectorPolarizationFactor (e : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4) : ℂ :=
  ∏ i : Fin n, (e (α i) : ℂ)

@[simp]
lemma vectorPolarizationFactor_zero (e : Fin 4 → ℝ) (α : Fin 0 → Fin 4) :
    vectorPolarizationFactor e 0 α = 1 := by
  simp [vectorPolarizationFactor]

@[simp]
lemma vectorPolarizationFactor_one (e : Fin 4 → ℝ) (α : Fin 1 → Fin 4) :
    vectorPolarizationFactor e 1 α = (e (α 0) : ℂ) := by
  simp [vectorPolarizationFactor]

@[simp]
lemma vectorPolarizationFactor_two (e : Fin 4 → ℝ) (α : Fin 2 → Fin 4) :
    vectorPolarizationFactor e 2 α = (e (α 0) : ℂ) * (e (α 1) : ℂ) := by
  simp [vectorPolarizationFactor, Fin.prod_univ_two]

@[simp]
lemma star_vectorPolarizationFactor (e : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4) :
    star (vectorPolarizationFactor e n α) = vectorPolarizationFactor e n α := by
  unfold vectorPolarizationFactor
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => by simp)

@[simp]
lemma vectorPolarizationFactor_comp_rev (e : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4) :
    vectorPolarizationFactor e n (α ∘ Fin.rev) = vectorPolarizationFactor e n α :=
  Equiv.prod_comp Fin.revPerm (fun i => (e (α i) : ℂ))

@[simp]
lemma vectorPolarizationFactor_append (e : Fin 4 → ℝ) (j k : ℕ)
    (α : Fin j → Fin 4) (α' : Fin k → Fin 4) :
    vectorPolarizationFactor e (j + k) (Fin.append α α') =
      vectorPolarizationFactor e j α * vectorPolarizationFactor e k α' := by
  unfold vectorPolarizationFactor
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl (fun i _ => ?_)
  · simp [Fin.append_left]
  · simp [Fin.append_right]

@[simp]
lemma vectorPolarizationFactor_osConcatIdx (e : Fin 4 → ℝ) (j k : ℕ)
    (α : Fin j → Fin 4) (α' : Fin k → Fin 4) :
    vectorPolarizationFactor e (j + k) (osConcatIdx j k α α') =
      vectorPolarizationFactor e j α * vectorPolarizationFactor e k α' := by
  unfold osConcatIdx
  rw [vectorPolarizationFactor_append, vectorPolarizationFactor_comp_rev]

lemma sum_prod_stdStarStructure_C_mul (n : ℕ) (α : Fin n → Fin 4)
    (F : (Fin n → Fin 4) → ℂ) :
    (∑ β : Fin n → Fin 4, (∏ i : Fin n, stdStarStructure.C (α i) (β i)) * F β) =
      F α := by
  have h_prod : ∀ β : Fin n → Fin 4,
      (∏ i : Fin n, stdStarStructure.C (α i) (β i)) =
        if α = β then 1 else 0 := by
    intro β
    change (∏ i : Fin n, (1 : Matrix (Fin 4) (Fin 4) ℂ) (α i) (β i)) =
      if α = β then 1 else 0
    by_cases h : α = β
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])
  simp_rw [h_prod, ite_mul, one_mul, zero_mul]
  simp

lemma sum_prod_stdStarStructure_C_mul_vectorPolarizationFactor
    (e : Fin 4 → ℝ) (n : ℕ) (α : Fin n → Fin 4) :
    (∑ β : Fin n → Fin 4,
      (∏ i : Fin n, stdStarStructure.C (α i) (β i)) *
        vectorPolarizationFactor e n (β ∘ Fin.rev)) =
      star (vectorPolarizationFactor e n α) := by
  rw [sum_prod_stdStarStructure_C_mul, vectorPolarizationFactor_comp_rev,
      star_vectorPolarizationFactor]

lemma vectorPolarizationFactor_eq_one_pow_mul_rev (e : Fin 4 → ℝ)
    (n : ℕ) (α : Fin n → Fin 4) :
    vectorPolarizationFactor e n α =
      (1 : ℂ) ^ (n * (n - 1) / 2) * vectorPolarizationFactor e n (α ∘ Fin.rev) := by
  rw [one_pow, one_mul, vectorPolarizationFactor_comp_rev]

lemma stdRep_sigma_pt :
    stdRep.σ (-1, 1) = (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  change spinorPT.val.val = (-1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  rw [spinorPT_val, neg_one_smul]

noncomputable def vectorMomentumW (e q : Fin 4 → ℝ) : WightmanFamily (Fin 4) :=
  coeffMomentumW (vectorPolarizationFactor e) q

noncomputable def vectorMomentumH (e q : Fin 4 → ℝ) :
    ∀ n : ℕ, (Fin n → Fin 4) → (Fin n → Fin 4 → ℂ) → ℂ :=
  coeffMomentumH (vectorPolarizationFactor e) q

noncomputable def vectorMomentumTubeExtension (e q : Fin 4 → ℝ) :
    TubeExtension (vectorMomentumW e q) :=
  coeffMomentumTubeExtension (vectorPolarizationFactor e) q

noncomputable def vectorMomentumS (e q : Fin 4 → ℝ) : SchwingerFamily (Fin 4) :=
  coeffMomentumS (vectorPolarizationFactor e) q

@[simp]
lemma vectorMomentumTubeExtension_H (e q : Fin 4 → ℝ) :
    (vectorMomentumTubeExtension e q).H = vectorMomentumH e q := rfl


end

end QFT
