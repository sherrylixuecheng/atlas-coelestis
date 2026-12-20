import QFT.OS.Reconstruction
import QFT.OS.Vacuum.OneParticleSpace

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def continuousMomentumOSData
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ) (hw_nn : ∀ a : A₀, 0 ≤ w a)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSReflectionPositiveData trivialRep trivialStarStructure where
  𝒮 := continuousMomentumS μ hw_int hq_meas hq_cone
  hermiticity := continuousMomentumOSHermiticity μ hw_int hq_meas hq_cone
  positivity := continuousMomentumOSReflectionPositive μ hw_int hw_nn hq_meas hq_cone

theorem continuousMomentumOSDiagonalKernelBounded
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSDiagonalKernelBounded trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone) := by
  intro A
  let F := continuousMomentumMeasureFamily μ hw_int hq_meas hq_cone
  refine ⟨∫ a : A₀, ‖F.ρ (A.1 + A.1) default a‖ ∂μ, fun τ hτ => ?_⟩
  rcases A with ⟨j, α, x, hx⟩
  let y : Fin j → Fin 4 → ℝ := fun i => x i + euclidTimeVec τ
  have hy : y ∈ posOrderedEuclidN j := timeShift_mem_posOrderedEuclidN j hx hτ
  have h_ord : osConcatPoint j j y y ∈ orderedEuclidN (j + j) :=
    osConcatPoint_mem_orderedEuclidN j j hy hy
  have hz : wickEmbedN (j + j) (osConcatPoint j j y y) ∈ forward_tube_n (j + j) :=
    wickEmbedN_mem_forward_tube_n (j + j) h_ord
  have h_idx : osConcatIdx j j (default : Fin j → Unit) α = default :=
    Subsingleton.elim _ _
  have h_ker : osKernel trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone)
      (osConfigTimeShift τ hτ ⟨j, (α, ⟨x, hx⟩)⟩)
      (osConfigTimeShift τ hτ ⟨j, (α, ⟨x, hx⟩)⟩) =
      F.H (j + j) default (wickEmbedN (j + j) (osConcatPoint j j y y)) := by
    change ∑ β : Fin j → Unit, (∏ i : Fin j, trivialStarStructure.C (α i) (β i)) *
        F.H (j + j) (osConcatIdx j j β α) (wickEmbedN (j + j) (osConcatPoint j j y y)) = _
    rw [Fintype.sum_unique, h_idx]
    simp [trivialStarStructure]
  exact (congrArg norm h_ker).trans_le (F.norm_H_le (j + j) default hz)

theorem continuousMomentumOSContraction
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ) (hw_nn : ∀ a : A₀, 0 ≤ w a)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    OSContractionCondition
      (continuousMomentumOSData μ hw_int hw_nn hq_meas hq_cone) :=
  osContractionCondition_of_diagonalKernelBounded
    (continuousMomentumOSData μ hw_int hw_nn hq_meas hq_cone)
    (continuousMomentumOSTranslationInvariant μ hw_int hq_meas hq_cone)
    (continuousMomentumOSDiagonalKernelBounded μ hw_int hq_meas hq_cone)

theorem continuousMomentumH_two_euclidTimeVec_eq_measureKallenLehmannTube
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {E : A₀ → ℝ} (hE_meas : Measurable E) (hE_nn : ∀ a : A₀, 0 ≤ E a)
    (α : Fin 2 → Unit) (z : Fin 2 → Fin 4 → ℂ) :
    continuousMomentumH μ hw_int
      ((Measurable.of_eval (fun μ' => by
        dsimp [euclidTimeVec]
        split_ifs
        · exact hE_meas
        · exact measurable_const)))
      (fun a => euclidTimeVec_mem_closure_forward_light_cone (hE_nn a))
      2 α z =
    measureKallenLehmannTube μ w E z := by
  rw [continuousMomentumH_eq_integral_fourMomentumH]
  unfold measureKallenLehmannTube
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [fourMomentumH_two_euclidTimeVec]

theorem continuousMomentumS_two_euclidTimeVec_eq_measureKallenLehmannEuclid
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ)
    {E : A₀ → ℝ} (hE_meas : Measurable E) (hE_nn : ∀ a : A₀, 0 ≤ E a)
    (α : Fin 2 → Unit) (x : Fin 2 → Fin 4 → ℝ) :
    continuousMomentumS μ hw_int
      ((Measurable.of_eval (fun μ' => by
        dsimp [euclidTimeVec]
        split_ifs
        · exact hE_meas
        · exact measurable_const)))
      (fun a => euclidTimeVec_mem_closure_forward_light_cone (hE_nn a))
      2 α x =
    measureKallenLehmannEuclid μ w E x := by
  rw [continuousMomentumS_apply_eq_integral_fourMomentumS]
  unfold measureKallenLehmannEuclid
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [fourMomentumS_two_euclidTimeVec]

theorem continuousMomentumW_count_eq_multiMomentumW
    (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    continuousMomentumW (Measure.count : Measure (Fin m))
      (Integrable.of_finite : Integrable w Measure.count)
      (measurable_of_finite q) hq =
    multiMomentumW m w q := by
  funext n α
  ext f
  rw [continuousMomentumW_apply_eq_integral_fourMomentumW,
      integral_fintype_count, multiMomentumW_apply]

theorem continuousMomentumH_count_eq_multiMomentumH
    (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    continuousMomentumH (Measure.count : Measure (Fin m))
      (Integrable.of_finite : Integrable w Measure.count)
      (measurable_of_finite q) hq =
    multiMomentumH m w q := by
  funext n α z
  rw [continuousMomentumH_eq_integral_fourMomentumH, integral_fintype_count]
  rfl

theorem continuousMomentumS_count_eq_multiMomentumS
    (m : ℕ) (w : Fin m → ℝ) (q : Fin m → Fin 4 → ℝ)
    (hq : ∀ r : Fin m, q r ∈ closure forward_light_cone) :
    continuousMomentumS (Measure.count : Measure (Fin m))
      (Integrable.of_finite : Integrable w Measure.count)
      (measurable_of_finite q) hq =
    multiMomentumS m w q := by
  funext n α x
  rw [continuousMomentumS_apply_eq_integral_fourMomentumS,
      integral_fintype_count, multiMomentumS_apply]

theorem continuousMomentum_master
    {A₀ : Type} [MeasurableSpace A₀] (μ : Measure A₀) [SFinite μ]
    {w : A₀ → ℝ} (hw_int : Integrable w μ) (hw_nn : ∀ a : A₀, 0 ≤ w a)
    {q : A₀ → Fin 4 → ℝ} (hq_meas : Measurable q)
    (hq_cone : ∀ a : A₀, q a ∈ closure forward_light_cone) :
    ForwardConeSpectrumCondition
      (continuousMomentumW μ hw_int hq_meas hq_cone) ∧
    Positivity trivialStarStructure
      (continuousMomentumW μ hw_int hq_meas hq_cone) ∧
    WightmanPCT 1 trivialRep
      (continuousMomentumW μ hw_int hq_meas hq_cone) ∧
    TubeTranslationInvariant
      (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone) ∧
    TubeWickHermiticity trivialStarStructure
      (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone) ∧
    TubeWeakLocality 1
      (continuousMomentumTubeExtension μ hw_int hq_meas hq_cone) ∧
    OSTranslationInvariant
      (continuousMomentumS μ hw_int hq_meas hq_cone) ∧
    OSHermiticity trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone) ∧
    OSReflectionPositive trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone) ∧
    (OSVacuumNormalized (continuousMomentumS μ hw_int hq_meas hq_cone) ↔
      ∫ a : A₀, w a ∂μ = 1) ∧
    OSDiagonalKernelBounded trivialStarStructure
      (continuousMomentumS μ hw_int hq_meas hq_cone) ∧
    OSContractionCondition
      (continuousMomentumOSData μ hw_int hw_nn hq_meas hq_cone) :=
  ⟨continuousMomentumW_forwardConeSpectrumCondition μ hw_int hq_meas hq_cone,
   continuousMomentumW_positivity μ hw_int hw_nn hq_meas hq_cone,
   continuousMomentumW_pct μ hw_int hq_meas hq_cone,
   continuousMomentumTubeTranslationInvariant μ hw_int hq_meas hq_cone,
   continuousMomentumTubeWickHermiticity μ hw_int hq_meas hq_cone,
   continuousMomentumTubeWeakLocality_one μ hw_int hq_meas hq_cone,
   continuousMomentumOSTranslationInvariant μ hw_int hq_meas hq_cone,
   continuousMomentumOSHermiticity μ hw_int hq_meas hq_cone,
   continuousMomentumOSReflectionPositive μ hw_int hw_nn hq_meas hq_cone,
   continuousMomentumS_vacuumNormalized_iff μ hw_int hq_meas hq_cone,
   continuousMomentumOSDiagonalKernelBounded μ hw_int hq_meas hq_cone,
   continuousMomentumOSContraction μ hw_int hw_nn hq_meas hq_cone⟩

theorem weakLocality_of_tubePCT (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : TubePCT η R E) :
    WeakLocality η W := by
  have hexloc := (tubePCT_iff_extendedTubeWeakLocality R W E h_cov).mp hpct
  intro n α f f' hf_tsupp hf'
  have hf'_eq : f' = schwartzRevCLM n f := by
    ext x
    have h_inv := hf' (revCLE n x)
    have h_rev_inv : (fun i => (revCLE n x) (Fin.rev i)) = x := revCLE_involutive n x
    rw [h_rev_inv] at h_inv
    exact h_inv
  rw [hf'_eq]
  have h_compact : ∀ k : ℕ,
      W n α (schwartzCutoffSeq n f k) =
        η ^ (n * (n - 1) / 2) *
          W n (α ∘ Fin.rev) (schwartzRevCLM n (schwartzCutoffSeq n f k)) := by
    intro k
    let g := schwartzCutoffSeq n f k
    have hg_supp : HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ) :=
      schwartzCutoffSeq_hasCompactSupport n f k
    have hg_tsupp : tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ jost_points_n n := by
      have h_mul : (g : (Fin n → Fin 4 → ℝ) → ℂ) =
          fun y => vladimirov_cutoff_bump_schwartz n ((((k : ℝ) + 1)⁻¹) • y) * f y := rfl
      rw [h_mul]
      exact tsupport_mul_subset_right.trans hf_tsupp
    have hg_ext : ∀ x ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n x ∈ extended_tube_n n :=
      fun x hx => coeReal_mem_extended_tube_of_mem_jost_points n (hg_tsupp hx)
    let g' := schwartzRevCLM n g
    have hg'_supp : HasCompactSupport (g' : (Fin n → Fin 4 → ℝ) → ℂ) :=
      hasCompactSupport_schwartzRevCLM n hg_supp
    have hg'_ext : ∀ y ∈ tsupport (g' : (Fin n → Fin 4 → ℝ) → ℂ),
        coeReal n y ∈ extended_tube_n n := by
      intro y hy
      have hy_rev : revCLE n y ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (revCLE n).continuous hy
      have h_rev_mem := rev_mem_extended_tube_n_of_mem n (hg_ext (revCLE n y) hy_rev)
      have h_coe : ((coeReal n (revCLE n y)) ∘ Fin.rev) = coeReal n y := by
        ext i μ
        simp [coeReal, revCLE_apply, Fin.rev_rev]
      rwa [h_coe] at h_rev_mem
    rw [W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
          R W E h_cov n α g hg_supp hg_ext,
        W_eq_integral_spinor_H_ext_of_compactSupport_subset_extended_tube
          R W E h_cov n (α ∘ Fin.rev) g' hg'_supp hg'_ext,
        ← integral_comp_rev n (fun y : Fin n → Fin 4 → ℝ =>
          spinor_H_ext R W E n (α ∘ Fin.rev) (coeReal n y) * g' y),
        ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    by_cases hx : x ∈ tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
    · have h_eq_ext := hexloc n α (coeReal n x) (hg_ext x hx)
      have h_coe_rev : (coeReal n x ∘ Fin.rev) = coeReal n (fun i => x (Fin.rev i)) := rfl
      have h_inv_x : (fun i : Fin n => x (Fin.rev (Fin.rev i))) = x := by
        ext i μ
        simp [Fin.rev_rev]
      dsimp [g', schwartzRevCLM_apply]
      rw [h_eq_ext, h_coe_rev, h_inv_x, mul_assoc]
    · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h_inv_x : (fun i : Fin n => x (Fin.rev (Fin.rev i))) = x := by
        ext i μ
        simp [Fin.rev_rev]
      dsimp [g', schwartzRevCLM_apply]
      rw [h_inv_x, hg0, mul_zero, mul_zero, mul_zero]
  have h_seq := schwartzCutoffSeq_tendsto n f
  have h_lhs : Tendsto (fun k : ℕ => W n α (schwartzCutoffSeq n f k))
      Filter.atTop (𝓝 (W n α f)) :=
    ((W n α).continuous.tendsto f).comp h_seq
  have h_rhs : Tendsto
      (fun k : ℕ => η ^ (n * (n - 1) / 2) *
        W n (α ∘ Fin.rev) (schwartzRevCLM n (schwartzCutoffSeq n f k)))
      Filter.atTop
      (𝓝 (η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) (schwartzRevCLM n f))) :=
    (((W n (α ∘ Fin.rev)).continuous.tendsto _).comp
      (((schwartzRevCLM n).continuous.tendsto f).comp h_seq)).const_mul
        (η ^ (n * (n - 1) / 2))
  have h_eq :
      (fun k : ℕ => W n α (schwartzCutoffSeq n f k)) =
      fun k : ℕ => η ^ (n * (n - 1) / 2) *
        W n (α ∘ Fin.rev) (schwartzRevCLM n (schwartzCutoffSeq n f k)) :=
    funext h_compact
  exact tendsto_nhds_unique h_lhs (h_eq ▸ h_rhs)

theorem tubePCT_iff_weakLocality (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) :
    TubePCT η R E ↔ WeakLocality η W :=
  ⟨weakLocality_of_tubePCT R W E h_cov,
   tubePCT_of_weakLocality R W E h_cov⟩

theorem spin_statistics_of_tubePCT_and_weakLocality
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η ε : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : TubePCT ε R E)
    (hloc : WeakLocality η W) (h_nondeg : ∃ β : Fin 2 → ι, W 2 β ≠ 0) :
    η = ε := by
  obtain ⟨β, hW_ne⟩ := h_nondeg
  have hH_ne : ∃ z : Fin 2 → Fin 4 → ℂ, z ∈ forward_tube_n 2 ∧ E.H 2 β z ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    apply hW_ne
    ext f
    have hv : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
    have hb := E.boundary 2 β f unit_time_vector hv
    have h_ev :
        (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
          E.H 2 β (fun i k => (x i k : ℂ) +
            Complex.I * ((t * (i : ℕ) * unit_time_vector k : ℝ) : ℂ)) * f x) =ᶠ[
              𝓝[>] (0 : ℝ)]
        fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall (fun x => ?_))
      simp only [Pi.zero_apply]
      rw [h_all_zero _ (line_mem_forward_tube 2 x unit_time_vector hv t ht), zero_mul]
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique hb ((tendsto_const_nhds (x := (0 : ℂ))).congr' h_ev.symm)
  rcases hH_ne with ⟨z, hz, hz_ne⟩
  let α : Fin 2 → ι := β ∘ Fin.rev
  have hα_rev : α ∘ Fin.rev = β := by
    ext i
    simp [α, Fin.rev_rev]
  have hw : (z ∘ Fin.rev) ∈ extended_tube_n 2 := rev_mem_extended_tube_n 2 z hz
  have hw_rev : ((z ∘ Fin.rev) ∘ Fin.rev) = z := by
    ext i k
    simp [Fin.rev_rev]
  have hex_eps := (tubePCT_iff_extendedTubeWeakLocality R W E h_cov).mp hpct 2 α
    (z ∘ Fin.rev) hw
  have hex_eta := (tubePCT_iff_extendedTubeWeakLocality R W E h_cov).mp
    (tubePCT_of_weakLocality R W E h_cov hloc) 2 α (z ∘ Fin.rev) hw
  have h_pow : (2 * (2 - 1) / 2 : ℕ) = 1 := rfl
  rw [h_pow, pow_one, hα_rev, hw_rev,
      spinor_H_ext_eq_on_forward_tube R W E h_cov 2 β hz] at hex_eps hex_eta
  exact mul_right_cancel₀ hz_ne (hex_eta.symm.trans hex_eps)

def massShellSpatialSq (p : Fin 3 → ℝ) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2

lemma massShellSpatialSq_nonneg (p : Fin 3 → ℝ) : 0 ≤ massShellSpatialSq p := by
  unfold massShellSpatialSq
  positivity

noncomputable def massShellEnergy (m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + massShellSpatialSq p)

noncomputable def massShellVec (m : ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![massShellEnergy m p, p 0, p 1, p 2]

lemma massShellEnergy_sq (m : ℝ) (p : Fin 3 → ℝ) :
    (massShellEnergy m p) ^ 2 = m ^ 2 + massShellSpatialSq p :=
  Real.sq_sqrt (add_nonneg (sq_nonneg m) (massShellSpatialSq_nonneg p))

lemma massShellEnergy_ge_mass {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    m ≤ massShellEnergy m p := by
  unfold massShellEnergy
  have h_le : m ^ 2 ≤ m ^ 2 + massShellSpatialSq p :=
    le_add_of_nonneg_right (massShellSpatialSq_nonneg p)
  calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
    _ ≤ Real.sqrt (m ^ 2 + massShellSpatialSq p) := Real.sqrt_le_sqrt h_le

lemma massShellEnergy_pos {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    0 < massShellEnergy m p :=
  hm.trans_le (massShellEnergy_ge_mass hm p)

lemma abs_coord_le_massShellEnergy {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) (j : Fin 3) :
    |p j| ≤ massShellEnergy m p := by
  have h_pos := (massShellEnergy_pos hm p).le
  have h_sq : (p j) ^ 2 ≤ (massShellEnergy m p) ^ 2 := by
    rw [massShellEnergy_sq]
    unfold massShellSpatialSq
    rcases j with ⟨_ | _ | _ | k, hk⟩
    · change (p 0) ^ 2 ≤ m ^ 2 + ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2)
      nlinarith [sq_nonneg m, sq_nonneg (p 1), sq_nonneg (p 2)]
    · change (p 1) ^ 2 ≤ m ^ 2 + ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2)
      nlinarith [sq_nonneg m, sq_nonneg (p 0), sq_nonneg (p 2)]
    · change (p 2) ^ 2 ≤ m ^ 2 + ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2)
      nlinarith [sq_nonneg m, sq_nonneg (p 0), sq_nonneg (p 1)]
    · omega
  calc |p j| = Real.sqrt ((p j) ^ 2) := (Real.sqrt_sq_eq_abs (p j)).symm
    _ ≤ Real.sqrt ((massShellEnergy m p) ^ 2) := Real.sqrt_le_sqrt h_sq
    _ = massShellEnergy m p := Real.sqrt_sq h_pos

lemma norm_le_massShellEnergy {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    ‖p‖ ≤ massShellEnergy m p :=
  (pi_norm_le_iff_of_nonneg (massShellEnergy_pos hm p).le).mpr
    (fun j => by simpa [Real.norm_eq_abs] using abs_coord_le_massShellEnergy hm p j)

lemma one_add_norm_le_scale_massShellEnergy {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    1 + ‖p‖ ≤ (1 / m + 1) * massShellEnergy m p := by
  have h1 : 1 ≤ (1 / m) * massShellEnergy m p := by
    have h_mul := mul_le_mul_of_nonneg_left (massShellEnergy_ge_mass hm p)
      (one_div_nonneg.mpr hm.le)
    rwa [one_div_mul_cancel hm.ne'] at h_mul
  linarith [norm_le_massShellEnergy hm p]

@[simp]
lemma minkowskiInner_massShellVec_self (m : ℝ) (p : Fin 3 → ℝ) :
    minkowskiInner (massShellVec m p) (massShellVec m p) = m ^ 2 := by
  rw [minkowskiInner_explicit]
  dsimp [massShellVec]
  have h_sq := massShellEnergy_sq m p
  unfold massShellSpatialSq at h_sq
  nlinarith

theorem massShellVec_mem_forward_light_cone {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    massShellVec m p ∈ forward_light_cone :=
  ⟨massShellEnergy_pos hm p, by
    rw [minkowskiInner_massShellVec_self]
    exact sq_pos_of_pos hm⟩

theorem massShellVec_mem_closure_forward_light_cone {m : ℝ} (hm : 0 < m)
    (p : Fin 3 → ℝ) :
    massShellVec m p ∈ closure forward_light_cone :=
  subset_closure (massShellVec_mem_forward_light_cone hm p)

lemma continuous_massShellEnergy (m : ℝ) : Continuous (massShellEnergy m) := by
  unfold massShellEnergy massShellSpatialSq
  refine Real.continuous_sqrt.comp (continuous_const.add ?_)
  exact (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add
    ((continuous_apply 2).pow 2)

lemma continuous_massShellVec (m : ℝ) : Continuous (massShellVec m) := by
  refine continuous_pi (fun μ => ?_)
  fin_cases μ
  · exact continuous_massShellEnergy m
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

noncomputable def massShellBoost (m : ℝ) (A : SL2C) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => ((lorentzOfSL2C A).mulVec (massShellVec m p)) j.succ

theorem lorentzOfSL2C_mulVec_massShellVec {m : ℝ} (hm : 0 < m) (A : SL2C)
    (p : Fin 3 → ℝ) :
    (lorentzOfSL2C A).mulVec (massShellVec m p) =
      massShellVec m (massShellBoost m A p) := by
  let w : Fin 4 → ℝ := (lorentzOfSL2C A).mulVec (massShellVec m p)
  have hw_cone : w ∈ forward_light_cone :=
    lorentzOfSL2C_preserves_forward_light_cone A (massShellVec_mem_forward_light_cone hm p)
  have hw_inner : minkowskiInner w w = m ^ 2 := by
    dsimp [w]
    rw [minkowskiInner_lorentz A, minkowskiInner_massShellVec_self]
  have hw0_sq : (w 0) ^ 2 = m ^ 2 + massShellSpatialSq (massShellBoost m A p) := by
    rw [minkowskiInner_explicit] at hw_inner
    unfold massShellSpatialSq massShellBoost
    change w 0 * w 0 - w 1 * w 1 - w 2 * w 2 - w 3 * w 3 = m ^ 2 at hw_inner
    dsimp [w] at hw_inner ⊢
    nlinarith
  have hw0 : w 0 = massShellEnergy m (massShellBoost m A p) := by
    calc w 0 = Real.sqrt ((w 0) ^ 2) := (Real.sqrt_sq hw_cone.1.le).symm
      _ = massShellEnergy m (massShellBoost m A p) := by
          unfold massShellEnergy
          rw [hw0_sq]
  ext μ
  fin_cases μ
  · exact hw0
  · simp [massShellVec, massShellBoost]
  · simp [massShellVec, massShellBoost]
  · simp [massShellVec, massShellBoost]

@[simp]
theorem massShellBoost_mul {m : ℝ} (hm : 0 < m) (A B : SL2C) (p : Fin 3 → ℝ) :
    massShellBoost m (A * B) p = massShellBoost m A (massShellBoost m B p) := by
  ext j
  simp only [massShellBoost, lorentzOfSL2C_mul, ← Matrix.mulVec_mulVec,
    lorentzOfSL2C_mulVec_massShellVec hm B p]

@[simp]
theorem massShellBoost_one (m : ℝ) (p : Fin 3 → ℝ) :
    massShellBoost m 1 p = p := by
  ext j
  fin_cases j <;> simp [massShellBoost, lorentzOfSL2C_one, massShellVec]

theorem massShellBoost_inv_comp {m : ℝ} (hm : 0 < m) (A : SL2C) (p : Fin 3 → ℝ) :
    massShellBoost m A⁻¹ (massShellBoost m A p) = p := by
  rw [← massShellBoost_mul hm, inv_mul_cancel, massShellBoost_one]

theorem massShellBoost_comp_inv {m : ℝ} (hm : 0 < m) (A : SL2C) (p : Fin 3 → ℝ) :
    massShellBoost m A (massShellBoost m A⁻¹ p) = p := by
  rw [← massShellBoost_mul hm, mul_inv_cancel, massShellBoost_one]

theorem massShellBoost_injOn {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Set.InjOn (massShellBoost m A) Set.univ := by
  intro p _ q _ h_eq
  have h := congrArg (massShellBoost m A⁻¹) h_eq
  rwa [massShellBoost_inv_comp hm A, massShellBoost_inv_comp hm A] at h

theorem massShellBoost_image_univ {m : ℝ} (hm : 0 < m) (A : SL2C) :
    (massShellBoost m A) '' Set.univ = Set.univ := by
  ext q
  simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
  exact ⟨massShellBoost m A⁻¹ q, massShellBoost_comp_inv hm A q⟩

noncomputable def massShellEnergyDerivCLM (m : ℝ) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (massShellEnergy m p)⁻¹ •
    (p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
      p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
      p 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)

theorem hasFDerivAt_massShellEnergy {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    HasFDerivAt (massShellEnergy m) (massShellEnergyDerivCLM m p) p := by
  let pr := fun j : Fin 3 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have h0 := ((pr 0).hasFDerivAt (x := p)).pow 2
  have h1 := ((pr 1).hasFDerivAt (x := p)).pow 2
  have h2 := ((pr 2).hasFDerivAt (x := p)).pow 2
  have h_sum : HasFDerivAt (fun q : Fin 3 → ℝ => m ^ 2 + massShellSpatialSq q) _ p :=
    (hasFDerivAt_const (m ^ 2) p).add ((h0.add h1).add h2)
  have h_ne : m ^ 2 + massShellSpatialSq p ≠ 0 := by
    have h_pos : 0 < m ^ 2 + massShellSpatialSq p :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hm) (massShellSpatialSq_nonneg p)
    exact h_pos.ne'
  refine (h_sum.sqrt h_ne).congr_fderiv ?_
  ext v
  have hω : Real.sqrt (m ^ 2 + massShellSpatialSq p) ≠ 0 := (massShellEnergy_pos hm p).ne'
  simp [massShellEnergyDerivCLM, massShellEnergy, pr]
  field_simp [hω]

noncomputable def massShellVecDerivCLM (m : ℝ) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![massShellEnergyDerivCLM m p,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2]

theorem hasFDerivAt_massShellVec {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    HasFDerivAt (massShellVec m) (massShellVecDerivCLM m p) p := by
  refine hasFDerivAt_pi.mpr ?_
  refine Fin.forall_fin_succ.mpr ⟨hasFDerivAt_massShellEnergy hm p, ?_⟩
  refine Fin.forall_fin_succ.mpr
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt, ?_⟩
  refine Fin.forall_fin_succ.mpr
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt, ?_⟩
  refine Fin.forall_fin_succ.mpr
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt,
      fun x => x.elim0⟩

noncomputable def lorentzSingleCLM (A : SL2C) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (lorentzOfSL2C A))

noncomputable def massShellSpatialProjCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi (fun j : Fin 3 =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ)

noncomputable def massShellBoostDerivCLM (m : ℝ) (A : SL2C) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  massShellSpatialProjCLM.comp ((lorentzSingleCLM A).comp (massShellVecDerivCLM m p))

theorem hasFDerivAt_massShellBoost {m : ℝ} (hm : 0 < m) (A : SL2C) (p : Fin 3 → ℝ) :
    HasFDerivAt (massShellBoost m A) (massShellBoostDerivCLM m A p) p := by
  have h_eq : massShellBoost m A =
      fun q : Fin 3 → ℝ => massShellSpatialProjCLM (lorentzSingleCLM A (massShellVec m q)) :=
    rfl
  rw [h_eq]
  exact (massShellSpatialProjCLM.comp (lorentzSingleCLM A)).hasFDerivAt.comp p
    (hasFDerivAt_massShellVec hm p)

theorem lorentzSingleCLM_comp_massShellVecDerivCLM {m : ℝ} (hm : 0 < m) (A : SL2C)
    (p : Fin 3 → ℝ) :
    (lorentzSingleCLM A).comp (massShellVecDerivCLM m p) =
      (massShellVecDerivCLM m (massShellBoost m A p)).comp
        (massShellBoostDerivCLM m A p) := by
  have h_lhs : HasFDerivAt
      (fun q : Fin 3 → ℝ => lorentzSingleCLM A (massShellVec m q))
      ((lorentzSingleCLM A).comp (massShellVecDerivCLM m p)) p :=
    (lorentzSingleCLM A).hasFDerivAt.comp p (hasFDerivAt_massShellVec hm p)
  have h_rhs : HasFDerivAt
      (fun q : Fin 3 → ℝ => massShellVec m (massShellBoost m A q))
      ((massShellVecDerivCLM m (massShellBoost m A p)).comp
        (massShellBoostDerivCLM m A p)) p :=
    (hasFDerivAt_massShellVec hm (massShellBoost m A p)).comp p
      (hasFDerivAt_massShellBoost hm A p)
  have h_fn : (fun q : Fin 3 → ℝ => lorentzSingleCLM A (massShellVec m q)) =
      fun q : Fin 3 → ℝ => massShellVec m (massShellBoost m A q) := by
    ext q μ
    exact congr_fun (lorentzOfSL2C_mulVec_massShellVec hm A q) μ
  rw [h_fn] at h_lhs
  exact h_lhs.unique h_rhs

noncomputable def massShellFrame (m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun (μ ν : Fin 4) =>
    Fin.cases (massShellVec m p μ)
      (fun k => massShellVecDerivCLM m p (Pi.single k 1) μ) ν)

theorem det_massShellFrame {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    (massShellFrame m p).det = m ^ 2 / massShellEnergy m p := by
  have he0 : massShellEnergy m p ≠ 0 := (massShellEnergy_pos hm p).ne'
  have h_sq := massShellEnergy_sq m p
  unfold massShellSpatialSq at h_sq
  let e0 := massShellEnergy m p
  have hF : massShellFrame m p =
      !![e0, e0⁻¹ * p 0, e0⁻¹ * p 1, e0⁻¹ * p 2;
         p 0, 1, 0, 0;
         p 1, 0, 1, 0;
         p 2, 0, 0, 1] := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · revert i
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr
        ⟨?_, Fin.forall_fin_succ.mpr
          ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun x => x.elim0⟩⟩⟩⟩ <;>
        simp [e0, massShellFrame, massShellVec]
    · simp only [massShellFrame, Matrix.of_apply, Fin.cases_succ]
      revert i k
      refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr
        ⟨?_, Fin.forall_fin_succ.mpr
          ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun x => x.elim0⟩⟩⟩⟩ <;>
        refine Fin.forall_fin_succ.mpr ⟨?_, Fin.forall_fin_succ.mpr
          ⟨?_, Fin.forall_fin_succ.mpr ⟨?_, fun y => y.elim0⟩⟩⟩ <;>
        simp [e0, massShellVecDerivCLM, massShellEnergyDerivCLM]
  rw [hF, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  dsimp [e0]
  field_simp [he0]
  linarith

def massShellBoostBlock (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (fun (μ ν : Fin 4) =>
    Fin.cases
      (Fin.cases 1 (fun _ => 0) ν)
      (fun i => Fin.cases 0 (fun j => J i j) ν)
      μ)

theorem det_massShellBoostBlock (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (massShellBoostBlock J).det = J.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h_sub : (massShellBoostBlock J).submatrix Fin.succ (Fin.succAbove 0) = J := by
    ext i j
    simp [massShellBoostBlock]
  have h00 : massShellBoostBlock J 0 0 = 1 := rfl
  have h01 : massShellBoostBlock J 0 1 = 0 := rfl
  have h02 : massShellBoostBlock J 0 2 = 0 := rfl
  have h03 : massShellBoostBlock J 0 3 = 0 := rfl
  rw [h00, h01, h02, h03, h_sub]
  simp

theorem lorentzOfSL2C_mul_massShellFrame {m : ℝ} (hm : 0 < m) (A : SL2C)
    (p : Fin 3 → ℝ) :
    lorentzOfSL2C A * massShellFrame m p =
      massShellFrame m (massShellBoost m A p) *
        massShellBoostBlock
          (LinearMap.toMatrix' (massShellBoostDerivCLM m A p).toLinearMap) := by
  let L' := massShellBoostDerivCLM m A p
  have h_chain := lorentzSingleCLM_comp_massShellVecDerivCLM hm A p
  ext μ ν
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fin.cases ?_ (fun k => ?_) ν
  · have h_lhs :
        (∑ ρ : Fin 4, lorentzOfSL2C A μ ρ * massShellFrame m p ρ 0) =
          ((lorentzOfSL2C A).mulVec (massShellVec m p)) μ := rfl
    rw [h_lhs, lorentzOfSL2C_mulVec_massShellVec hm A p, Fin.sum_univ_succ]
    simp [massShellFrame, massShellBoostBlock]
  · have h_lhs :
        (∑ ρ : Fin 4, lorentzOfSL2C A μ ρ * massShellFrame m p ρ k.succ) =
          ((lorentzSingleCLM A).comp (massShellVecDerivCLM m p))
            (Pi.single k 1) μ := rfl
    rw [h_lhs, h_chain]
    change (massShellVecDerivCLM m (massShellBoost m A p)) (L' (Pi.single k 1)) μ = _
    have h_vec_expand : L' (Pi.single k 1) =
        ∑ r : Fin 3, (L' (Pi.single k 1) r) • Pi.single r (1 : ℝ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h_vec_expand, map_sum, Finset.sum_apply]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [massShellFrame, massShellBoostBlock, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, ContinuousLinearMap.map_smul,
      Pi.smul_apply, smul_eq_mul, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe]
    exact Finset.sum_congr rfl (fun (i : Fin 3) _ => mul_comm _ _)

theorem det_massShellBoostDerivCLM {m : ℝ} (hm : 0 < m) (A : SL2C) (p : Fin 3 → ℝ) :
    (massShellBoostDerivCLM m A p).det =
      massShellEnergy m (massShellBoost m A p) / massShellEnergy m p := by
  let L' := massShellBoostDerivCLM m A p
  let J := LinearMap.toMatrix' L'.toLinearMap
  have h_mat := congrArg Matrix.det (lorentzOfSL2C_mul_massShellFrame hm A p)
  rw [Matrix.det_mul, Matrix.det_mul, lorentzOfSL2C_det_one A, one_mul,
      det_massShellFrame hm p, det_massShellFrame hm (massShellBoost m A p),
      det_massShellBoostBlock] at h_mat
  have h_clm_det : L'.det = J.det :=
    (LinearMap.det_toMatrix' L'.toLinearMap).symm
  rw [h_clm_det]
  have hm2 : m ^ 2 ≠ 0 := (sq_pos_of_pos hm).ne'
  have hω1 : massShellEnergy m p ≠ 0 := (massShellEnergy_pos hm p).ne'
  have hω2 : massShellEnergy m (massShellBoost m A p) ≠ 0 :=
    (massShellEnergy_pos hm (massShellBoost m A p)).ne'
  have h_eq : m ^ 2 * massShellEnergy m (massShellBoost m A p) =
      m ^ 2 * (massShellEnergy m p * J.det) := by
    dsimp only [J, L'] at h_mat ⊢
    field_simp [hω1, hω2] at h_mat
    nlinarith
  have h_eq2 : massShellEnergy m (massShellBoost m A p) = massShellEnergy m p * J.det :=
    mul_left_cancel₀ hm2 h_eq
  rw [h_eq2, mul_div_cancel_left₀ _ hω1]

theorem abs_det_massShellBoostDerivCLM {m : ℝ} (hm : 0 < m) (A : SL2C)
    (p : Fin 3 → ℝ) :
    |(massShellBoostDerivCLM m A p).det| =
      massShellEnergy m (massShellBoost m A p) / massShellEnergy m p := by
  rw [det_massShellBoostDerivCLM hm A p]
  exact abs_of_pos (div_pos (massShellEnergy_pos hm _) (massShellEnergy_pos hm _))

theorem integral_massShell_lorentzOfSL2C_eq {m : ℝ} (hm : 0 < m) (A : SL2C)
    (F : (Fin 4 → ℝ) → ℂ) :
    (∫ p : Fin 3 → ℝ,
      ((2 * massShellEnergy m p)⁻¹ : ℂ) *
        F ((lorentzOfSL2C A).mulVec (massShellVec m p))) =
    ∫ p : Fin 3 → ℝ,
      ((2 * massShellEnergy m p)⁻¹ : ℂ) * F (massShellVec m p) := by
  let g : (Fin 3 → ℝ) → ℂ := fun q =>
    ((2 * massShellEnergy m q)⁻¹ : ℂ) * F (massShellVec m q)
  have h_jac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) MeasurableSet.univ
    (fun p _ => (hasFDerivAt_massShellBoost hm A p).hasFDerivWithinAt)
    (massShellBoost_injOn hm A) g
  rw [massShellBoost_image_univ hm A, Measure.restrict_univ] at h_jac
  rw [h_jac]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only [g]
  rw [abs_det_massShellBoostDerivCLM hm A p, Complex.real_smul,
      ← lorentzOfSL2C_mulVec_massShellVec hm A p]
  have hω1 : (massShellEnergy m p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm p).ne'
  have hω2 : (massShellEnergy m (massShellBoost m A p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm (massShellBoost m A p)).ne'
  push_cast
  field_simp [hω1, hω2]

theorem integrable_massShellDecay :
    Integrable (fun p : Fin 3 → ℝ => ((1 + ‖p‖) ^ 4)⁻¹) volume := by
  have h := integrable_one_add_norm (E := Fin 3 → ℝ) (μ := volume) (r := 4) (by simp; norm_num)
  refine h.congr (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only
  have hp : 0 < 1 + ‖p‖ := by positivity
  rw [Real.rpow_neg hp.le]
  norm_cast

theorem integrable_exp_neg_massShellEnergy {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    Integrable (fun p : Fin 3 → ℝ => Real.exp (-(c * massShellEnergy m p))) volume := by
  let K : ℝ := (1 / m + 1) / c
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h_meas : Measurable (fun p : Fin 3 → ℝ => Real.exp (-(c * massShellEnergy m p))) :=
    Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_const.mul (continuous_massShellEnergy m).measurable))
  refine Integrable.mono' (integrable_massShellDecay.const_mul (24 * K ^ 4))
    h_meas.aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
  have hω_pos : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have hcω_nn : 0 ≤ c * massShellEnergy m p := mul_nonneg hc.le hω_pos.le
  have h_lin : 1 + ‖p‖ ≤ K * (c * massShellEnergy m p) := by
    have h1 := one_add_norm_le_scale_massShellEnergy hm p
    have hK_eq : K * (c * massShellEnergy m p) = (1 / m + 1) * massShellEnergy m p := by
      dsimp [K]
      field_simp [hc.ne']
    linarith
  have h_pow : (1 + ‖p‖) ^ 4 ≤ K ^ 4 * (c * massShellEnergy m p) ^ 4 := by
    calc (1 + ‖p‖) ^ 4
        ≤ (K * (c * massShellEnergy m p)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h_lin 4
      _ = K ^ 4 * (c * massShellEnergy m p) ^ 4 := mul_pow _ _ 4
  have h_exp_fac :
      (c * massShellEnergy m p) ^ 4 / (24 : ℝ) ≤ Real.exp (c * massShellEnergy m p) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c * massShellEnergy m p) hcω_nn 4
  have h_prod :
      (1 + ‖p‖) ^ 4 * Real.exp (-(c * massShellEnergy m p)) ≤ 24 * K ^ 4 := by
    calc (1 + ‖p‖) ^ 4 * Real.exp (-(c * massShellEnergy m p))
        ≤ (K ^ 4 * (c * massShellEnergy m p) ^ 4) *
            Real.exp (-(c * massShellEnergy m p)) :=
          mul_le_mul_of_nonneg_right h_pow (Real.exp_pos _).le
      _ = (24 * K ^ 4) * (((c * massShellEnergy m p) ^ 4 / 24) *
            Real.exp (-(c * massShellEnergy m p))) := by ring
      _ ≤ (24 * K ^ 4) *
            (Real.exp (c * massShellEnergy m p) * Real.exp (-(c * massShellEnergy m p))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h_exp_fac (Real.exp_pos _).le) (by positivity)
      _ = 24 * K ^ 4 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h_pos4 : 0 < (1 + ‖p‖) ^ 4 := by positivity
  exact (le_mul_inv_iff₀' h_pos4).mpr h_prod

lemma one_add_norm_le_momentumToEuclid_massShell (m : ℝ) (p : Fin 3 → ℝ) :
    1 + ‖p‖ ≤
      (2 * Real.pi) *
        (1 + ‖momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))‖) := by
  let u := momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hp_norm : ‖p‖ ≤ (2 * Real.pi) * ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hpi.le (norm_nonneg u))).mpr (fun j => ?_)
    have hu_coord : u (0, j.succ) = (2 * Real.pi)⁻¹ * p j := by
      dsimp [u, momentumToEuclidCLMN, posScaledMomentumCLMN, posScaledMomentumN,
        piSpaceEquiv, finCurryEquiv, finEuclidEquiv, twoPointMomentum, massShellVec]
      fin_cases j <;> simp
    have hpj : p j = (2 * Real.pi) * u (0, j.succ) := by
      rw [hu_coord]
      field_simp [hpi.ne']
    calc ‖p j‖ = ‖(2 * Real.pi) * u (0, j.succ)‖ := by rw [hpj]
      _ = (2 * Real.pi) * ‖u (0, j.succ)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hpi.le]
      _ ≤ (2 * Real.pi) * ‖u‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (0, j.succ)) hpi.le
  have hpi1 : 1 ≤ 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  linarith

theorem norm_schwartz_momentumToEuclid_massShell_le (m : ℝ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) (p : Fin 3 → ℝ) :
    ‖g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))‖ ≤
      ((4 * Real.pi) ^ 4 *
        ((Finset.Iic (4, 0)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) g)) *
        ((1 + ‖p‖) ^ 4)⁻¹ := by
  let u := momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))
  let S : ℝ := (Finset.Iic (4, 0)).sup
    (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) g
  have h_sch : (1 + ‖u‖) ^ 4 * ‖g u‖ ≤ 2 ^ 4 * S := by
    have h0 := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℂ) (m := (4, 0)) (k := 4) (n := 0) le_rfl le_rfl g u
    have h_fam :
        (fun m : ℕ × ℕ =>
          SchwartzMap.seminorm (E := EuclideanSpace ℝ (Fin 2 × Fin 4)) (F := ℂ) ℂ m.1 m.2) =
        schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ := rfl
    simpa [norm_iteratedFDeriv_zero, h_fam, S] using h0
  have h_p : (1 + ‖p‖) ^ 4 ≤ (2 * Real.pi) ^ 4 * (1 + ‖u‖) ^ 4 := by
    calc (1 + ‖p‖) ^ 4
        ≤ ((2 * Real.pi) * (1 + ‖u‖)) ^ 4 :=
          pow_le_pow_left₀ (by positivity)
            (one_add_norm_le_momentumToEuclid_massShell m p) 4
      _ = (2 * Real.pi) ^ 4 * (1 + ‖u‖) ^ 4 := mul_pow _ _ 4
  have h_prod : (1 + ‖p‖) ^ 4 * ‖g u‖ ≤ (4 * Real.pi) ^ 4 * S := by
    calc (1 + ‖p‖) ^ 4 * ‖g u‖
        ≤ ((2 * Real.pi) ^ 4 * (1 + ‖u‖) ^ 4) * ‖g u‖ :=
          mul_le_mul_of_nonneg_right h_p (norm_nonneg _)
      _ = (2 * Real.pi) ^ 4 * ((1 + ‖u‖) ^ 4 * ‖g u‖) := by ring
      _ ≤ (2 * Real.pi) ^ 4 * (2 ^ 4 * S) :=
          mul_le_mul_of_nonneg_left h_sch (by positivity)
      _ = (4 * Real.pi) ^ 4 * S := by ring
  have h_pos4 : 0 < (1 + ‖p‖) ^ 4 := by positivity
  exact (le_mul_inv_iff₀' h_pos4).mpr h_prod

noncomputable def massShellWeight {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (α : Fin 2 → κ) (p : Fin 3 → ℝ) : ℂ :=
  ((2 * massShellEnergy m p)⁻¹ : ℂ) * C α (massShellVec m p)

def MassShellCoeffData {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) : Prop :=
  (∀ α : Fin 2 → κ, Measurable (fun p : Fin 3 → ℝ => C α (massShellVec m p))) ∧
  (∀ α : Fin 2 → κ, ∃ B : ℝ, 0 ≤ B ∧ ∀ p : Fin 3 → ℝ, ‖massShellWeight m C α p‖ ≤ B)

lemma measurable_massShellWeight {κ : Type*} {m : ℝ}
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) (α : Fin 2 → κ) :
    Measurable (massShellWeight m C α) := by
  unfold massShellWeight
  have h_inv : Measurable (fun p : Fin 3 → ℝ => ((2 * massShellEnergy m p)⁻¹ : ℂ)) :=
    (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (continuous_massShellEnergy m).measurable)).inv
  exact h_inv.mul (hC.1 α)

theorem integrable_massShellWeight_mul_schwartz {κ : Type*} {m : ℝ}
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) (α : Fin 2 → κ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) :
    Integrable (fun p : Fin 3 → ℝ =>
      massShellWeight m C α p *
        g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))) volume := by
  rcases hC.2 α with ⟨B, hB_nn, hB⟩
  let Kg : ℝ := (4 * Real.pi) ^ 4 *
    ((Finset.Iic (4, 0)).sup
      (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) g)
  have h_meas_two : Measurable (fun p : Fin 3 → ℝ => twoPointMomentum (massShellVec m p)) := by
    refine Measurable.of_eval (fun i => ?_)
    fin_cases i
    · exact (continuous_massShellVec m).measurable
    · exact (continuous_massShellVec m).measurable.neg
  have h_meas_g : Measurable (fun p : Fin 3 → ℝ =>
      g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))) :=
    (g.continuous.comp (momentumToEuclidCLMN 2).continuous).measurable.comp h_meas_two
  refine Integrable.mono' (integrable_massShellDecay.const_mul (B * Kg))
    ((measurable_massShellWeight hC α).mul h_meas_g).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => ?_))
  rw [norm_mul]
  calc ‖massShellWeight m C α p‖ *
        ‖g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))‖
      ≤ B * (Kg * ((1 + ‖p‖) ^ 4)⁻¹) :=
        mul_le_mul (hB p) (norm_schwartz_momentumToEuclid_massShell_le m g p)
          (norm_nonneg _) hB_nn
    _ = (B * Kg) * ((1 + ‖p‖) ^ 4)⁻¹ := by ring

noncomputable def massShellEuclidCLM {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) (α : Fin 2 → κ) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun g => ∫ p : Fin 3 → ℝ,
      massShellWeight m C α p *
        g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))))
    (fun g₁ g₂ => by
      have h_add :
          (fun p : Fin 3 → ℝ =>
            massShellWeight m C α p *
              (g₁ + g₂) (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))) =
          fun p : Fin 3 → ℝ =>
            massShellWeight m C α p *
              g₁ (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))) +
            massShellWeight m C α p *
              g₂ (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))) := by
        ext p
        simp [mul_add]
      rw [h_add]
      exact integral_add (integrable_massShellWeight_mul_schwartz hC α g₁)
        (integrable_massShellWeight_mul_schwartz hC α g₂))
    (fun c g => by
      have h_smul :
          (fun p : Fin 3 → ℝ =>
            massShellWeight m C α p *
              (c • g) (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))) =
          fun p : Fin 3 → ℝ =>
            c * (massShellWeight m C α p *
              g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))) := by
        ext p
        simp [smul_eq_mul, mul_left_comm]
      rw [h_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul])
    (by
      let B : ℝ := Classical.choose (hC.2 α)
      have hB_spec := Classical.choose_spec (hC.2 α)
      have hB_nn : 0 ≤ B := hB_spec.1
      have hB : ∀ p : Fin 3 → ℝ, ‖massShellWeight m C α p‖ ≤ B := hB_spec.2
      let I_dec : ℝ := ∫ p : Fin 3 → ℝ, ((1 + ‖p‖) ^ 4)⁻¹
      have hI_nn : 0 ≤ I_dec := integral_nonneg (fun p => by positivity)
      refine ⟨Finset.Iic (4, 0), B * (4 * Real.pi) ^ 4 * I_dec, by positivity, fun g => ?_⟩
      let S : ℝ := (Finset.Iic (4, 0)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) g
      calc ‖∫ p : Fin 3 → ℝ, massShellWeight m C α p *
              g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))‖
          ≤ ∫ p : Fin 3 → ℝ,
              ‖massShellWeight m C α p *
                g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p : Fin 3 → ℝ,
              (B * ((4 * Real.pi) ^ 4 * S)) * ((1 + ‖p‖) ^ 4)⁻¹ := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
              (integrable_massShellDecay.const_mul (B * ((4 * Real.pi) ^ 4 * S)))
              (Filter.Eventually.of_forall (fun p => ?_))
            dsimp only
            rw [norm_mul]
            calc ‖massShellWeight m C α p‖ *
                  ‖g (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p)))‖
                ≤ B * (((4 * Real.pi) ^ 4 * S) * ((1 + ‖p‖) ^ 4)⁻¹) :=
                  mul_le_mul (hB p) (norm_schwartz_momentumToEuclid_massShell_le m g p)
                    (norm_nonneg _) hB_nn
              _ = (B * ((4 * Real.pi) ^ 4 * S)) * ((1 + ‖p‖) ^ 4)⁻¹ := by ring
        _ = (B * (4 * Real.pi) ^ 4 * I_dec) * S := by
            rw [integral_const_mul]
            dsimp [I_dec]
            ring)

noncomputable def massShellTwoPointW {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) :
    WightmanFamily κ
  | 0, α => vacW 0 α
  | 2, α =>
      PointwiseConvergenceCLM.precomp ℂ (minkowskiFourierSchwartzCLM 2)
        (ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
          (massShellEuclidCLM m C hC α))
  | 1, _ => 0
  | _ + 3, _ => 0

@[simp]
theorem massShellTwoPointW_zero_apply {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C)
    (α : Fin 0 → κ) (f : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) :
    massShellTwoPointW m C hC 0 α f = f 0 := rfl

@[simp]
theorem massShellTwoPointW_one_apply {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C)
    (α : Fin 1 → κ) (f : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    massShellTwoPointW m C hC 1 α f = 0 := rfl

@[simp]
theorem massShellTwoPointW_add_three_apply {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C)
    (k : ℕ) (α : Fin (k + 3) → κ) (f : SchwartzMap (Fin (k + 3) → Fin 4 → ℝ) ℂ) :
    massShellTwoPointW m C hC (k + 3) α f = 0 := rfl

@[simp]
theorem massShellTwoPointW_two_apply {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C)
    (α : Fin 2 → κ) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    massShellTwoPointW m C hC 2 α f =
      ∫ p : Fin 3 → ℝ, massShellWeight m C α p *
        minkowskiFourier f (twoPointMomentum (massShellVec m p)) := by
  change ∫ p : Fin 3 → ℝ, massShellWeight m C α p *
    (minkowskiFourierSchwartzCLM 2 f)
      (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))) = _
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only
  rw [← minkowskiFourier_eq_minkowskiFourierSchwartzCLM 2 f
    (twoPointMomentum (massShellVec m p))]

theorem integrable_massShellWeight_mul_minkowskiFourier {κ : Type*} {m : ℝ}
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) (α : Fin 2 → κ)
    (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ) :
    Integrable (fun p : Fin 3 → ℝ =>
      massShellWeight m C α p *
        minkowskiFourier f (twoPointMomentum (massShellVec m p))) volume := by
  have h_eq :
      (fun p : Fin 3 → ℝ =>
        massShellWeight m C α p *
          minkowskiFourier f (twoPointMomentum (massShellVec m p))) =
      fun p : Fin 3 → ℝ =>
        massShellWeight m C α p *
          (minkowskiFourierSchwartzCLM 2 f)
            (momentumToEuclidCLMN 2 (twoPointMomentum (massShellVec m p))) := by
    ext p
    rw [minkowskiFourier_eq_minkowskiFourierSchwartzCLM 2 f]
  rw [h_eq]
  exact integrable_massShellWeight_mul_schwartz hC α (minkowskiFourierSchwartzCLM 2 f)

noncomputable def massShellTwoPointH {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) :
    ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ
  | 0, _, _ => 1
  | 2, α, z =>
      ∫ p : Fin 3 → ℝ, massShellWeight m C α p *
        vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))
  | 1, _, _ => 0
  | _ + 3, _, _ => 0

@[simp]
lemma massShellTwoPointH_zero {κ : Type*} (m : ℝ) (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ)
    (α : Fin 0 → κ) (z : Fin 0 → Fin 4 → ℂ) :
    massShellTwoPointH m C 0 α z = 1 := rfl

@[simp]
lemma massShellTwoPointH_one {κ : Type*} (m : ℝ) (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ)
    (α : Fin 1 → κ) (z : Fin 1 → Fin 4 → ℂ) :
    massShellTwoPointH m C 1 α z = 0 := rfl

@[simp]
lemma massShellTwoPointH_add_three {κ : Type*} (m : ℝ)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (k : ℕ)
    (α : Fin (k + 3) → κ) (z : Fin (k + 3) → Fin 4 → ℂ) :
    massShellTwoPointH m C (k + 3) α z = 0 := rfl

@[simp]
lemma massShellTwoPointH_two {κ : Type*} (m : ℝ) (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ)
    (α : Fin 2 → κ) (z : Fin 2 → Fin 4 → ℂ) :
    massShellTwoPointH m C 2 α z =
      ∫ p : Fin 3 → ℝ, massShellWeight m C α p *
        vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p)) := rfl

noncomputable def zTwoShift (ε : ℝ) : Fin 2 → Fin 4 → ℂ :=
  fun i μ => if i = 1 ∧ μ = 0 then Complex.I * (ε : ℂ) else 0

lemma exp_mul_vladimirov_kernel_sub_zTwoShift (ε : ℝ) (q : Fin 4 → ℝ)
    (z : Fin 2 → Fin 4 → ℂ) :
    ((Real.exp (-(ε * q 0)) : ℝ) : ℂ) *
        vladimirov_kernel 2 (z - zTwoShift ε) (twoPointMomentum q) =
      vladimirov_kernel 2 z (twoPointMomentum q) := by
  unfold vladimirov_kernel
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, twoPointMomentum_zero, twoPointMomentum_one, Pi.sub_apply,
    Pi.neg_apply, Complex.ofReal_neg, zTwoShift, Fin.zero_ne_one, false_and, ↓reduceIte,
    sub_zero, true_and, Fin.reduceEq, minkowskiInnerC]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

noncomputable def dampedTwoPointMeasureFamily (m : ℝ) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) (w : (Fin 3 → ℝ) → ℂ) (hw_meas : Measurable w)
    (B : ℝ) (_hB_nn : 0 ≤ B) (hw_bound : ∀ p : Fin 3 → ℝ, ‖w p‖ ≤ B) :
    ForwardConeSpectralMeasureFamily Unit where
  A _ := Fin 3 → ℝ
  instMeas _ := inferInstance
  μ _ := volume
  instSFinite _ := inferInstance
  ρ
    | 2, _, p => w p * ((Real.exp (-(ε * massShellEnergy m p)) : ℝ) : ℂ)
    | 0, _, _ => 0
    | 1, _, _ => 0
    | _ + 3, _, _ => 0
  integrable_ρ
    | 2, _ => by
        have h_meas_exp : Measurable
            (fun p : Fin 3 → ℝ => ((Real.exp (-(ε * massShellEnergy m p)) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp
              (measurable_neg.comp
                (measurable_const.mul (continuous_massShellEnergy m).measurable)))
        refine Integrable.mono'
          ((integrable_exp_neg_massShellEnergy hm hε).const_mul B)
          (hw_meas.mul h_meas_exp).aestronglyMeasurable
          (Filter.Eventually.of_forall (fun p => ?_))
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hw_bound p) (Real.exp_pos _).le
    | 0, _ => integrable_zero _ _ _
    | 1, _ => integrable_zero _ _ _
    | _ + 3, _ => integrable_zero _ _ _
  p
    | 2, _, q => twoPointMomentum (massShellVec m q)
    | 0, _, _ => 0
    | 1, _, _ => 0
    | _ + 3, _, _ => 0
  measurable_p
    | 2, _ => by
        refine Measurable.of_eval (fun i => ?_)
        fin_cases i
        · exact (continuous_massShellVec m).measurable
        · exact (continuous_massShellVec m).measurable.neg
    | 0, _ => measurable_const
    | 1, _ => measurable_const
    | _ + 3, _ => measurable_const
  mem_forwardCone
    | 2, _, q =>
        twoPointMomentum_mem_forwardConeSpectralRegion
          (massShellVec_mem_closure_forward_light_cone hm q)
    | 0, _, _ => zero_mem_forwardConeSpectralRegion 0
    | 1, _, _ => zero_mem_forwardConeSpectralRegion 1
    | k + 3, _, _ => zero_mem_forwardConeSpectralRegion (k + 3)

theorem analyticOn_massShellTwoPointH {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (n : ℕ) (α : Fin n → κ) :
    AnalyticOn ℂ (massShellTwoPointH m C n α) (forward_tube_n n) := by
  match n with
  | 0 => exact analyticOn_const
  | 1 => exact analyticOn_const
  | k + 3 => exact analyticOn_const
  | 2 =>
      rw [(forward_tube_n_isOpen 2).analyticOn_iff_analyticOnNhd]
      intro z₀ hz₀
      have h_cont_shift : Continuous (fun ε : ℝ => z₀ - zTwoShift ε) := by
        refine continuous_const.sub (continuous_pi (fun i => continuous_pi (fun μ => ?_)))
        dsimp [zTwoShift]
        split_ifs
        · exact continuous_const.mul Complex.continuous_ofReal
        · exact continuous_const
      have h_open_eps : IsOpen ((fun ε : ℝ => z₀ - zTwoShift ε) ⁻¹' forward_tube_n 2) :=
        (forward_tube_n_isOpen 2).preimage h_cont_shift
      have h0_mem : (0 : ℝ) ∈ (fun ε : ℝ => z₀ - zTwoShift ε) ⁻¹' forward_tube_n 2 := by
        have h_z0 : z₀ - zTwoShift 0 = z₀ := by
          ext i μ
          simp [zTwoShift]
        change z₀ - zTwoShift 0 ∈ forward_tube_n 2
        rwa [h_z0]
      rcases Metric.isOpen_iff.mp h_open_eps 0 h0_mem with ⟨δ, hδ_pos, hδ_sub⟩
      let ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hz_shift : z₀ - zTwoShift ε ∈ forward_tube_n 2 := by
        apply hδ_sub
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact half_lt_self hδ_pos
      rcases hC.2 α with ⟨B, hB_nn, hB⟩
      let F_damp := dampedTwoPointMeasureFamily m hm ε hε_pos
        (massShellWeight m C α) (measurable_massShellWeight hC α) B hB_nn hB
      have h_eq : massShellTwoPointH m C 2 α =
          fun z => F_damp.H 2 default (z - zTwoShift ε) := by
        ext z
        unfold massShellTwoPointH ForwardConeSpectralMeasureFamily.H
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp [F_damp, dampedTwoPointMeasureFamily]
        have hω0 : massShellEnergy m p = massShellVec m p 0 := rfl
        rw [mul_assoc, hω0,
            exp_mul_vladimirov_kernel_sub_zTwoShift ε (massShellVec m p) z]
      rw [h_eq]
      exact (F_damp.analyticAt_H 2 default hz_shift).comp_of_eq
        (analyticAt_id.sub analyticAt_const) rfl

lemma norm_vladimirov_kernel_twoPoint_le_exp {m : ℝ} (hm : 0 < m)
    {z : Fin 2 → Fin 4 → ℂ} (_hz : z ∈ forward_tube_n 2) (p : Fin 3 → ℝ) :
    ‖vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))‖ ≤
      Real.exp (-(coneGap (diff_im 2 z 0 (by decide)) * massShellEnergy m p)) := by
  have hp_cone := twoPointMomentum_mem_forwardConeSpectralRegion
    (massShellVec_mem_closure_forward_light_cone hm p)
  rw [vladimirov_kernel_norm, sum_minkowskiInner_im_eq_neg_totalConePairing 2 _ z hp_cone.1]
  have h_pair : totalConePairing 2 (twoPointMomentum (massShellVec m p)) z =
      minkowskiInner (massShellVec m p) (diff_im 2 z 0 (by decide)) := by
    unfold totalConePairing
    rw [Fin.sum_univ_two]
    dsimp [partial_sum_p]
    rw [partial_sum_twoPointMomentum]
    simp
  have h_ge : coneGap (diff_im 2 z 0 (by decide)) * massShellEnergy m p ≤
      minkowskiInner (massShellVec m p) (diff_im 2 z 0 (by decide)) :=
    minkowskiInner_ge_coneGap_closure (diff_im 2 z 0 (by decide)) (massShellVec m p)
      (massShellVec_mem_closure_forward_light_cone hm p)
  rw [h_pair]
  exact Real.exp_le_exp.mpr (by linarith)

theorem integrable_massShellWeight_mul_kernel {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (α : Fin 2 → κ) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    Integrable (fun p : Fin 3 → ℝ =>
      massShellWeight m C α p *
        vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))) volume := by
  rcases hC.2 α with ⟨B, hB_nn, hB⟩
  let c₀ : ℝ := coneGap (diff_im 2 z 0 (by decide))
  have hc₀ : 0 < c₀ := coneGap_pos _ (diff_im_mem_forward_cone 2 z hz 0 (by decide))
  have h_meas_two : Measurable (fun p : Fin 3 → ℝ => twoPointMomentum (massShellVec m p)) := by
    refine Measurable.of_eval (fun i => ?_)
    fin_cases i
    · exact (continuous_massShellVec m).measurable
    · exact (continuous_massShellVec m).measurable.neg
  have h_meas_ker : Measurable (fun p : Fin 3 → ℝ =>
      vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))) :=
    (vladimirov_kernel_contDiff 2 z).continuous.measurable.comp h_meas_two
  refine Integrable.mono' ((integrable_exp_neg_massShellEnergy hm hc₀).const_mul B)
    ((measurable_massShellWeight hC α).mul h_meas_ker).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => ?_))
  rw [norm_mul]
  exact mul_le_mul (hB p) (norm_vladimirov_kernel_twoPoint_le_exp hm hz p)
    (norm_nonneg _) hB_nn

lemma integrable_prod_massShellWeight_line_mul_f {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (α : Fin 2 → κ) (f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 < t) :
    Integrable
      (Function.uncurry (fun (p : Fin 3 → ℝ) (x : Fin 2 → Fin 4 → ℝ) =>
        massShellWeight m C α p *
          (vladimirov_kernel 2 (tubeBoundaryLine 2 x v t)
            (twoPointMomentum (massShellVec m p)) * f x)))
      (volume.prod volume) := by
  rcases hC.2 α with ⟨B, hB_nn, hB⟩
  let c₀ : ℝ := t * coneGap v
  have hc₀ : 0 < c₀ := mul_pos ht (coneGap_pos v hv)
  have h_dom : Integrable
      (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
        (B * Real.exp (-(c₀ * massShellEnergy m px.1))) * ‖f px.2‖)
      (volume.prod volume) :=
    ((integrable_exp_neg_massShellEnergy hm hc₀).const_mul B).mul_prod f.integrable.norm
  have h_meas_two : Measurable (fun p : Fin 3 → ℝ => twoPointMomentum (massShellVec m p)) := by
    refine Measurable.of_eval (fun i => ?_)
    fin_cases i
    · exact (continuous_massShellVec m).measurable
    · exact (continuous_massShellVec m).measurable.neg
  have h_meas_ker : Measurable
      (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
        vladimirov_kernel 2 (tubeBoundaryLine 2 px.2 v t)
          (twoPointMomentum (massShellVec m px.1))) := by
    have h_phase : Measurable
        (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
          -Complex.I * ∑ k : Fin 2,
            minkowskiInnerC
              (fun μ => (twoPointMomentum (massShellVec m px.1) k μ : ℂ))
              (tubeBoundaryLine 2 px.2 v t k)) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ (fun k _ => ?_))
      have hk1 : Measurable
          (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
            twoPointMomentum (massShellVec m px.1) k) :=
        (measurable_pi_apply k).comp (h_meas_two.comp measurable_fst)
      have hk2 : Measurable
          (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) => px.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      have hm1 : ∀ μ : Fin 4, Measurable
          (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
            (twoPointMomentum (massShellVec m px.1) k μ : ℂ)) :=
        fun μ => Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply μ).comp hk1)
      have hm2 : ∀ μ : Fin 4, Measurable
          (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
            tubeBoundaryLine 2 px.2 v t k μ) :=
        fun μ => (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply μ).comp hk2)).add measurable_const
      exact (((hm1 0).mul (hm2 0)).sub ((hm1 1).mul (hm2 1))).sub
        ((hm1 2).mul (hm2 2)) |>.sub ((hm1 3).mul (hm2 3))
    exact Complex.continuous_exp.measurable.comp h_phase
  have h_meas : AEStronglyMeasurable
      (fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
        massShellWeight m C α px.1 *
          (vladimirov_kernel 2 (tubeBoundaryLine 2 px.2 v t)
            (twoPointMomentum (massShellVec m px.1)) * f px.2))
      (volume.prod volume) :=
    (((measurable_massShellWeight hC α).comp measurable_fst).aestronglyMeasurable).mul
      (h_meas_ker.aestronglyMeasurable.mul f.integrable.aestronglyMeasurable.comp_snd)
  have h_uncurry :
      Function.uncurry (fun (p : Fin 3 → ℝ) (x : Fin 2 → Fin 4 → ℝ) =>
        massShellWeight m C α p *
          (vladimirov_kernel 2 (tubeBoundaryLine 2 x v t)
            (twoPointMomentum (massShellVec m p)) * f x)) =
      fun px : (Fin 3 → ℝ) × (Fin 2 → Fin 4 → ℝ) =>
        massShellWeight m C α px.1 *
          (vladimirov_kernel 2 (tubeBoundaryLine 2 px.2 v t)
            (twoPointMomentum (massShellVec m px.1)) * f px.2) := rfl
  rw [h_uncurry]
  refine Integrable.mono' h_dom h_meas (Filter.Eventually.of_forall (fun px => ?_))
  rw [norm_mul, norm_mul]
  have hz_mem : tubeBoundaryLine 2 px.2 v t ∈ forward_tube_n 2 :=
    line_mem_forward_tube 2 px.2 v hv t ht
  have h_diff_im : diff_im 2 (tubeBoundaryLine 2 px.2 v t) 0 (by decide) = t • v := by
    ext μ
    simp [diff_im, diff_z, tubeBoundaryLine]
  have h_gap_t : coneGap (diff_im 2 (tubeBoundaryLine 2 px.2 v t) 0 (by decide)) = c₀ := by
    rw [h_diff_im]
    dsimp [c₀, coneGap]
    have h_sq : ((t * v 1) ^ 2 + (t * v 2) ^ 2 + (t * v 3) ^ 2) =
        t ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by ring
    rw [h_sq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    ring
  have h_ker_le :
      ‖vladimirov_kernel 2 (tubeBoundaryLine 2 px.2 v t)
        (twoPointMomentum (massShellVec m px.1))‖ ≤
        Real.exp (-(c₀ * massShellEnergy m px.1)) := by
    simpa [h_gap_t] using norm_vladimirov_kernel_twoPoint_le_exp hm hz_mem px.1
  calc ‖massShellWeight m C α px.1‖ *
        (‖vladimirov_kernel 2 (tubeBoundaryLine 2 px.2 v t)
          (twoPointMomentum (massShellVec m px.1))‖ * ‖f px.2‖)
      ≤ B * (Real.exp (-(c₀ * massShellEnergy m px.1)) * ‖f px.2‖) :=
        mul_le_mul (hB px.1)
          (mul_le_mul_of_nonneg_right h_ker_le (norm_nonneg (f px.2)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB_nn
    _ = (B * Real.exp (-(c₀ * massShellEnergy m px.1))) * ‖f px.2‖ := by ring

theorem tendsto_massShellTwoPointH_boundary {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (n : ℕ) (α : Fin n → κ) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        massShellTwoPointH m C n α (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (massShellTwoPointW m C hC n α f)) := by
  match n with
  | 0 =>
      have h_eq : (fun t : ℝ => ∫ x : Fin 0 → Fin 4 → ℝ,
          massShellTwoPointH m C 0 α (tubeBoundaryLine 0 x v t) * f x) =
          fun _ => f 0 := by
        ext t
        simp [massShellTwoPointH_zero]
      rw [h_eq, massShellTwoPointW_zero_apply]
      exact tendsto_const_nhds
  | 1 =>
      have h_eq : (fun t : ℝ => ∫ x : Fin 1 → Fin 4 → ℝ,
          massShellTwoPointH m C 1 α (tubeBoundaryLine 1 x v t) * f x) =
          fun _ => 0 := by
        ext t
        simp [massShellTwoPointH_one]
      rw [h_eq, massShellTwoPointW_one_apply]
      exact tendsto_const_nhds
  | k + 3 =>
      have h_eq : (fun t : ℝ => ∫ x : Fin (k + 3) → Fin 4 → ℝ,
          massShellTwoPointH m C (k + 3) α (tubeBoundaryLine (k + 3) x v t) * f x) =
          fun _ => 0 := by
        ext t
        simp [massShellTwoPointH_add_three]
      rw [h_eq, massShellTwoPointW_add_three_apply]
      exact tendsto_const_nhds
  | 2 =>
      rcases hC.2 α with ⟨B, hB_nn, hB⟩
      let g_hat := minkowskiFourierSchwartzCLM 2 f
      let Kf : ℝ := (4 * Real.pi) ^ 4 *
        ((Finset.Iic (4, 0)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 2 × Fin 4)) ℂ) g_hat)
      let G : ℝ → (Fin 3 → ℝ) → ℂ := fun t p =>
        massShellWeight m C α p *
          (Complex.exp (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) *
            minkowskiInner (twoPointMomentum (massShellVec m p) k) v : ℂ) *
            minkowskiFourier f (twoPointMomentum (massShellVec m p)))
      have h_ev :
          (fun t : ℝ => ∫ x : Fin 2 → Fin 4 → ℝ,
            massShellTwoPointH m C 2 α (tubeBoundaryLine 2 x v t) * f x) =ᶠ[𝓝[>] 0]
          fun t : ℝ => ∫ p : Fin 3 → ℝ, G t p := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have h_lhs :
            (fun x : Fin 2 → Fin 4 → ℝ =>
              massShellTwoPointH m C 2 α (tubeBoundaryLine 2 x v t) * f x) =
            fun x : Fin 2 → Fin 4 → ℝ =>
              ∫ p : Fin 3 → ℝ, massShellWeight m C α p *
                (vladimirov_kernel 2 (tubeBoundaryLine 2 x v t)
                  (twoPointMomentum (massShellVec m p)) * f x) := by
          ext x
          rw [massShellTwoPointH_two, ← integral_mul_const]
          exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => mul_assoc _ _ _))
        rw [h_lhs,
            (MeasureTheory.integral_integral_swap
              (integrable_prod_massShellWeight_line_mul_f hm hC α f hv ht)).symm]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp [G]
        rw [integral_const_mul,
            integral_vladimirov_kernel_line_mul_f 2 f
              (twoPointMomentum (massShellVec m p)) v t]
      rw [tendsto_congr' h_ev, massShellTwoPointW_two_apply]
      have h_meas_two : Measurable (fun p : Fin 3 → ℝ => twoPointMomentum (massShellVec m p)) := by
        refine Measurable.of_eval (fun i => ?_)
        fin_cases i
        · exact (continuous_massShellVec m).measurable
        · exact (continuous_massShellVec m).measurable.neg
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun p => (B * Kf) * ((1 + ‖p‖) ^ 4)⁻¹) ?_ ?_
        (integrable_massShellDecay.const_mul (B * Kf)) ?_
      · refine Filter.Eventually.of_forall (fun t => ?_)
        have h_cont_q : Continuous (fun q : Fin 2 → Fin 4 → ℝ =>
            Complex.exp (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℂ) *
              minkowskiFourier f q) := by
          have h_lin : Continuous (fun q : Fin 2 → Fin 4 → ℝ =>
              (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℂ)) := by
            have h_real : Continuous (fun q : Fin 2 → Fin 4 → ℝ =>
                t * ∑ k : Fin 2, ((k : ℕ) : ℝ) * minkowskiInner (q k) v) := by
              have h_sum : Continuous (fun q : Fin 2 → Fin 4 → ℝ =>
                  ∑ k : Fin 2, ((k : ℕ) : ℝ) * minkowskiInner (q k) v) := by
                refine continuous_finsetSum Finset.univ (fun k _ => ?_)
                have h_in : Continuous (fun q : Fin 2 → Fin 4 → ℝ =>
                    minkowskiInner (q k) v) := by
                  simp_rw [minkowskiInner_explicit]
                  have hc : ∀ μ : Fin 4, Continuous (fun q : Fin 2 → Fin 4 → ℝ => q k μ) :=
                    fun μ => (continuous_apply μ).comp (continuous_apply k)
                  exact (((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)).sub
                    ((hc 2).mul continuous_const) |>.sub ((hc 3).mul continuous_const)
                exact continuous_const.mul h_in
              exact continuous_const.mul h_sum
            have h_eq_c : (fun q : Fin 2 → Fin 4 → ℝ =>
                (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℂ)) =
                fun q => ((t * ∑ k : Fin 2, ((k : ℕ) : ℝ) *
                  minkowskiInner (q k) v : ℝ) : ℂ) := by
              ext q
              push_cast
              rfl
            rw [h_eq_c]
            exact Complex.continuous_ofReal.comp h_real
          exact (Complex.continuous_exp.comp h_lin).mul (continuous_minkowskiFourier 2 f)
        exact ((measurable_massShellWeight hC α).mul
          (h_cont_q.measurable.comp h_meas_two)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        refine Filter.Eventually.of_forall (fun p => ?_)
        dsimp [G]
        rw [norm_mul, norm_mul]
        have hp_cone := twoPointMomentum_mem_forwardConeSpectralRegion
          (massShellVec_mem_closure_forward_light_cone hm p)
        have h_exp_le :
            ‖Complex.exp (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) *
              minkowskiInner (twoPointMomentum (massShellVec m p) k) v : ℂ)‖ ≤ 1 := by
          have h_cast :
              (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) *
                minkowskiInner (twoPointMomentum (massShellVec m p) k) v : ℂ) =
              ((t * ∑ k : Fin 2, ((k : ℕ) : ℝ) *
                minkowskiInner (twoPointMomentum (massShellVec m p) k) v : ℝ) : ℂ) := by
            push_cast
            rfl
          rw [h_cast, Complex.norm_exp_ofReal]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le
            (sum_k_minkowskiInner_le_zero_of_forwardConeSpectralRegion 2 hp_cone hv))
        have h_four_le :
            ‖minkowskiFourier f (twoPointMomentum (massShellVec m p))‖ ≤
              Kf * ((1 + ‖p‖) ^ 4)⁻¹ := by
          rw [minkowskiFourier_eq_minkowskiFourierSchwartzCLM 2 f]
          exact norm_schwartz_momentumToEuclid_massShell_le m g_hat p
        calc ‖massShellWeight m C α p‖ *
              (‖Complex.exp (t * ∑ k : Fin 2, ((k : ℕ) : ℝ) *
                minkowskiInner (twoPointMomentum (massShellVec m p) k) v : ℂ)‖ *
                ‖minkowskiFourier f (twoPointMomentum (massShellVec m p))‖)
            ≤ B * (Kf * ((1 + ‖p‖) ^ 4)⁻¹) :=
              mul_le_mul (hB p)
                ((mul_le_of_le_one_left (norm_nonneg _) h_exp_le).trans h_four_le)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB_nn
          _ = (B * Kf) * ((1 + ‖p‖) ^ 4)⁻¹ := by ring
      · refine Filter.Eventually.of_forall (fun p => ?_)
        have h_cont_t : Continuous (fun t : ℝ => G t p) :=
          continuous_const.mul
            ((Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)
        have h0 : G 0 p = massShellWeight m C α p *
            minkowskiFourier f (twoPointMomentum (massShellVec m p)) := by
          dsimp [G]
          simp
        rw [← h0]
        exact (h_cont_t.tendsto 0).mono_left nhdsWithin_le_nhds

noncomputable def massShellTwoPointTubeExtension {κ : Type*} (m : ℝ) (hm : 0 < m)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) :
    TubeExtension (massShellTwoPointW m C hC) where
  H := massShellTwoPointH m C
  analytic n α := analyticOn_massShellTwoPointH hm hC n α
  boundary n α f _v hv := tendsto_massShellTwoPointH_boundary hm hC n α f hv

@[simp]
theorem massShellTwoPointTubeExtension_H {κ : Type*} (m : ℝ) (hm : 0 < m)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) :
    (massShellTwoPointTubeExtension m hm C hC).H = massShellTwoPointH m C := rfl

noncomputable def massShellTwoPointS {κ : Type*} (m : ℝ) (hm : 0 < m)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) :
    SchwingerFamily κ :=
  schwingerFromTube (massShellTwoPointTubeExtension m hm C hC)

@[simp]
theorem massShellTwoPointS_vacuumNormalized {κ : Type*} (m : ℝ) (hm : 0 < m)
    (C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C) :
    OSVacuumNormalized (massShellTwoPointS m hm C hC) := rfl

theorem massShellTwoPoint_forwardConeSpectrumCondition {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) :
    ForwardConeSpectrumCondition (massShellTwoPointW m C hC) := by
  intro n α f ⟨U, _hU_open, hU_sub, hU_zero⟩
  match n with
  | 0 =>
      have h0 : minkowskiFourier f 0 = 0 :=
        hU_zero 0 (hU_sub (zero_mem_forwardConeSpectralRegion 0))
      rw [minkowskiFourier_eval_zero_n, integral_fin0] at h0
      rw [massShellTwoPointW_zero_apply, h0]
  | 1 => rfl
  | _ + 3 => rfl
  | 2 =>
      rw [massShellTwoPointW_two_apply]
      have h_zero : (fun p : Fin 3 → ℝ =>
          massShellWeight m C α p *
            minkowskiFourier f (twoPointMomentum (massShellVec m p))) = fun _ => 0 := by
        ext p
        have hp_cone := twoPointMomentum_mem_forwardConeSpectralRegion
          (massShellVec_mem_closure_forward_light_cone hm p)
        rw [hU_zero _ (hU_sub hp_cone), mul_zero]
      rw [h_zero, integral_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem massShellTwoPointTubeTranslationInvariant {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) :
    TubeTranslationInvariant (massShellTwoPointTubeExtension m hm C hC) := by
  intro n α z a _hz
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 3 => rfl
  | 2 =>
      change massShellTwoPointH m C 2 α (fun i => z i + a) = massShellTwoPointH m C 2 α z
      unfold massShellTwoPointH
      refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
      dsimp only
      rw [vladimirov_kernel_add_const_of_sum_eq_zero 2
        (sum_twoPointMomentum (massShellVec m p)) z a]

omit [Fintype ι] [DecidableEq ι] in
theorem massShellTwoPointOSTranslationInvariant {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) :
    OSTranslationInvariant (massShellTwoPointS m hm C hC) :=
  schwingerFromTube_translation_invariant
    (massShellTwoPointTubeExtension m hm C hC)
    (massShellTwoPointTubeTranslationInvariant hm hC)

lemma twoPointMomentum_lorentzOfSL2C (A : SL2C) (q : Fin 4 → ℝ) :
    (fun k : Fin 2 => (lorentzOfSL2C A).mulVec (twoPointMomentum q k)) =
      twoPointMomentum ((lorentzOfSL2C A).mulVec q) := by
  ext k μ
  fin_cases k
  · rfl
  · simp [twoPointMomentum, Matrix.mulVec_neg]

theorem massShellTwoPointTubeCovariant (R : HolomorphicLorentzRep ι)
    {m : ℝ} (hm : 0 < m) {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q) :
    TubeCovariant R (massShellTwoPointTubeExtension m hm C hC) := by
  intro n A z hz _hAz α
  match n with
  | 0 =>
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      subst hα
      simp [massShellTwoPointTubeExtension_H]
  | 1 =>
      simp [massShellTwoPointTubeExtension_H]
  | _ + 3 =>
      simp [massShellTwoPointTubeExtension_H]
  | 2 =>
      change massShellTwoPointH m C 2 α (spinorPhi (A, sl2c_conj A) • z) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) *
          massShellTwoPointH m C 2 β z
      rw [massShellTwoPointH_two]
      have h_ker : ∀ p : Fin 3 → ℝ,
          vladimirov_kernel 2 (spinorPhi (A, sl2c_conj A) • z)
            (twoPointMomentum (massShellVec m p)) =
          vladimirov_kernel 2 z
            (twoPointMomentum ((lorentzOfSL2C A⁻¹).mulVec (massShellVec m p))) := by
        intro p
        rw [vladimirov_kernel_lorentz_inv 2 A z (twoPointMomentum (massShellVec m p)),
            twoPointMomentum_lorentzOfSL2C A⁻¹ (massShellVec m p)]
      have h_lhs :
          (∫ p : Fin 3 → ℝ, massShellWeight m C α p *
            vladimirov_kernel 2 (spinorPhi (A, sl2c_conj A) • z)
              (twoPointMomentum (massShellVec m p))) =
          ∫ p : Fin 3 → ℝ, ((2 * massShellEnergy m p)⁻¹ : ℂ) *
            (C α (massShellVec m p) *
              vladimirov_kernel 2 z
                (twoPointMomentum ((lorentzOfSL2C A⁻¹).mulVec (massShellVec m p)))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp [massShellWeight]
        rw [h_ker p, mul_assoc]
      rw [h_lhs,
          ← integral_massShell_lorentzOfSL2C_eq hm A
            (fun q => C α q *
              vladimirov_kernel 2 z (twoPointMomentum ((lorentzOfSL2C A⁻¹).mulVec q)))]
      have h_cancel : ∀ p : Fin 3 → ℝ,
          (lorentzOfSL2C A⁻¹).mulVec ((lorentzOfSL2C A).mulVec (massShellVec m p)) =
            massShellVec m p := by
        intro p
        rw [Matrix.mulVec_mulVec, ← lorentzOfSL2C_mul, inv_mul_cancel,
            lorentzOfSL2C_one, Matrix.one_mulVec]
      have h_sum_int :
          (∫ p : Fin 3 → ℝ, ((2 * massShellEnergy m p)⁻¹ : ℂ) *
            (C α ((lorentzOfSL2C A).mulVec (massShellVec m p)) *
              vladimirov_kernel 2 z
                (twoPointMomentum
                  ((lorentzOfSL2C A⁻¹).mulVec
                    ((lorentzOfSL2C A).mulVec (massShellVec m p)))))) =
          ∫ p : Fin 3 → ℝ, ∑ β : Fin 2 → ι,
            (∏ i : Fin 2, R.rep A (α i) (β i)) *
              (massShellWeight m C β p *
                vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp only
        rw [h_cancel p, hC_cov A (massShellVec m p) α, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        dsimp [massShellWeight]
        ring
      rw [h_sum_int, integral_finsetSum Finset.univ (fun β _ =>
        (integrable_massShellWeight_mul_kernel hm hC β hz).const_mul _)]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [integral_const_mul, massShellTwoPointH_two]

theorem massShellTwoPointPoincareCovariant (R : HolomorphicLorentzRep ι)
    {m : ℝ} (hm : 0 < m) {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q) :
    PoincareCovariant R (massShellTwoPointW m C hC) :=
  poincareCovariant_of_tubeCovariant_general R (massShellTwoPointW m C hC)
    (massShellTwoPointTubeExtension m hm C hC)
    (massShellTwoPointTubeCovariant R hm hC hC_cov)
    (massShellTwoPointTubeTranslationInvariant hm hC)

lemma star_vladimirov_kernel_twoPointMomentum (q : Fin 4 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    star (vladimirov_kernel 2 z (twoPointMomentum q)) =
      vladimirov_kernel 2 (fun i μ => star (z (Fin.rev i) μ)) (twoPointMomentum q) := by
  unfold vladimirov_kernel
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [Fin.isValue, twoPointMomentum_zero, twoPointMomentum_one, Pi.neg_apply,
    Complex.ofReal_neg, h0, h1, minkowskiInnerC, map_mul, map_neg, map_add, map_sub,
    Complex.conj_I, Complex.conj_ofReal]
  ring

lemma vladimirov_kernel_neg_rev_twoPointMomentum (q : Fin 4 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    vladimirov_kernel 2 (-(z ∘ Fin.rev)) (twoPointMomentum q) =
      vladimirov_kernel 2 z (twoPointMomentum q) := by
  unfold vladimirov_kernel
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [Fin.isValue, twoPointMomentum_zero, twoPointMomentum_one, Pi.neg_apply,
    Function.comp_apply, Complex.ofReal_neg, h0, h1, minkowskiInnerC]
  ring

theorem massShellTwoPointTubeWickHermiticity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    TubeWickHermiticity S (massShellTwoPointTubeExtension m hm C hC) := by
  intro n α z _hz hz_rev
  match n with
  | 0 =>
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      subst hα
      simp [massShellTwoPointTubeExtension_H]
  | 1 =>
      simp [massShellTwoPointTubeExtension_H]
  | _ + 3 =>
      simp [massShellTwoPointTubeExtension_H]
  | 2 =>
      let z_rev : Fin 2 → Fin 4 → ℂ := fun i μ => star (z (Fin.rev i) μ)
      change star (massShellTwoPointH m C 2 α z) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) *
          massShellTwoPointH m C 2 (β ∘ Fin.rev) z_rev
      rw [massShellTwoPointH_two, Complex.star_def, ← integral_conj]
      have h_int_eq :
          (∫ p : Fin 3 → ℝ, (starRingEnd ℂ)
            (massShellWeight m C α p *
              vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p)))) =
          ∫ p : Fin 3 → ℝ, ∑ β : Fin 2 → ι,
            (∏ i : Fin 2, S.C (α i) (β i)) *
              (massShellWeight m C (β ∘ Fin.rev) p *
                vladimirov_kernel 2 z_rev (twoPointMomentum (massShellVec m p))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp only
        have h_ker : (starRingEnd ℂ)
            (vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))) =
            vladimirov_kernel 2 z_rev (twoPointMomentum (massShellVec m p)) :=
          star_vladimirov_kernel_twoPointMomentum _ _
        have h_wt : (starRingEnd ℂ) (massShellWeight m C α p) =
            (2 * (massShellEnergy m p : ℂ))⁻¹ *
              ∑ β : Fin 2 → ι,
                (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) (massShellVec m p) := by
          unfold massShellWeight
          rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal,
              ← Complex.star_def, hC_herm (massShellVec m p) α]
        rw [map_mul, h_ker, h_wt, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        unfold massShellWeight
        ring
      rw [h_int_eq, integral_finsetSum Finset.univ (fun β _ =>
        (integrable_massShellWeight_mul_kernel hm hC (β ∘ Fin.rev) hz_rev).const_mul _)]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [integral_const_mul, massShellTwoPointH_two]

theorem massShellTwoPointOSHermiticity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    OSHermiticity S (massShellTwoPointS m hm C hC) :=
  schwingerFromTube_os_hermiticity S (massShellTwoPointTubeExtension m hm C hC)
    (massShellTwoPointTubeWickHermiticity S hm hC hC_herm)

theorem massShellTwoPointTubePCT (R : HolomorphicLorentzRep ι) {η : ℂ}
    {m : ℝ} (hm : 0 < m) {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    TubePCT η R (massShellTwoPointTubeExtension m hm C hC) := by
  intro n α z hz
  match n with
  | 0 =>
      have hα : α = Fin.elim0 := Subsingleton.elim _ _
      subst hα
      simp [massShellTwoPointTubeExtension_H]
  | 1 =>
      simp [massShellTwoPointTubeExtension_H]
  | _ + 3 =>
      simp [massShellTwoPointTubeExtension_H]
  | 2 =>
      rw [two_mul_two_sub_one_div_two, pow_one]
      change massShellTwoPointH m C 2 α (-(z ∘ Fin.rev)) =
        η * ∑ β : Fin 2 → ι,
          (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) *
            massShellTwoPointH m C 2 (β ∘ Fin.rev) z
      rw [massShellTwoPointH_two]
      have h_int_eq :
          (∫ p : Fin 3 → ℝ, massShellWeight m C α p *
            vladimirov_kernel 2 (-(z ∘ Fin.rev)) (twoPointMomentum (massShellVec m p))) =
          ∫ p : Fin 3 → ℝ, ∑ β : Fin 2 → ι,
            (η * ∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) *
              (massShellWeight m C (β ∘ Fin.rev) p *
                vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        dsimp only [massShellWeight]
        rw [vladimirov_kernel_neg_rev_twoPointMomentum,
            hC_pct (massShellVec m p) α, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun β _ => by ring)
      rw [h_int_eq, integral_finsetSum Finset.univ (fun β _ =>
        (integrable_massShellWeight_mul_kernel hm hC (β ∘ Fin.rev) hz).const_mul _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [integral_const_mul, massShellTwoPointH_two, mul_assoc]

theorem massShellTwoPointWightmanPCT (R : HolomorphicLorentzRep ι) {η : ℂ}
    {m : ℝ} (hm : 0 < m) {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    WightmanPCT η R (massShellTwoPointW m C hC) :=
  wightman_pct_of_tubePCT_general R (massShellTwoPointW m C hC)
    (massShellTwoPointTubeExtension m hm C hC)
    (massShellTwoPointTubePCT R hm hC hC_pct)
    (massShellTwoPointTubeTranslationInvariant hm hC)

theorem massShellTwoPointWeakLocality (R : HolomorphicLorentzRep ι) {η : ℂ}
    {m : ℝ} (hm : 0 < m) {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    WeakLocality η (massShellTwoPointW m C hC) :=
  weakLocality_of_tubePCT R (massShellTwoPointW m C hC)
    (massShellTwoPointTubeExtension m hm C hC)
    (massShellTwoPointTubeCovariant R hm hC hC_cov)
    (massShellTwoPointTubePCT R hm hC hC_pct)

def OneParticlePositivity {R : HolomorphicLorentzRep ι}
    (S : StarStructure R) (W : WightmanFamily ι) : Prop :=
  ∀ (N : ℕ), N ≤ 1 →
    ∀ (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
      (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
        SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ),
      (∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
        G j k α α' x =
          (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
            F k α' (fun i => x (Fin.natAdd j i))) →
      0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i, S.C (α i) (β i)) * W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')

theorem oneParticlePositivity_of_positivity {R : HolomorphicLorentzRep ι}
    {S : StarStructure R} {W : WightmanFamily ι} (hpos : Positivity S W) :
    OneParticlePositivity S W :=
  fun N _hN F G hG => hpos N F G hG

lemma minkowskiFourier_split_one_one_twoPointMomentum (q : Fin 4 → ℝ)
    (f₁ f₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ)
    (hg : ∀ x : Fin 2 → Fin 4 → ℝ,
      g x = (starRingEnd ℂ) (f₁ (fun i => x (Fin.castAdd 1 (Fin.rev i)))) *
        f₂ (fun i => x (Fin.natAdd 1 i))) :
    minkowskiFourier g (twoPointMomentum q) =
      (starRingEnd ℂ) (minkowskiFourier f₁ (fun _ => -q)) *
        minkowskiFourier f₂ (fun _ => -q) := by
  have h := minkowskiFourier_split_rev_mul 1 1 f₁ f₂ g hg (twoPointMomentum q)
  have hL : (fun i : Fin 1 => -twoPointMomentum q (Fin.castAdd 1 (Fin.rev i))) =
      fun _ => -q := by
    ext i μ
    fin_cases i
    rfl
  have hR : (fun i : Fin 1 => twoPointMomentum q (Fin.natAdd 1 i)) =
      fun _ => -q := by
    ext i μ
    fin_cases i
    simp [twoPointMomentum]
  rw [h, hL, hR]

theorem massShellTwoPoint_nondeg_and_not_zeroMomentum {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (α : Fin 2 → κ) {r : (Fin 3 → ℝ) → ℝ}
    (hr_cont : Continuous r) (hr_pos : ∀ p : Fin 3 → ℝ, 0 < r p)
    (hr_eq : ∀ p : Fin 3 → ℝ, C α (massShellVec m p) = (r p : ℂ)) :
    massShellTwoPointW m C hC 2 α ≠ 0 ∧
      ¬ ZeroMomentumSpectrumCondition (massShellTwoPointW m C hC) := by
  let R : ℝ := m + 1
  have hR : 0 < R := by linarith
  let z₁ : Fin 2 → Fin 4 → ℂ :=
    fun i μ => if i = 0 ∧ μ = 0 then -Complex.I else 0
  let f₀ : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ :=
    invMinkowskiFourierCLM 2 (vladimirov_psi_schwartz 2 R hR 0)
  let f₁ : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ :=
    invMinkowskiFourierCLM 2 (vladimirov_psi_schwartz 2 R hR z₁)
  let f : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ := f₀ - f₁
  have hf_zero : minkowskiFourier f 0 = 0 := by
    dsimp [f, f₀, f₁]
    rw [minkowskiFourier_sub, minkowskiFourier_invMinkowskiFourierCLM_all,
        minkowskiFourier_invMinkowskiFourierCLM_all]
    change vladimirov_psi 2 R hR 0 0 - vladimirov_psi 2 R hR z₁ 0 = 0
    simp [vladimirov_psi, vladimirov_kernel, minkowskiInnerC]
  let s : (Fin 3 → ℝ) → (Fin 2 → Fin 4 → ℝ) :=
    fun p => twoPointMomentum (massShellVec m p)
  have hs_cont : Continuous s :=
    continuous_pi (fun i => by
      fin_cases i
      · exact continuous_massShellVec m
      · exact (continuous_massShellVec m).neg)
  let F_real : (Fin 3 → ℝ) → ℝ := fun p =>
    (2 * massShellEnergy m p)⁻¹ * r p *
      (vladimirovCutoffBump 2 R hR (s p) : ℝ) * (1 - Real.exp (-(massShellEnergy m p)))
  have h_integrand_eq : ∀ p : Fin 3 → ℝ,
      massShellWeight m C α p * minkowskiFourier f (twoPointMomentum (massShellVec m p)) =
        ((F_real p : ℝ) : ℂ) := by
    intro p
    dsimp [f, f₀, f₁]
    rw [minkowskiFourier_sub, minkowskiFourier_invMinkowskiFourierCLM_all,
        minkowskiFourier_invMinkowskiFourierCLM_all]
    change massShellWeight m C α p *
      (vladimirov_psi 2 R hR 0 (s p) - vladimirov_psi 2 R hR z₁ (s p)) = _
    have h_ker0 : vladimirov_kernel 2 0 (s p) = 1 := by
      simp [vladimirov_kernel, minkowskiInnerC]
    have h_ker1 : vladimirov_kernel 2 z₁ (s p) =
        ((Real.exp (-(massShellEnergy m p)) : ℝ) : ℂ) := by
      unfold vladimirov_kernel
      rw [Complex.ofReal_exp]
      congr 1
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, z₁, true_and, false_and, ↓reduceIte,
        Fin.reduceEq, minkowskiInnerC, mul_zero, sub_zero, add_zero, s,
        twoPointMomentum_zero, massShellVec, Matrix.cons_val_zero]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    dsimp [vladimirov_psi, massShellWeight, F_real]
    rw [hr_eq p, h_ker0, h_ker1]
    push_cast
    ring
  have hF_cont : Continuous F_real := by
    dsimp [F_real]
    have h_inv_cont : Continuous (fun p : Fin 3 → ℝ => (2 * massShellEnergy m p)⁻¹) :=
      (continuous_const.mul (continuous_massShellEnergy m)).inv₀
        (fun p => (mul_pos zero_lt_two (massShellEnergy_pos hm p)).ne')
    exact ((h_inv_cont.mul hr_cont).mul
      ((vladimirovCutoffBump 2 R hR).continuous.comp hs_cont)).mul
      (continuous_const.sub (Real.continuous_exp.comp (continuous_massShellEnergy m).neg))
  have hF_int : Integrable F_real volume := by
    have h_re_int := Complex.reCLM.integrable_comp
      (integrable_massShellWeight_mul_minkowskiFourier hC α f)
    refine h_re_int.congr (Filter.Eventually.of_forall (fun p => ?_))
    change (massShellWeight m C α p *
      minkowskiFourier f (twoPointMomentum (massShellVec m p))).re = F_real p
    rw [h_integrand_eq p, Complex.ofReal_re]
  have hF_nn : 0 ≤ F_real := by
    intro p
    dsimp [F_real]
    have h1 : 0 ≤ (2 * massShellEnergy m p)⁻¹ :=
      inv_nonneg.mpr (mul_pos zero_lt_two (massShellEnergy_pos hm p)).le
    have h2 : 0 ≤ r p := (hr_pos p).le
    have h3 : 0 ≤ (vladimirovCutoffBump 2 R hR (s p) : ℝ) :=
      (vladimirovCutoffBump 2 R hR).nonneg' (s p)
    have h4 : 0 ≤ 1 - Real.exp (-(massShellEnergy m p)) := by
      have hexp : Real.exp (-(massShellEnergy m p)) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (massShellEnergy_pos hm p))
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
  have hF_0_ne : F_real 0 ≠ 0 := by
    have hs0_le : ‖s 0‖ ≤ R := by
      have hp0_norm : ‖twoPointMomentum (massShellVec m 0)‖ ≤ m := by
        refine (pi_norm_le_iff_of_nonneg hm.le).mpr (fun i => ?_)
        refine (pi_norm_le_iff_of_nonneg hm.le).mpr (fun μ => ?_)
        have hω0 : massShellEnergy m 0 = m := by
          unfold massShellEnergy massShellSpatialSq
          simp [Real.sqrt_sq hm.le]
        fin_cases i <;> fin_cases μ <;>
          simp [twoPointMomentum, massShellVec, hω0, Real.norm_eq_abs, abs_of_pos hm, hm.le]
      dsimp [s, R]
      linarith
    have h_bump0 : (vladimirovCutoffBump 2 R hR (s 0) : ℝ) = 1 := by
      apply (vladimirovCutoffBump 2 R hR).one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [vladimirovCutoffBump]
      exact hs0_le
    dsimp [F_real]
    rw [h_bump0, mul_one]
    have hexp : Real.exp (-(massShellEnergy m 0)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (massShellEnergy_pos hm 0))
    have h_pos : 0 < (2 * massShellEnergy m 0)⁻¹ * r 0 *
        (1 - Real.exp (-(massShellEnergy m 0))) :=
      mul_pos
        (mul_pos (inv_pos.mpr (mul_pos zero_lt_two (massShellEnergy_pos hm 0))) (hr_pos 0))
        (by linarith)
    exact h_pos.ne'
  have h_int_pos : 0 < ∫ p : Fin 3 → ℝ, F_real p :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hF_cont hF_int hF_nn hF_0_ne
  have hWf_eq : massShellTwoPointW m C hC 2 α f = ((∫ p : Fin 3 → ℝ, F_real p : ℝ) : ℂ) := by
    rw [massShellTwoPointW_two_apply]
    have h_fn :
        (fun p : Fin 3 → ℝ =>
          massShellWeight m C α p *
            minkowskiFourier f (twoPointMomentum (massShellVec m p))) =
        fun p : Fin 3 → ℝ => ((F_real p : ℝ) : ℂ) :=
      funext h_integrand_eq
    rw [h_fn, integral_complex_ofReal]
  have hWf_ne : massShellTwoPointW m C hC 2 α f ≠ 0 := by
    rw [hWf_eq]
    exact Complex.ofReal_ne_zero.mpr h_int_pos.ne'
  refine ⟨fun hW0 => hWf_ne (by rw [hW0]; rfl), fun hspec => ?_⟩
  exact hWf_ne (hspec 2 α f hf_zero)

def massiveKGCoeff : (Fin 2 → Unit) → (Fin 4 → ℝ) → ℂ :=
  fun _ _ => 1

lemma massiveKGCoeff_data {m : ℝ} (hm : 0 < m) :
    MassShellCoeffData m massiveKGCoeff := by
  refine ⟨fun _ => measurable_const, fun _ => ⟨(2 * m)⁻¹, by positivity, fun p => ?_⟩⟩
  dsimp [massShellWeight, massiveKGCoeff]
  have h_cast : (2 : ℂ) * (massShellEnergy m p : ℂ) = ((2 * massShellEnergy m p : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [mul_one, h_cast, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos zero_lt_two (massShellEnergy_pos hm p)).le]
  exact inv_anti₀ (mul_pos zero_lt_two hm)
    (mul_le_mul_of_nonneg_left (massShellEnergy_ge_mass hm p) zero_le_two)

noncomputable def massiveKGW (m : ℝ) (hm : 0 < m) : WightmanFamily Unit :=
  massShellTwoPointW m massiveKGCoeff (massiveKGCoeff_data hm)

noncomputable def massiveKGTubeExtension (m : ℝ) (hm : 0 < m) :
    TubeExtension (massiveKGW m hm) :=
  massShellTwoPointTubeExtension m hm massiveKGCoeff (massiveKGCoeff_data hm)

noncomputable def massiveKGS (m : ℝ) (hm : 0 < m) : SchwingerFamily Unit :=
  massShellTwoPointS m hm massiveKGCoeff (massiveKGCoeff_data hm)

theorem massiveKG_forwardConeSpectrumCondition {m : ℝ} (hm : 0 < m) :
    ForwardConeSpectrumCondition (massiveKGW m hm) :=
  massShellTwoPoint_forwardConeSpectrumCondition hm (massiveKGCoeff_data hm)

theorem massiveKGS_vacuumNormalized {m : ℝ} (hm : 0 < m) :
    OSVacuumNormalized (massiveKGS m hm) :=
  massShellTwoPointS_vacuumNormalized m hm massiveKGCoeff (massiveKGCoeff_data hm)

theorem massiveKGTubeTranslationInvariant {m : ℝ} (hm : 0 < m) :
    TubeTranslationInvariant (massiveKGTubeExtension m hm) :=
  massShellTwoPointTubeTranslationInvariant hm (massiveKGCoeff_data hm)

theorem massiveKGOSTranslationInvariant {m : ℝ} (hm : 0 < m) :
    OSTranslationInvariant (massiveKGS m hm) :=
  massShellTwoPointOSTranslationInvariant hm (massiveKGCoeff_data hm)

theorem massiveKGTubeCovariant {m : ℝ} (hm : 0 < m) :
    TubeCovariant trivialRep (massiveKGTubeExtension m hm) :=
  massShellTwoPointTubeCovariant trivialRep hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

theorem massiveKGPoincareCovariant {m : ℝ} (hm : 0 < m) :
    PoincareCovariant trivialRep (massiveKGW m hm) :=
  massShellTwoPointPoincareCovariant trivialRep hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

theorem massiveKGTubeWickHermiticity {m : ℝ} (hm : 0 < m) :
    TubeWickHermiticity trivialStarStructure (massiveKGTubeExtension m hm) :=
  massShellTwoPointTubeWickHermiticity trivialStarStructure hm (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])

theorem massiveKGOSHermiticity {m : ℝ} (hm : 0 < m) :
    OSHermiticity trivialStarStructure (massiveKGS m hm) :=
  massShellTwoPointOSHermiticity trivialStarStructure hm (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])

theorem massiveKGTubePCT {m : ℝ} (hm : 0 < m) :
    TubePCT 1 trivialRep (massiveKGTubeExtension m hm) :=
  massShellTwoPointTubePCT trivialRep hm (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem massiveKGTubeWeakLocality {m : ℝ} (hm : 0 < m) :
    TubeWeakLocality 1 (massiveKGTubeExtension m hm) := by
  intro n α z hz
  have hpct := massiveKGTubePCT hm n α z hz
  simpa [trivialRep] using hpct

theorem massiveKGWightmanPCT {m : ℝ} (hm : 0 < m) :
    WightmanPCT 1 trivialRep (massiveKGW m hm) :=
  massShellTwoPointWightmanPCT trivialRep hm (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem massiveKGWeakLocality {m : ℝ} (hm : 0 < m) :
    WeakLocality 1 (massiveKGW m hm) :=
  massShellTwoPointWeakLocality trivialRep hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem massiveKGOneParticlePositivity {m : ℝ} (hm : 0 < m) :
    OneParticlePositivity trivialStarStructure (massiveKGW m hm) := by
  intro N hN F G hG
  have h_zero_term :
      0 ≤ ∑ α : Fin 0 → Unit, ∑ α' : Fin 0 → Unit, ∑ β : Fin 0 → Unit,
        (∏ i, trivialStarStructure.C (α i) (β i)) *
          massiveKGW m hm 0 (Fin.append (β ∘ Fin.rev) α') (G 0 0 α α') := by
    simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
      Finset.prod_const_one, one_mul, massiveKGW, massShellTwoPointW_zero_apply]
    have hg0 := hG 0 0 default default 0
    have hL0 : (fun i : Fin 0 => (0 : Fin 0 → Fin 4 → ℝ) (Fin.castAdd 0 (Fin.rev i))) = 0 :=
      Subsingleton.elim _ _
    have hR0 : (fun i : Fin 0 => (0 : Fin 0 → Fin 4 → ℝ) (Fin.natAdd 0 i)) = 0 :=
      Subsingleton.elim _ _
    rw [hg0, hL0, hR0, mul_comm, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg (F 0 default 0)
  interval_cases N
  · simpa [Finset.range_one] using h_zero_term
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h01 :
        (∑ α : Fin 0 → Unit, ∑ α' : Fin 1 → Unit, ∑ β : Fin 0 → Unit,
          (∏ i, trivialStarStructure.C (α i) (β i)) *
            massiveKGW m hm 1 (Fin.append (β ∘ Fin.rev) α') (G 0 1 α α')) = 0 := by
      simp [massiveKGW]
    have h10 :
        (∑ α : Fin 1 → Unit, ∑ α' : Fin 0 → Unit, ∑ β : Fin 1 → Unit,
          (∏ i, trivialStarStructure.C (α i) (β i)) *
            massiveKGW m hm 1 (Fin.append (β ∘ Fin.rev) α') (G 1 0 α α')) = 0 := by
      simp [massiveKGW]
    have h11 :
        0 ≤ ∑ α : Fin 1 → Unit, ∑ α' : Fin 1 → Unit, ∑ β : Fin 1 → Unit,
          (∏ i, trivialStarStructure.C (α i) (β i)) *
            massiveKGW m hm 2 (Fin.append (β ∘ Fin.rev) α') (G 1 1 α α') := by
      simp only [Fintype.sum_unique, trivialStarStructure, Matrix.one_apply_eq,
        Finset.prod_const_one, one_mul, massiveKGW, massShellTwoPointW_two_apply]
      refine complex_integral_nonneg
        (integrable_massShellWeight_mul_minkowskiFourier
          (massiveKGCoeff_data hm) _ (G 1 1 default default))
        (fun p => ?_)
      dsimp only [massShellWeight, massiveKGCoeff]
      rw [mul_one,
          minkowskiFourier_split_one_one_twoPointMomentum (massShellVec m p)
            (F 1 default) (F 1 default) (G 1 1 default default)
            (hG 1 1 default default),
          mul_comm ((starRingEnd ℂ) _), Complex.mul_conj]
      have h_pos : 0 ≤ (2 * massShellEnergy m p)⁻¹ *
          Complex.normSq (minkowskiFourier (F 1 default) (fun _ => -massShellVec m p)) :=
        mul_nonneg
          (inv_nonneg.mpr (mul_pos zero_lt_two (massShellEnergy_pos hm p)).le)
          (Complex.normSq_nonneg _)
      exact_mod_cast h_pos
    rw [h01, h10, add_zero]
    exact add_nonneg h_zero_term (add_nonneg le_rfl h11)

theorem massiveKGW_twoPoint_ne_zero {m : ℝ} (hm : 0 < m) :
    massiveKGW m hm 2 default ≠ 0 :=
  (massShellTwoPoint_nondeg_and_not_zeroMomentum hm (massiveKGCoeff_data hm) default
    continuous_const (fun _ => zero_lt_one) (fun _ => Complex.ofReal_one.symm)).1

theorem not_zeroMomentumSpectrumCondition_massiveKGW {m : ℝ} (hm : 0 < m) :
    ¬ ZeroMomentumSpectrumCondition (massiveKGW m hm) :=
  (massShellTwoPoint_nondeg_and_not_zeroMomentum hm (massiveKGCoeff_data hm) default
    continuous_const (fun _ => zero_lt_one) (fun _ => Complex.ofReal_one.symm)).2

theorem massiveKG_spin_statistics {m : ℝ} (hm : 0 < m) {η : ℂ}
    (hloc : WeakLocality η (massiveKGW m hm)) :
    η = 1 :=
  spin_statistics_of_tubePCT_and_weakLocality trivialRep (massiveKGW m hm)
    (massiveKGTubeExtension m hm) (massiveKGTubeCovariant hm) (massiveKGTubePCT hm)
    hloc ⟨default, massiveKGW_twoPoint_ne_zero hm⟩

theorem not_fermionic_weakLocality_massiveKGW {m : ℝ} (hm : 0 < m) :
    ¬ WeakLocality (-1) (massiveKGW m hm) := by
  intro hferm
  have h := massiveKG_spin_statistics hm hferm
  norm_num at h

theorem massiveKG_master {m : ℝ} (hm : 0 < m) :
    ForwardConeSpectrumCondition (massiveKGW m hm) ∧
    ¬ ZeroMomentumSpectrumCondition (massiveKGW m hm) ∧
    massiveKGW m hm 2 default ≠ 0 ∧
    PoincareCovariant trivialRep (massiveKGW m hm) ∧
    TubeCovariant trivialRep (massiveKGTubeExtension m hm) ∧
    TubeTranslationInvariant (massiveKGTubeExtension m hm) ∧
    TubeWickHermiticity trivialStarStructure (massiveKGTubeExtension m hm) ∧
    TubePCT 1 trivialRep (massiveKGTubeExtension m hm) ∧
    WightmanPCT 1 trivialRep (massiveKGW m hm) ∧
    WeakLocality 1 (massiveKGW m hm) ∧
    OneParticlePositivity trivialStarStructure (massiveKGW m hm) ∧
    (∀ η : ℂ, WeakLocality η (massiveKGW m hm) → η = 1) :=
  ⟨massiveKG_forwardConeSpectrumCondition hm,
   not_zeroMomentumSpectrumCondition_massiveKGW hm,
   massiveKGW_twoPoint_ne_zero hm,
   massiveKGPoincareCovariant hm,
   massiveKGTubeCovariant hm,
   massiveKGTubeTranslationInvariant hm,
   massiveKGTubeWickHermiticity hm,
   massiveKGTubePCT hm,
   massiveKGWightmanPCT hm,
   massiveKGWeakLocality hm,
   massiveKGOneParticlePositivity hm,
   fun _ hloc => massiveKG_spin_statistics hm hloc⟩

noncomputable def diracSlashCoeff (q : Fin 4 → ℝ) (α : Fin 2 → Fin 2 ⊕ Fin 2) : ℂ :=
  match α 0, α 1 with
  | Sum.inl a, Sum.inr b => vec_to_spinor (fun μ => (q μ : ℂ)) a b
  | Sum.inr a, Sum.inl b => vec_to_spinor (fun μ => (q μ : ℂ)) b a
  | _, _ => 0

@[simp]
lemma diracSlashCoeff_inl_inl (q : Fin 4 → ℝ) (a b : Fin 2) :
    diracSlashCoeff q ![Sum.inl a, Sum.inl b] = 0 := rfl

@[simp]
lemma diracSlashCoeff_inr_inr (q : Fin 4 → ℝ) (a b : Fin 2) :
    diracSlashCoeff q ![Sum.inr a, Sum.inr b] = 0 := rfl

@[simp]
lemma diracSlashCoeff_inl_inr (q : Fin 4 → ℝ) (a b : Fin 2) :
    diracSlashCoeff q ![Sum.inl a, Sum.inr b] =
      vec_to_spinor (fun μ => (q μ : ℂ)) a b := rfl

@[simp]
lemma diracSlashCoeff_inr_inl (q : Fin 4 → ℝ) (a b : Fin 2) :
    diracSlashCoeff q ![Sum.inr a, Sum.inl b] =
      vec_to_spinor (fun μ => (q μ : ℂ)) b a := rfl

noncomputable def diracMassShellCoeff (m : ℝ)
    (α : Fin 2 → Fin 2 ⊕ Fin 2) (q : Fin 4 → ℝ) : ℂ :=
  (m : ℂ) * diracEpsilon α + diracSlashCoeff q α

lemma norm_vec_to_spinor_massShellVec_le {m : ℝ} (hm : 0 < m)
    (p : Fin 3 → ℝ) (a b : Fin 2) :
    ‖vec_to_spinor (fun μ => (massShellVec m p μ : ℂ)) a b‖ ≤
      2 * massShellEnergy m p := by
  have hω : 0 ≤ massShellEnergy m p := (massShellEnergy_pos hm p).le
  have hp0 : |p 0| ≤ massShellEnergy m p := abs_coord_le_massShellEnergy hm p 0
  have hp1 : |p 1| ≤ massShellEnergy m p := abs_coord_le_massShellEnergy hm p 1
  have hp2 : |p 2| ≤ massShellEnergy m p := abs_coord_le_massShellEnergy hm p 2
  revert a b
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [vec_to_spinor_apply_00]
    dsimp [massShellVec]
    calc ‖(massShellEnergy m p : ℂ) + (p 2 : ℂ)‖
        ≤ ‖(massShellEnergy m p : ℂ)‖ + ‖(p 2 : ℂ)‖ := norm_add_le _ _
      _ = |massShellEnergy m p| + |p 2| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * massShellEnergy m p := by rw [abs_of_nonneg hω]; linarith
  · rw [vec_to_spinor_apply_01]
    dsimp [massShellVec]
    calc ‖(p 0 : ℂ) - (p 1 : ℂ) * Complex.I‖
        ≤ ‖(p 0 : ℂ)‖ + ‖(p 1 : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = |p 0| + |p 1| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * massShellEnergy m p := by linarith
  · rw [vec_to_spinor_apply_10]
    dsimp [massShellVec]
    calc ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖
        ≤ ‖(p 0 : ℂ)‖ + ‖(p 1 : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |p 0| + |p 1| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * massShellEnergy m p := by linarith
  · rw [vec_to_spinor_apply_11]
    dsimp [massShellVec]
    calc ‖(massShellEnergy m p : ℂ) - (p 2 : ℂ)‖
        ≤ ‖(massShellEnergy m p : ℂ)‖ + ‖(p 2 : ℂ)‖ := norm_sub_le _ _
      _ = |massShellEnergy m p| + |p 2| := by
          simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * massShellEnergy m p := by rw [abs_of_nonneg hω]; linarith

lemma norm_diracSlashCoeff_massShellVec_le {m : ℝ} (hm : 0 < m)
    (p : Fin 3 → ℝ) (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    ‖diracSlashCoeff (massShellVec m p) α‖ ≤ 2 * massShellEnergy m p := by
  have hω : 0 ≤ massShellEnergy m p := (massShellEnergy_pos hm p).le
  rw [finTwo_eq_vecCons α]
  rcases α 0 with a | a <;> rcases α 1 with b | b
  · rw [diracSlashCoeff_inl_inl, norm_zero]
    linarith
  · rw [diracSlashCoeff_inl_inr]
    exact norm_vec_to_spinor_massShellVec_le hm p a b
  · rw [diracSlashCoeff_inr_inl]
    exact norm_vec_to_spinor_massShellVec_le hm p b a
  · rw [diracSlashCoeff_inr_inr, norm_zero]
    linarith

lemma diracMassShellCoeff_data {m : ℝ} (hm : 0 < m) :
    MassShellCoeffData m (diracMassShellCoeff m) := by
  refine ⟨fun α => ?_, fun α => ⟨3 / 2, by norm_num, fun p => ?_⟩⟩
  · unfold diracMassShellCoeff
    refine measurable_const.add ?_
    have h_entry : ∀ a b : Fin 2,
        Continuous (fun p : Fin 3 → ℝ =>
          vec_to_spinor (fun μ => (massShellVec m p μ : ℂ)) a b) := by
      intro a b
      have hc : ∀ μ : Fin 4,
          Continuous (fun p : Fin 3 → ℝ => (massShellVec m p μ : ℂ)) :=
        fun μ => Complex.continuous_ofReal.comp
          ((continuous_apply μ).comp (continuous_massShellVec m))
      revert a b
      refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · rw [show (fun p : Fin 3 → ℝ =>
            vec_to_spinor (fun μ => (massShellVec m p μ : ℂ)) 0 0) =
            fun p => (massShellVec m p 0 : ℂ) + (massShellVec m p 3 : ℂ) by
          ext p; exact vec_to_spinor_apply_00 _]
        exact (hc 0).add (hc 3)
      · rw [show (fun p : Fin 3 → ℝ =>
            vec_to_spinor (fun μ => (massShellVec m p μ : ℂ)) 0 1) =
            fun p => (massShellVec m p 1 : ℂ) - (massShellVec m p 2 : ℂ) * Complex.I by
          ext p; exact vec_to_spinor_apply_01 _]
        exact (hc 1).sub ((hc 2).mul continuous_const)
      · rw [show (fun p : Fin 3 → ℝ =>
            vec_to_spinor (fun μ => (massShellVec m p μ : ℂ)) 1 0) =
            fun p => (massShellVec m p 1 : ℂ) + (massShellVec m p 2 : ℂ) * Complex.I by
          ext p; exact vec_to_spinor_apply_10 _]
        exact (hc 1).add ((hc 2).mul continuous_const)
      · rw [show (fun p : Fin 3 → ℝ =>
            vec_to_spinor (fun μ => (massShellVec m p μ : ℂ)) 1 1) =
            fun p => (massShellVec m p 0 : ℂ) - (massShellVec m p 3 : ℂ) by
          ext p; exact vec_to_spinor_apply_11 _]
        exact (hc 0).sub (hc 3)
    rw [finTwo_eq_vecCons α]
    rcases α 0 with a | a <;> rcases α 1 with b | b
    · exact measurable_const
    · exact (h_entry a b).measurable
    · exact (h_entry b a).measurable
    · exact measurable_const
  · have hω_pos : 0 < massShellEnergy m p := massShellEnergy_pos hm p
    have hm_le : m ≤ massShellEnergy m p := massShellEnergy_ge_mass hm p
    have h_eps : ‖(m : ℂ) * diracEpsilon α‖ ≤ massShellEnergy m p := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]
      calc m * ‖diracEpsilon α‖ ≤ m * 1 :=
            mul_le_mul_of_nonneg_left (norm_diracEpsilon_le_one α) hm.le
        _ = m := mul_one m
        _ ≤ massShellEnergy m p := hm_le
    have h_coeff : ‖diracMassShellCoeff m α (massShellVec m p)‖ ≤
        3 * massShellEnergy m p := by
      unfold diracMassShellCoeff
      calc ‖(m : ℂ) * diracEpsilon α + diracSlashCoeff (massShellVec m p) α‖
          ≤ ‖(m : ℂ) * diracEpsilon α‖ + ‖diracSlashCoeff (massShellVec m p) α‖ :=
            norm_add_le _ _
        _ ≤ massShellEnergy m p + 2 * massShellEnergy m p :=
            add_le_add h_eps (norm_diracSlashCoeff_massShellVec_le hm p α)
        _ = 3 * massShellEnergy m p := by ring
    dsimp [massShellWeight]
    have h_cast : (2 : ℂ) * (massShellEnergy m p : ℂ) =
        ((2 * massShellEnergy m p : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_mul, h_cast, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos zero_lt_two hω_pos).le]
    calc (2 * massShellEnergy m p)⁻¹ * ‖diracMassShellCoeff m α (massShellVec m p)‖
        ≤ (2 * massShellEnergy m p)⁻¹ * (3 * massShellEnergy m p) :=
          mul_le_mul_of_nonneg_left h_coeff
            (inv_nonneg.mpr (mul_pos zero_lt_two hω_pos).le)
      _ = 3 / 2 := by field_simp [hω_pos.ne']

theorem sum_diracRep_mul_diracSlashCoeff (A : SL2C) (q : Fin 4 → ℝ)
    (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    (∑ β : Fin 2 → Fin 2 ⊕ Fin 2,
      (∏ i : Fin 2, diracRep.rep A (α i) (β i)) * diracSlashCoeff q β) =
      diracSlashCoeff ((lorentzOfSL2C A).mulVec q) α := by
  rw [sum_fin_two_fun (ι := Fin 2 ⊕ Fin 2)]
  simp only [Fintype.sum_sum_type, Fin.prod_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, diracSlashCoeff_inl_inl,
    diracSlashCoeff_inr_inr, mul_zero, zero_add, add_zero,
    Finset.sum_const_zero]
  rw [finTwo_eq_vecCons α]
  rcases α 0 with a | a <;> rcases α 1 with b | b
  · have h_ir : ∀ y : Fin 2,
        diracRep.rep A (Sum.inl b) (Sum.inr y) = 0 := fun _ => rfl
    have h_ri : ∀ x : Fin 2,
        diracRep.rep A (Sum.inl a) (Sum.inr x) = 0 := fun _ => rfl
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, h_ir, h_ri]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h_ri : ∀ x : Fin 2,
        diracRep.rep A (Sum.inl a) (Sum.inr x) = 0 := fun _ => rfl
    have h_ll : ∀ x : Fin 2,
        diracRep.rep A (Sum.inl a) (Sum.inl x) = A.1 a x := fun _ => rfl
    have h_rr : ∀ y : Fin 2,
        diracRep.rep A (Sum.inr b) (Sum.inr y) = star (A.1 b y) := fun _ => rfl
    simp only [h_ri, zero_mul, Finset.sum_const_zero, add_zero,
      h_ll, h_rr, diracSlashCoeff_inl_inr]
    rw [vec_to_spinor_lorentzOfSL2C_coe A q, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have h_star : (star A.1) x b = star (A.1 b x) := rfl
    rw [h_star]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h_ir : ∀ x : Fin 2,
        diracRep.rep A (Sum.inr a) (Sum.inl x) = 0 := fun _ => rfl
    have h_rr : ∀ x : Fin 2,
        diracRep.rep A (Sum.inr a) (Sum.inr x) = star (A.1 a x) := fun _ => rfl
    have h_ll : ∀ y : Fin 2,
        diracRep.rep A (Sum.inl b) (Sum.inl y) = A.1 b y := fun _ => rfl
    simp only [h_ir, zero_mul, Finset.sum_const_zero, zero_add,
      h_rr, h_ll, diracSlashCoeff_inr_inl]
    rw [vec_to_spinor_lorentzOfSL2C_coe A q, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    have h_star : (star A.1) x a = star (A.1 a x) := rfl
    rw [h_star]
    ring
  · have h_ir : ∀ x : Fin 2,
        diracRep.rep A (Sum.inr a) (Sum.inl x) = 0 := fun _ => rfl
    have h_ri : ∀ y : Fin 2,
        diracRep.rep A (Sum.inr b) (Sum.inl y) = 0 := fun _ => rfl
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, h_ir, h_ri]

theorem diracMassShellCoeff_lorentz (m : ℝ) (A : SL2C) (q : Fin 4 → ℝ)
    (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    diracMassShellCoeff m α ((lorentzOfSL2C A).mulVec q) =
      ∑ β : Fin 2 → Fin 2 ⊕ Fin 2,
        (∏ i : Fin 2, diracRep.rep A (α i) (β i)) * diracMassShellCoeff m β q := by
  unfold diracMassShellCoeff
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (m : ℂ), mul_assoc,
    ← Finset.mul_sum]
  have h_eps :
      (∑ β : Fin 2 → Fin 2 ⊕ Fin 2,
        (∏ i : Fin 2, diracRep.rep A (α i) (β i)) * diracEpsilon β) =
        diracEpsilon α := by
    simpa [HolomorphicLorentzRep.rep_apply] using
      sum_diracRep_mul_diracEpsilon (A, sl2c_conj A) α
  rw [h_eps, sum_diracRep_mul_diracSlashCoeff A q α]

lemma star_vec_to_spinor_real (q : Fin 4 → ℝ) (a b : Fin 2) :
    star (vec_to_spinor (fun μ => (q μ : ℂ)) a b) =
      vec_to_spinor (fun μ => (q μ : ℂ)) b a := by
  revert a b
  refine Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [vec_to_spinor_apply_00, Complex.star_def, map_add,
        Complex.conj_ofReal, Complex.conj_ofReal]
  · rw [vec_to_spinor_apply_01, vec_to_spinor_apply_10, Complex.star_def,
        map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  · rw [vec_to_spinor_apply_10, vec_to_spinor_apply_01, Complex.star_def,
        map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  · rw [vec_to_spinor_apply_11, Complex.star_def, map_sub,
        Complex.conj_ofReal, Complex.conj_ofReal]

theorem star_diracSlashCoeff (q : Fin 4 → ℝ) (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    star (diracSlashCoeff q α) =
      diracSlashCoeff q ((Sum.swap ∘ α) ∘ Fin.rev) := by
  rw [finTwo_eq_vecCons α]
  rcases α 0 with a | a <;> rcases α 1 with b | b
  · simp [diracSlashCoeff]
  · change star (vec_to_spinor (fun μ => (q μ : ℂ)) a b) =
      vec_to_spinor (fun μ => (q μ : ℂ)) b a
    exact star_vec_to_spinor_real q a b
  · change star (vec_to_spinor (fun μ => (q μ : ℂ)) b a) =
      vec_to_spinor (fun μ => (q μ : ℂ)) a b
    exact star_vec_to_spinor_real q b a
  · simp [diracSlashCoeff]

theorem diracMassShellCoeff_herm (m : ℝ) (q : Fin 4 → ℝ)
    (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    star (diracMassShellCoeff m α q) =
      ∑ β : Fin 2 → Fin 2 ⊕ Fin 2,
        (∏ i : Fin 2, diracStarStructure.C (α i) (β i)) *
          diracMassShellCoeff m (β ∘ Fin.rev) q := by
  dsimp [diracStarStructure]
  rw [sum_prod_chiralDoubleStarStructure_C_mul leftWeylRep leftWeylRep_hasRealConj
    2 α (fun β => diracMassShellCoeff m (β ∘ Fin.rev) q)]
  unfold diracMassShellCoeff
  rw [map_add, map_mul, Complex.conj_ofReal, ← Complex.star_def,
      star_diracEpsilon, star_diracSlashCoeff]
  rfl

lemma diracRep_neg_one_one_apply (x y : Fin 2 ⊕ Fin 2) :
    diracRep.σ (-1, 1) x y =
      match x, y with
      | Sum.inl a, Sum.inl b => if a = b then -1 else 0
      | Sum.inr a, Sum.inr b => if a = b then 1 else 0
      | _, _ => 0 := by
  rcases x with a | a <;> rcases y with b | b
  · change ((-1 : SL2C).1 : Matrix (Fin 2) (Fin 2) ℂ) a b = if a = b then -1 else 0
    by_cases hab : a = b <;> simp [hab, Matrix.SpecialLinearGroup.coe_neg]
  · rfl
  · rfl
  · change ((1 : SL2C).1 : Matrix (Fin 2) (Fin 2) ℂ) a b = if a = b then 1 else 0
    by_cases hab : a = b <;> simp [hab]

theorem diracMassShellCoeff_pct (m : ℝ) (q : Fin 4 → ℝ)
    (α : Fin 2 → Fin 2 ⊕ Fin 2) :
    diracMassShellCoeff m α q =
      (-1 : ℂ) * ∑ β : Fin 2 → Fin 2 ⊕ Fin 2,
        (∏ i : Fin 2, diracRep.σ (-1, 1) (α i) (β i)) *
          diracMassShellCoeff m (β ∘ Fin.rev) q := by
  rw [sum_fin_two_fun (ι := Fin 2 ⊕ Fin 2)]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    finTwo_comp_rev_vecCons]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [finTwo_eq_vecCons α]
  rcases α 0 with a | a <;> rcases α 1 with b | b
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
      diracRep_neg_one_one_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      diracMassShellCoeff, diracSlashCoeff_inl_inl]
    have hrev := diracEpsilon_comp_rev ![Sum.inl a, Sum.inl b]
    rw [finTwo_comp_rev_vecCons] at hrev
    rw [hrev]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
      diracRep_neg_one_one_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      diracMassShellCoeff, diracEpsilon_inl_inr, diracEpsilon_inr_inl,
      diracSlashCoeff_inl_inr, diracSlashCoeff_inr_inl, mul_zero]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
      diracRep_neg_one_one_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
      ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      diracMassShellCoeff, diracEpsilon_inl_inr, diracEpsilon_inr_inl,
      diracSlashCoeff_inl_inr, diracSlashCoeff_inr_inl, mul_zero]
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
      diracRep_neg_one_one_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      diracMassShellCoeff, diracSlashCoeff_inr_inr, add_zero]
    have hrev := diracEpsilon_comp_rev ![Sum.inr a, Sum.inr b]
    rw [finTwo_comp_rev_vecCons] at hrev
    rw [hrev]
    ring

lemma massShellEnergy_add_third_pos {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    0 < massShellEnergy m p + p 2 := by
  have h_sq_lt : |p 2| ^ 2 < (massShellEnergy m p) ^ 2 := by
    rw [sq_abs, massShellEnergy_sq]
    unfold massShellSpatialSq
    nlinarith [sq_pos_of_pos hm, sq_nonneg (p 0), sq_nonneg (p 1)]
  have h_lt : |p 2| < massShellEnergy m p := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) h_sq_lt
    rwa [Real.sqrt_sq (abs_nonneg _),
         Real.sqrt_sq (massShellEnergy_pos hm p).le] at h1
  have h_neg : -p 2 ≤ |p 2| := neg_le_abs (p 2)
  linarith

theorem diracMassShellCoeff_quad_nonneg {m : ℝ} (hm : 0 < m)
    (p : Fin 3 → ℝ) (ξ : Fin 2 ⊕ Fin 2 → ℂ) :
    0 ≤ ∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
      (starRingEnd ℂ) (ξ γ) *
        diracMassShellCoeff m ![Sum.swap γ, γ'] (massShellVec m p) * ξ γ' := by
  let q := massShellVec m p
  let Q : ℂ := ∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
    (starRingEnd ℂ) (ξ γ) * diracMassShellCoeff m ![Sum.swap γ, γ'] q * ξ γ'
  let u₀ : ℂ := ξ (Sum.inl 0)
  let u₁ : ℂ := ξ (Sum.inl 1)
  let v₀ : ℂ := ξ (Sum.inr 0)
  let v₁ : ℂ := ξ (Sum.inr 1)
  let A₀ : ℂ := ((q 0 : ℂ) + (q 3 : ℂ)) * v₀ +
    ((q 1 : ℂ) - (q 2 : ℂ) * Complex.I) * v₁ + (m : ℂ) * Complex.I * u₁
  let A₁ : ℂ := (m : ℂ) * v₁ -
    Complex.I * (((q 0 : ℂ) + (q 3 : ℂ)) * u₀ +
      ((q 1 : ℂ) + (q 2 : ℂ) * Complex.I) * u₁)
  have h_msq : (m : ℂ) ^ 2 =
      (q 0 : ℂ) ^ 2 - (q 1 : ℂ) ^ 2 - (q 2 : ℂ) ^ 2 - (q 3 : ℂ) ^ 2 := by
    have h_real : m ^ 2 = (q 0) ^ 2 - (q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2 := by
      dsimp [q, massShellVec]
      rw [massShellEnergy_sq]
      unfold massShellSpatialSq
      ring
    exact_mod_cast h_real
  have hQ_expand : Q =
      (starRingEnd ℂ) u₀ * (((q 0 : ℂ) + (q 3 : ℂ)) * u₀ +
        ((q 1 : ℂ) + (q 2 : ℂ) * Complex.I) * u₁) +
      (starRingEnd ℂ) u₁ * (((q 1 : ℂ) - (q 2 : ℂ) * Complex.I) * u₀ +
        ((q 0 : ℂ) - (q 3 : ℂ)) * u₁) +
      (starRingEnd ℂ) v₀ * (((q 0 : ℂ) + (q 3 : ℂ)) * v₀ +
        ((q 1 : ℂ) - (q 2 : ℂ) * Complex.I) * v₁) +
      (starRingEnd ℂ) v₁ * (((q 1 : ℂ) + (q 2 : ℂ) * Complex.I) * v₀ +
        ((q 0 : ℂ) - (q 3 : ℂ)) * v₁) +
      (m : ℂ) * Complex.I *
        ((starRingEnd ℂ) u₀ * v₁ - (starRingEnd ℂ) u₁ * v₀ +
          (starRingEnd ℂ) v₀ * u₁ - (starRingEnd ℂ) v₁ * u₀) := by
    dsimp [Q, u₀, u₁, v₀, v₁]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Sum.swap_inl,
      Sum.swap_inr, diracMassShellCoeff, diracEpsilon_inl_inl, diracEpsilon_inr_inr,
      diracEpsilon_inl_inr, diracEpsilon_inr_inl, diracSlashCoeff_inl_inl,
      diracSlashCoeff_inr_inr, diracSlashCoeff_inl_inr, diracSlashCoeff_inr_inl,
      weylEpsilon_zero_zero, weylEpsilon_zero_one, weylEpsilon_one_zero,
      weylEpsilon_one_one, vec_to_spinor_apply_00, vec_to_spinor_apply_01,
      vec_to_spinor_apply_10, vec_to_spinor_apply_11]
    ring
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]
    ring
  have h_sos :
      ((q 0 : ℂ) + (q 3 : ℂ)) * Q =
        ((Complex.normSq A₀ + Complex.normSq A₁ : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj A₀, ← Complex.mul_conj A₁, hQ_expand]
    dsimp [A₀, A₁]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq, hI3, hI4, h_msq]
    ring
  have h_pos_scale : 0 < q 0 + q 3 := massShellEnergy_add_third_pos hm p
  have h_rhs_nn : 0 ≤ Complex.normSq A₀ + Complex.normSq A₁ :=
    add_nonneg (Complex.normSq_nonneg A₀) (Complex.normSq_nonneg A₁)
  have hQ_eq : Q =
      (((q 0 + q 3)⁻¹ * (Complex.normSq A₀ + Complex.normSq A₁) : ℝ) : ℂ) := by
    have h_ne : (q 0 : ℂ) + (q 3 : ℂ) ≠ 0 := by
      have h_ne_r : ((q 0 + q 3 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr h_pos_scale.ne'
      simpa using h_ne_r
    apply mul_left_cancel₀ h_ne
    rw [h_sos]
    have h_cast : (((q 0 + q 3)⁻¹ * (Complex.normSq A₀ + Complex.normSq A₁) : ℝ) : ℂ) =
        ((q 0 : ℂ) + (q 3 : ℂ))⁻¹ *
          ((Complex.normSq A₀ + Complex.normSq A₁ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h_cast, mul_inv_cancel_left₀ h_ne]
  change 0 ≤ Q
  rw [hQ_eq]
  have h_final : 0 ≤ (q 0 + q 3)⁻¹ * (Complex.normSq A₀ + Complex.normSq A₁) :=
    mul_nonneg (inv_nonneg.mpr h_pos_scale.le) h_rhs_nn
  exact_mod_cast h_final

noncomputable def massiveDiracW (m : ℝ) (hm : 0 < m) :
    WightmanFamily (Fin 2 ⊕ Fin 2) :=
  massShellTwoPointW m (diracMassShellCoeff m) (diracMassShellCoeff_data hm)

noncomputable def massiveDiracTubeExtension (m : ℝ) (hm : 0 < m) :
    TubeExtension (massiveDiracW m hm) :=
  massShellTwoPointTubeExtension m hm (diracMassShellCoeff m)
    (diracMassShellCoeff_data hm)

noncomputable def massiveDiracS (m : ℝ) (hm : 0 < m) :
    SchwingerFamily (Fin 2 ⊕ Fin 2) :=
  massShellTwoPointS m hm (diracMassShellCoeff m) (diracMassShellCoeff_data hm)

theorem massiveDirac_forwardConeSpectrumCondition {m : ℝ} (hm : 0 < m) :
    ForwardConeSpectrumCondition (massiveDiracW m hm) :=
  massShellTwoPoint_forwardConeSpectrumCondition hm (diracMassShellCoeff_data hm)

theorem massiveDiracS_vacuumNormalized {m : ℝ} (hm : 0 < m) :
    OSVacuumNormalized (massiveDiracS m hm) :=
  massShellTwoPointS_vacuumNormalized m hm (diracMassShellCoeff m)
    (diracMassShellCoeff_data hm)

theorem massiveDiracTubeTranslationInvariant {m : ℝ} (hm : 0 < m) :
    TubeTranslationInvariant (massiveDiracTubeExtension m hm) :=
  massShellTwoPointTubeTranslationInvariant hm (diracMassShellCoeff_data hm)

theorem massiveDiracOSTranslationInvariant {m : ℝ} (hm : 0 < m) :
    OSTranslationInvariant (massiveDiracS m hm) :=
  massShellTwoPointOSTranslationInvariant hm (diracMassShellCoeff_data hm)

theorem massiveDiracTubeCovariant {m : ℝ} (hm : 0 < m) :
    TubeCovariant diracRep (massiveDiracTubeExtension m hm) :=
  massShellTwoPointTubeCovariant diracRep hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)

theorem massiveDiracPoincareCovariant {m : ℝ} (hm : 0 < m) :
    PoincareCovariant diracRep (massiveDiracW m hm) :=
  massShellTwoPointPoincareCovariant diracRep hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)

theorem massiveDiracTubeWickHermiticity {m : ℝ} (hm : 0 < m) :
    TubeWickHermiticity diracStarStructure (massiveDiracTubeExtension m hm) :=
  massShellTwoPointTubeWickHermiticity diracStarStructure hm
    (diracMassShellCoeff_data hm) (diracMassShellCoeff_herm m)

theorem massiveDiracOSHermiticity {m : ℝ} (hm : 0 < m) :
    OSHermiticity diracStarStructure (massiveDiracS m hm) :=
  massShellTwoPointOSHermiticity diracStarStructure hm
    (diracMassShellCoeff_data hm) (diracMassShellCoeff_herm m)

theorem massiveDiracTubePCT {m : ℝ} (hm : 0 < m) :
    TubePCT (-1) diracRep (massiveDiracTubeExtension m hm) :=
  massShellTwoPointTubePCT diracRep hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_pct m)

theorem massiveDiracWightmanPCT {m : ℝ} (hm : 0 < m) :
    WightmanPCT (-1) diracRep (massiveDiracW m hm) :=
  massShellTwoPointWightmanPCT diracRep hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_pct m)

theorem massiveDiracWeakLocality {m : ℝ} (hm : 0 < m) :
    WeakLocality (-1) (massiveDiracW m hm) :=
  massShellTwoPointWeakLocality diracRep hm
    (diracMassShellCoeff_data hm) (diracMassShellCoeff_lorentz m)
    (diracMassShellCoeff_pct m)

def finOneFunEquiv (α : Type*) : (Fin 1 → α) ≃ α where
  toFun f := f 0
  invFun a _ := a
  left_inv f := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl

lemma sum_fin_one_fun {κ : Type*} [Fintype κ] (G : (Fin 1 → κ) → ℂ) :
    (∑ α : Fin 1 → κ, G α) = ∑ a : κ, G (fun _ => a) :=
  ((finOneFunEquiv κ).symm.sum_comp G).symm

lemma sum_prod_diracStarStructure_C_mul (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2)
    (K : (Fin n → Fin 2 ⊕ Fin 2) → ℂ) :
    (∑ β : Fin n → Fin 2 ⊕ Fin 2,
      (∏ i : Fin n, diracStarStructure.C (α i) (β i)) * K β) =
      K (Sum.swap ∘ α) := by
  dsimp [diracStarStructure]
  exact sum_prod_chiralDoubleStarStructure_C_mul leftWeylRep leftWeylRep_hasRealConj n α K

theorem massiveDiracOneParticlePositivity {m : ℝ} (hm : 0 < m) :
    OneParticlePositivity diracStarStructure (massiveDiracW m hm) := by
  intro N hN F G hG
  have h_zero_term :
      0 ≤ ∑ α : Fin 0 → Fin 2 ⊕ Fin 2, ∑ α' : Fin 0 → Fin 2 ⊕ Fin 2,
        ∑ β : Fin 0 → Fin 2 ⊕ Fin 2,
          (∏ i, diracStarStructure.C (α i) (β i)) *
            massiveDiracW m hm 0 (Fin.append (β ∘ Fin.rev) α') (G 0 0 α α') := by
    simp only [Fintype.sum_unique, massiveDiracW, massShellTwoPointW_zero_apply,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have hL0 : (fun i : Fin 0 => (0 : Fin 0 → Fin 4 → ℝ) (Fin.castAdd 0 (Fin.rev i))) = 0 :=
      Subsingleton.elim _ _
    have hR0 : (fun i : Fin 0 => (0 : Fin 0 → Fin 4 → ℝ) (Fin.natAdd 0 i)) = 0 :=
      Subsingleton.elim _ _
    rw [hG, hL0, hR0, mul_comm, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _
  interval_cases N
  · simpa [Finset.range_one] using h_zero_term
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h01 :
        (∑ α : Fin 0 → Fin 2 ⊕ Fin 2, ∑ α' : Fin 1 → Fin 2 ⊕ Fin 2,
          ∑ β : Fin 0 → Fin 2 ⊕ Fin 2,
            (∏ i, diracStarStructure.C (α i) (β i)) *
              massiveDiracW m hm 1 (Fin.append (β ∘ Fin.rev) α') (G 0 1 α α')) = 0 := by
      simp [massiveDiracW]
    have h10 :
        (∑ α : Fin 1 → Fin 2 ⊕ Fin 2, ∑ α' : Fin 0 → Fin 2 ⊕ Fin 2,
          ∑ β : Fin 1 → Fin 2 ⊕ Fin 2,
            (∏ i, diracStarStructure.C (α i) (β i)) *
              massiveDiracW m hm 1 (Fin.append (β ∘ Fin.rev) α') (G 1 0 α α')) = 0 := by
      simp [massiveDiracW]
    have h11 :
        0 ≤ ∑ α : Fin 1 → Fin 2 ⊕ Fin 2, ∑ α' : Fin 1 → Fin 2 ⊕ Fin 2,
          ∑ β : Fin 1 → Fin 2 ⊕ Fin 2,
            (∏ i, diracStarStructure.C (α i) (β i)) *
              massiveDiracW m hm 2 (Fin.append (β ∘ Fin.rev) α') (G 1 1 α α') := by
      have h_sum_β : ∀ (α α' : Fin 1 → Fin 2 ⊕ Fin 2),
          (∑ β : Fin 1 → Fin 2 ⊕ Fin 2,
            (∏ i, diracStarStructure.C (α i) (β i)) *
              massiveDiracW m hm 2 (Fin.append (β ∘ Fin.rev) α') (G 1 1 α α')) =
          massiveDiracW m hm 2
            (Fin.append ((Sum.swap ∘ α) ∘ Fin.rev) α') (G 1 1 α α') :=
        fun α α' => sum_prod_diracStarStructure_C_mul 1 α _
      simp_rw [h_sum_β]
      rw [sum_fin_one_fun]
      simp_rw [sum_fin_one_fun]
      have h_app : ∀ γ γ' : Fin 2 ⊕ Fin 2,
          Fin.append (((Sum.swap ∘ fun _ : Fin 1 => γ) ∘ Fin.rev)) (fun _ : Fin 1 => γ') =
            ![Sum.swap γ, γ'] := by
        intro γ γ'
        ext i
        fin_cases i <;> rfl
      simp_rw [h_app, massiveDiracW, massShellTwoPointW_two_apply]
      have h_swap_sum :
          (∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
            ∫ p : Fin 3 → ℝ,
              massShellWeight m (diracMassShellCoeff m) ![Sum.swap γ, γ'] p *
                minkowskiFourier (G 1 1 (fun _ => γ) (fun _ => γ'))
                  (twoPointMomentum (massShellVec m p))) =
          ∫ p : Fin 3 → ℝ, ∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
            massShellWeight m (diracMassShellCoeff m) ![Sum.swap γ, γ'] p *
              minkowskiFourier (G 1 1 (fun _ => γ) (fun _ => γ'))
                (twoPointMomentum (massShellVec m p)) := by
        have h_in : ∀ γ : Fin 2 ⊕ Fin 2,
            (∑ γ' : Fin 2 ⊕ Fin 2,
              ∫ p : Fin 3 → ℝ,
                massShellWeight m (diracMassShellCoeff m) ![Sum.swap γ, γ'] p *
                  minkowskiFourier (G 1 1 (fun _ => γ) (fun _ => γ'))
                    (twoPointMomentum (massShellVec m p))) =
            ∫ p : Fin 3 → ℝ, ∑ γ' : Fin 2 ⊕ Fin 2,
              massShellWeight m (diracMassShellCoeff m) ![Sum.swap γ, γ'] p *
                minkowskiFourier (G 1 1 (fun _ => γ) (fun _ => γ'))
                  (twoPointMomentum (massShellVec m p)) :=
          fun γ => (integral_finsetSum Finset.univ (fun γ' _ =>
            integrable_massShellWeight_mul_minkowskiFourier
              (diracMassShellCoeff_data hm) ![Sum.swap γ, γ']
              (G 1 1 (fun _ => γ) (fun _ => γ')))).symm
        rw [Finset.sum_congr rfl (fun γ _ => h_in γ),
            ← integral_finsetSum Finset.univ (fun γ _ =>
              integrable_finsetSum Finset.univ (fun γ' _ =>
                integrable_massShellWeight_mul_minkowskiFourier
                  (diracMassShellCoeff_data hm) ![Sum.swap γ, γ']
                  (G 1 1 (fun _ => γ) (fun _ => γ'))))]
      rw [h_swap_sum]
      refine complex_integral_nonneg
        (integrable_finsetSum Finset.univ (fun γ _ =>
          integrable_finsetSum Finset.univ (fun γ' _ =>
            integrable_massShellWeight_mul_minkowskiFourier
              (diracMassShellCoeff_data hm) ![Sum.swap γ, γ']
              (G 1 1 (fun _ => γ) (fun _ => γ')))))
        (fun p => ?_)
      dsimp only [massShellWeight]
      have h_factor :
          (∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
            (((2 * massShellEnergy m p)⁻¹ : ℂ) *
              diracMassShellCoeff m ![Sum.swap γ, γ'] (massShellVec m p)) *
              minkowskiFourier (G 1 1 (fun _ => γ) (fun _ => γ'))
                (twoPointMomentum (massShellVec m p))) =
          ((2 * massShellEnergy m p)⁻¹ : ℂ) *
            ∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
              (starRingEnd ℂ)
                (minkowskiFourier (F 1 (fun _ => γ)) (fun _ => -massShellVec m p)) *
                diracMassShellCoeff m ![Sum.swap γ, γ'] (massShellVec m p) *
                minkowskiFourier (F 1 (fun _ => γ')) (fun _ => -massShellVec m p) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun γ' _ => ?_))
        rw [minkowskiFourier_split_one_one_twoPointMomentum (massShellVec m p)
          (F 1 (fun _ => γ)) (F 1 (fun _ => γ'))
          (G 1 1 (fun _ => γ) (fun _ => γ'))
          (hG 1 1 (fun _ => γ) (fun _ => γ'))]
        ring
      rw [h_factor]
      have h_inv_nn : (0 : ℂ) ≤ ((2 * massShellEnergy m p)⁻¹ : ℂ) := by
        have h_real : 0 ≤ (2 * massShellEnergy m p)⁻¹ :=
          inv_nonneg.mpr (mul_pos zero_lt_two (massShellEnergy_pos hm p)).le
        exact_mod_cast h_real
      exact mul_nonneg h_inv_nn (diracMassShellCoeff_quad_nonneg hm p
        (fun γ => minkowskiFourier (F 1 (fun _ => γ)) (fun _ => -massShellVec m p)))
    rw [h01, h10, add_zero]
    exact add_nonneg h_zero_term (add_nonneg le_rfl h11)

theorem massiveDiracW_twoPoint_inl_inr_zero_ne_zero {m : ℝ} (hm : 0 < m) :
    massiveDiracW m hm 2 ![Sum.inl 0, Sum.inr 0] ≠ 0 := by
  refine (massShellTwoPoint_nondeg_and_not_zeroMomentum hm
    (diracMassShellCoeff_data hm) ![Sum.inl 0, Sum.inr 0]
    ((continuous_massShellEnergy m).add (continuous_apply 2))
    (massShellEnergy_add_third_pos hm) (fun p => ?_)).1
  simp [diracMassShellCoeff, massShellVec]

theorem massiveDiracW_twoPoint_nondegenerate {m : ℝ} (hm : 0 < m) :
    ∃ β : Fin 2 → Fin 2 ⊕ Fin 2, massiveDiracW m hm 2 β ≠ 0 :=
  ⟨![Sum.inl 0, Sum.inr 0], massiveDiracW_twoPoint_inl_inr_zero_ne_zero hm⟩

theorem not_zeroMomentumSpectrumCondition_massiveDiracW {m : ℝ} (hm : 0 < m) :
    ¬ ZeroMomentumSpectrumCondition (massiveDiracW m hm) := by
  refine (massShellTwoPoint_nondeg_and_not_zeroMomentum hm
    (diracMassShellCoeff_data hm) ![Sum.inl 0, Sum.inr 0]
    ((continuous_massShellEnergy m).add (continuous_apply 2))
    (massShellEnergy_add_third_pos hm) (fun p => ?_)).2
  simp [diracMassShellCoeff, massShellVec]

theorem massiveDirac_spin_statistics {m : ℝ} (hm : 0 < m) {η : ℂ}
    (hloc : WeakLocality η (massiveDiracW m hm)) :
    η = -1 :=
  spin_statistics_of_tubePCT_and_weakLocality diracRep (massiveDiracW m hm)
    (massiveDiracTubeExtension m hm) (massiveDiracTubeCovariant hm)
    (massiveDiracTubePCT hm) hloc (massiveDiracW_twoPoint_nondegenerate hm)

theorem not_bosonic_weakLocality_massiveDiracW {m : ℝ} (hm : 0 < m) :
    ¬ WeakLocality 1 (massiveDiracW m hm) := by
  intro hbos
  have h := massiveDirac_spin_statistics hm hbos
  norm_num at h

theorem massiveDirac_master {m : ℝ} (hm : 0 < m) :
    ForwardConeSpectrumCondition (massiveDiracW m hm) ∧
    ¬ ZeroMomentumSpectrumCondition (massiveDiracW m hm) ∧
    (∃ β : Fin 2 → Fin 2 ⊕ Fin 2, massiveDiracW m hm 2 β ≠ 0) ∧
    PoincareCovariant diracRep (massiveDiracW m hm) ∧
    TubeCovariant diracRep (massiveDiracTubeExtension m hm) ∧
    TubeTranslationInvariant (massiveDiracTubeExtension m hm) ∧
    TubeWickHermiticity diracStarStructure (massiveDiracTubeExtension m hm) ∧
    TubePCT (-1) diracRep (massiveDiracTubeExtension m hm) ∧
    WightmanPCT (-1) diracRep (massiveDiracW m hm) ∧
    WeakLocality (-1) (massiveDiracW m hm) ∧
    OneParticlePositivity diracStarStructure (massiveDiracW m hm) ∧
    (∀ η : ℂ, WeakLocality η (massiveDiracW m hm) → η = -1) :=
  ⟨massiveDirac_forwardConeSpectrumCondition hm,
   not_zeroMomentumSpectrumCondition_massiveDiracW hm,
   massiveDiracW_twoPoint_nondegenerate hm,
   massiveDiracPoincareCovariant hm,
   massiveDiracTubeCovariant hm,
   massiveDiracTubeTranslationInvariant hm,
   massiveDiracTubeWickHermiticity hm,
   massiveDiracTubePCT hm,
   massiveDiracWightmanPCT hm,
   massiveDiracWeakLocality hm,
   massiveDiracOneParticlePositivity hm,
   fun _ hloc => massiveDirac_spin_statistics hm hloc⟩

theorem osDampedFieldBounded_of_vacS {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hD : D.𝒮 = vacS) :
    OSDampedFieldBounded D := by
  refine ⟨0, 0, le_rfl, fun α₀ x_sp ε hε Ψ => ?_⟩
  have h_vac_coeff : (osPrependShiftLM D α₀ x_sp ε hε Ψ).toFinsupp (osVacuumConfig ι) = 0 := by
    let ev0 : OSPreHilbertSpace D →ₗ[ℂ] ℂ :=
      { toFun := fun u => u.toFinsupp (osVacuumConfig ι)
        map_add' := fun u v => rfl
        map_smul' := fun c u => rfl }
    change ev0 (osPrependShiftLM D α₀ x_sp ε hε Ψ) = 0
    conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
    rw [map_finsuppSum, map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_eq_zero (fun A _ => ?_)
    dsimp only
    rw [LinearMap.map_smul, LinearMap.map_smul]
    unfold osPrependShiftLM osFieldPrependLM osTimeShiftLM
    rw [LinearMap.comp_apply, osLiftConfigMap_osBasisPre, osLiftConfigMap_osBasisPre]
    have hne : osFieldPrependConfig α₀ (euclidTimeVec ε + euclidSpatialVec x_sp)
        (time_pos_euclidTimeVec_add_spatial hε x_sp)
        (osConfigTimeShift ε hε.le A) ≠ osVacuumConfig ι := by
      rw [Ne, osConfig_eq_osVacuumConfig_iff]
      exact Nat.succ_ne_zero A.1
    change Ψ.toFinsupp A *
      (Finsupp.single _ (1 : ℂ)) (osVacuumConfig ι) = 0
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  have h_sq0 : ‖osPrependShiftLM D α₀ x_sp ε hε Ψ‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (osPreInner S D.𝒮
      (osPrependShiftLM D α₀ x_sp ε hε Ψ).toFinsupp
      (osPrependShiftLM D α₀ x_sp ε hε Ψ).toFinsupp).re = 0
    rw [hD, osPreInner_vacS, h_vac_coeff, mul_zero, Complex.zero_re]
  have h_z : ‖osPrependShiftLM D α₀ x_sp ε hε Ψ‖ = 0 :=
    sq_eq_zero_iff.mp h_sq0
  rw [h_z, pow_zero, mul_one, zero_mul]

theorem vacOSDampedFieldBounded (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) :
    OSDampedFieldBounded (vacOSAxioms R S η).toReflectionPositiveData :=
  osDampedFieldBounded_of_vacS (vacOSAxioms R S η).toReflectionPositiveData rfl

theorem twoModeOSDampedFieldBounded {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (r₁ r₂ : ℝ) :
    OSDampedFieldBounded (twoModeOSAxioms hw₁ hw₂ r₁ r₂).toReflectionPositiveData := by
  let D := (twoModeOSAxioms hw₁ hw₂ r₁ r₂).toReflectionPositiveData
  let M : ℝ := max |r₁| |r₂|
  refine ⟨M, 0, by positivity, fun α₀ x_sp ε hε Ψ => ?_⟩
  rw [pow_zero, mul_one]
  let f : OSConfig Unit → OSConfig Unit := fun A =>
    osFieldPrependConfig α₀ (euclidTimeVec ε + euclidSpatialVec x_sp)
      (by simp [euclidTimeVec, euclidSpatialVec, hε])
      (osConfigTimeShift ε hε.le A)
  have hf_len : ∀ A : OSConfig Unit, osConfigLen (f A) = osConfigLen A + 1 := fun _ => rfl
  have h_norm_sq : ∀ Φ : OSPreHilbertSpace D,
      ‖Φ‖ ^ 2 = w₁ * Complex.normSq (∑ a ∈ Φ.toFinsupp.support,
          (r₁ : ℂ) ^ osConfigLen a * Φ.toFinsupp a) +
        w₂ * Complex.normSq (∑ a ∈ Φ.toFinsupp.support,
          (r₂ : ℂ) ^ osConfigLen a * Φ.toFinsupp a) := by
    intro Φ
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (osPreInner trivialStarStructure (momentS (twoModeMoment w₁ w₂ r₁ r₂))
      Φ.toFinsupp Φ.toFinsupp).re = _
    unfold osPreInner Finsupp.sum
    simp_rw [osKernel_trivialStarStructure_momentS, twoModeMoment_add]
    have h_sp : ∀ a b : OSConfig Unit,
        star (Φ.toFinsupp a) * Φ.toFinsupp b *
          ((w₁ : ℂ) * ((r₁ : ℂ) ^ osConfigLen a * (r₁ : ℂ) ^ osConfigLen b) +
           (w₂ : ℂ) * ((r₂ : ℂ) ^ osConfigLen a * (r₂ : ℂ) ^ osConfigLen b)) =
        (w₁ : ℂ) * ((starRingEnd ℂ) (Φ.toFinsupp a) * Φ.toFinsupp b *
          ((r₁ : ℂ) ^ osConfigLen a * (r₁ : ℂ) ^ osConfigLen b)) +
        (w₂ : ℂ) * ((starRingEnd ℂ) (Φ.toFinsupp a) * Φ.toFinsupp b *
          ((r₂ : ℂ) ^ osConfigLen a * (r₂ : ℂ) ^ osConfigLen b)) := by
      intro a b
      change (starRingEnd ℂ) (Φ.toFinsupp a) * Φ.toFinsupp b * _ = _
      ring
    simp_rw [h_sp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_star_mul_pow_eq_normSq Φ.toFinsupp.support Φ.toFinsupp osConfigLen r₁,
        sum_star_mul_pow_eq_normSq Φ.toFinsupp.support Φ.toFinsupp osConfigLen r₂]
    norm_cast
  have h_sum_shift : ∀ r : ℝ,
      (∑ b ∈ (osPrependShiftLM D α₀ x_sp ε hε Ψ).toFinsupp.support,
        (r : ℂ) ^ osConfigLen b * (osPrependShiftLM D α₀ x_sp ε hε Ψ).toFinsupp b) =
      (r : ℂ) * ∑ a ∈ Ψ.toFinsupp.support, (r : ℂ) ^ osConfigLen a * Ψ.toFinsupp a := by
    intro r
    let Lr : OSPreHilbertSpace D →ₗ[ℂ] ℂ :=
      { toFun := fun Φ => Φ.toFinsupp.sum (fun a c => (r : ℂ) ^ osConfigLen a * c)
        map_add' := fun u v =>
          Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)
        map_smul' := fun c u => by
          rw [RingHom.id_apply]
          change (c • u.toFinsupp).sum (fun a d => (r : ℂ) ^ osConfigLen a * d) =
            c * u.toFinsupp.sum (fun a d => (r : ℂ) ^ osConfigLen a * d)
          rw [Finsupp.sum_smul_index' (fun _ => mul_zero _), Finsupp.mul_sum]
          refine Finsupp.sum_congr (fun a _ => ?_)
          dsimp
          ring }
    have hL_basis : ∀ A : OSConfig Unit,
        Lr (osPrependShiftLM D α₀ x_sp ε hε (osBasisPre D A)) =
          (r : ℂ) * Lr (osBasisPre D A) := by
      intro A
      unfold osPrependShiftLM osFieldPrependLM osTimeShiftLM
      rw [LinearMap.comp_apply, osLiftConfigMap_osBasisPre, osLiftConfigMap_osBasisPre]
      change (Finsupp.single (f A) (1 : ℂ)).sum (fun b c => (r : ℂ) ^ osConfigLen b * c) =
        (r : ℂ) * (Finsupp.single A (1 : ℂ)).sum (fun a c => (r : ℂ) ^ osConfigLen a * c)
      rw [Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _),
          hf_len A, pow_succ]
      ring
    have hL_eq : Lr (osPrependShiftLM D α₀ x_sp ε hε Ψ) = (r : ℂ) * Lr Ψ := by
      conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
      conv_rhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
      rw [map_finsuppSum, map_finsuppSum, map_finsuppSum, Finsupp.mul_sum]
      refine Finsupp.sum_congr (fun A _ => ?_)
      rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, hL_basis A]
      dsimp
      ring
    exact hL_eq
  have h_sq_le : ‖osPrependShiftLM D α₀ x_sp ε hε Ψ‖ ^ 2 ≤ (M * ‖Ψ‖) ^ 2 := by
    rw [h_norm_sq, mul_pow, h_norm_sq, h_sum_shift r₁, h_sum_shift r₂,
        map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
    have hr1 : r₁ * r₁ ≤ M ^ 2 := by
      have h1 : |r₁| ≤ M := le_max_left _ _
      have h2 := pow_le_pow_left₀ (abs_nonneg r₁) h1 2
      rwa [sq_abs, sq] at h2
    have hr2 : r₂ * r₂ ≤ M ^ 2 := by
      have h1 : |r₂| ≤ M := le_max_right _ _
      have h2 := pow_le_pow_left₀ (abs_nonneg r₂) h1 2
      rwa [sq_abs, sq] at h2
    have h_t1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr1 (Complex.normSq_nonneg
        (∑ a ∈ Ψ.toFinsupp.support, (r₁ : ℂ) ^ osConfigLen a * Ψ.toFinsupp a))) hw₁
    have h_t2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr2 (Complex.normSq_nonneg
        (∑ a ∈ Ψ.toFinsupp.support, (r₂ : ℂ) ^ osConfigLen a * Ψ.toFinsupp a))) hw₂
    linarith
  exact le_of_sq_le_sq h_sq_le (mul_nonneg (by positivity) (norm_nonneg Ψ))

theorem coherentOSDampedFieldBounded (r : ℝ) :
    OSDampedFieldBounded (coherentOSReconstructedWightman r).osData :=
  twoModeOSDampedFieldBounded zero_le_one le_rfl r 0

theorem z2FreeOSDampedFieldBounded :
    OSDampedFieldBounded z2FreeOSData :=
  twoModeOSDampedFieldBounded (by positivity) (by positivity) 1 (-1)

end
end QFT
