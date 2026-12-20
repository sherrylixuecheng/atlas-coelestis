import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.LinearGrowthBounds

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem vladimirovFromTube_spectrumCondition {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (htrans : TubeTranslationInvariant (vladimirovFromTubeExtension h_ana h_growth)) :
    SpectrumCondition (vladimirovFromTubeWightmanFamily h_ana h_growth) := by
  let W := vladimirovFromTubeWightmanFamily h_ana h_growth
  have hW_trans : WightmanTranslationInvariant W :=
    wightmanTranslationInvariant_of_tubeTranslationInvariant
      (vladimirovFromTubeExtension h_ana h_growth) htrans
  rw [spectrumCondition_iff_tsupport]
  intro n α f h_disj
  let g_full : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := minkowskiFourierCLM n f
  have hf_eq : f = invMinkowskiFourierCLM n g_full :=
    (invMinkowskiFourierCLM_minkowskiFourierCLM n f).symm
  have h_loc_ball : ∀ q : Fin n → Fin 4 → ℝ, q ∉ spectralRegion n →
      ∃ r_q : ℝ, 0 < r_q ∧ ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
        tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q r_q →
        W n α (invMinkowskiFourierCLM n g) = 0 := by
    intro q hq_not
    by_cases h_sum : ∑ i : Fin n, q i = 0
    · have h_ex : ∃ m : Fin n, partial_sum_p n q m ∉ closure forward_light_cone := by
        by_contra h_all
        push Not at h_all
        exact hq_not ⟨h_sum, h_all⟩
      obtain ⟨m, hm⟩ := h_ex
      exact vladimirovFromTubeVal_invFourier_eq_zero_of_ball_cone h_ana h_growth n α h_sum m hm
    · obtain ⟨r_q, hrq_pos, hrq⟩ := exists_div_exp_sub_one_schwartz n h_sum
      refine ⟨r_q, hrq_pos, fun g hg => ?_⟩
      obtain ⟨a, h, hh_eq⟩ := hrq g hg
      rw [hh_eq, map_sub]
      have h_tr := hW_trans n α a (invMinkowskiFourierCLM n h)
        (schwartzDiagTranslateN n a (invMinkowskiFourierCLM n h))
        (schwartzDiagTranslateN_shift n a (invMinkowskiFourierCLM n h))
      exact sub_eq_zero.mpr h_tr
  have h_compact : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ) →
      Disjoint (tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)) (spectralRegion n) →
      W n α (invMinkowskiFourierCLM n g) = 0 := by
    intro g hg_comp hg_disj
    let K := tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ)
    have hK_comp : IsCompact K := hg_comp
    have hK_not : ∀ q ∈ K, q ∉ spectralRegion n :=
      fun q hqK hqS => Set.disjoint_left.mp hg_disj hqK hqS
    let r_fn : K → ℝ := fun q => (h_loc_ball q.1 (hK_not q.1 q.2)).choose
    have hr_pos : ∀ q : K, 0 < r_fn q :=
      fun q => (h_loc_ball q.1 (hK_not q.1 q.2)).choose_spec.1
    have hr_van : ∀ (q : K) (u : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Metric.ball q.1 (r_fn q) →
        W n α (invMinkowskiFourierCLM n u) = 0 :=
      fun q => (h_loc_ball q.1 (hK_not q.1 q.2)).choose_spec.2
    have h_cov : K ⊆ ⋃ q : K, Metric.ball q.1 (r_fn q / 3) := by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (by linarith [hr_pos ⟨p, hp⟩])⟩
    obtain ⟨t_fin, ht_cov⟩ := hK_comp.elim_finite_subcover
      (fun q : K => Metric.ball q.1 (r_fn q / 3))
      (fun _ => Metric.isOpen_ball) h_cov
    suffices h_ind : ∀ (S : Finset K) (u : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
        tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
          (⋃ q ∈ S, Metric.ball q.1 (r_fn q / 3)) →
        W n α (invMinkowskiFourierCLM n u) = 0 from h_ind t_fin g ht_cov
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu
      have hu0 : u = 0 := by
        ext p
        by_contra hne
        have hp_mem : p ∈ tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) :=
          subset_tsupport _ (Function.mem_support.mpr hne)
        have hp_emp := hu hp_mem
        simp at hp_emp
      rw [hu0, map_zero, map_zero]
    | @insert q₀ S hq₀ ih =>
      intro u hu
      let b : ContDiffBump q₀.1 :=
        { rIn := r_fn q₀ / 3
          rOut := r_fn q₀ / 2
          rIn_pos := by linarith [hr_pos q₀]
          rIn_lt_rOut := by linarith [hr_pos q₀] }
      let b_c : (Fin n → Fin 4 → ℝ) → ℂ := fun p => (b p : ℂ)
      have hb_comp : HasCompactSupport b_c :=
        b.hasCompactSupport.comp_left Complex.ofReal_zero
      have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b_c :=
        Complex.ofRealCLM.contDiff.comp b.contDiff
      let b_sch : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := hb_comp.toSchwartzMap hb_sm
      let u₁ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := SchwartzMap.smulLeftCLM ℂ b_sch u
      let u₂ : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := u - u₁
      have hu_decomp : u = u₁ + u₂ := (add_sub_cancel u₁ u).symm
      have hu₁_supp : tsupport (u₁ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
          Metric.ball q₀.1 (r_fn q₀) := by
        have h1 : tsupport (u₁ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
            tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) ∩
              tsupport (b_sch : (Fin n → Fin 4 → ℝ) → ℂ) :=
          SchwartzMap.tsupport_smulLeftCLM_subset b_sch u
        intro p hp
        have hp_b : p ∈ tsupport b_c := (h1 hp).2
        have h_b_sub : Function.support b_c ⊆ Metric.closedBall q₀.1 (r_fn q₀ / 2) := by
          intro x hx
          rw [Function.mem_support] at hx
          by_contra hx_out
          rw [Metric.mem_closedBall, not_le] at hx_out
          have hb0 : b x = 0 := b.zero_of_le_dist hx_out.le
          exact hx (by dsimp [b_c]; rw [hb0, Complex.ofReal_zero])
        have hp_cb : p ∈ Metric.closedBall q₀.1 (r_fn q₀ / 2) :=
          closure_minimal h_b_sub Metric.isClosed_closedBall hp_b
        exact Metric.closedBall_subset_ball (by linarith [hr_pos q₀]) hp_cb
      have hu₂_supp : tsupport (u₂ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
          ⋃ q ∈ S, Metric.ball q.1 (r_fn q / 3) := by
        have h_supp_u2 : Function.support (u₂ : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
            tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) \
              Metric.ball q₀.1 (r_fn q₀ / 3) := by
          intro p hp
          rw [Function.mem_support] at hp
          refine ⟨?_, ?_⟩
          · by_contra h_not
            have hu0 : u p = 0 := by
              by_contra hne
              exact h_not (subset_tsupport _ (Function.mem_support.mpr hne))
            have hu10 : u₁ p = 0 := by
              dsimp [u₁]
              rw [SchwartzMap.smulLeftCLM_apply_apply b_sch.hasTemperateGrowth,
                smul_eq_mul, hu0, mul_zero]
            exact hp (by dsimp [u₂]; rw [_root_.sub_apply, hu0, hu10, sub_zero])
          · intro hp_in
            have hb1 : b p = 1 :=
              b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp_in)
            have hu1_eq : u₁ p = u p := by
              dsimp [u₁]
              rw [SchwartzMap.smulLeftCLM_apply_apply b_sch.hasTemperateGrowth, smul_eq_mul]
              change (b p : ℂ) * u p = u p
              rw [hb1, Complex.ofReal_one, one_mul]
            exact hp (by dsimp [u₂]; rw [_root_.sub_apply, hu1_eq, sub_self])
        have h_closed_diff : IsClosed (tsupport (u : (Fin n → Fin 4 → ℝ) → ℂ) \
            Metric.ball q₀.1 (r_fn q₀ / 3)) :=
          (isClosed_tsupport _).sdiff Metric.isOpen_ball
        intro p hp
        obtain ⟨hp_u, hp_not_q0⟩ := closure_minimal h_supp_u2 h_closed_diff hp
        have hp_ins := hu hp_u
        rw [Finset.set_biUnion_insert, Set.mem_union] at hp_ins
        rcases hp_ins with hp_q0 | hp_S
        · exact False.elim (hp_not_q0 hp_q0)
        · exact hp_S
      rw [hu_decomp, map_add, map_add, hr_van q₀ u₁ hu₁_supp, ih u₂ hu₂_supp, add_zero]
  rw [hf_eq]
  have h_seq_tend : Tendsto
      (fun k : ℕ => W n α (invMinkowskiFourierCLM n (schwartzCutoffSeq n g_full k)))
      Filter.atTop (𝓝 (W n α (invMinkowskiFourierCLM n g_full))) :=
    ((W n α).continuous.comp (invMinkowskiFourierCLM n).continuous).tendsto g_full |>.comp
      (schwartzCutoffSeq_tendsto n g_full)
  have h_seq_zero : ∀ k : ℕ,
      W n α (invMinkowskiFourierCLM n (schwartzCutoffSeq n g_full k)) = 0 := by
    intro k
    refine h_compact (schwartzCutoffSeq n g_full k)
      (schwartzCutoffSeq_hasCompactSupport n g_full k) ?_
    have h_sub : tsupport (schwartzCutoffSeq n g_full k : (Fin n → Fin 4 → ℝ) → ℂ) ⊆
        tsupport (g_full : (Fin n → Fin 4 → ℝ) → ℂ) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro p hp
      rw [Function.mem_support, schwartzCutoffSeq_apply] at hp
      exact subset_tsupport _ (Function.mem_support.mpr fun hg0 => hp (by rw [hg0, mul_zero]))
    exact Set.disjoint_of_subset_left h_sub h_disj
  have h_ev0 : (fun k : ℕ => W n α (invMinkowskiFourierCLM n (schwartzCutoffSeq n g_full k))) =
      fun _ => (0 : ℂ) := funext h_seq_zero
  exact tendsto_nhds_unique h_seq_tend (h_ev0 ▸ tendsto_const_nhds)

theorem vladimirovFromTube_tubeTranslationInvariant {κ : Type*}
    {H : ∀ n : ℕ, (Fin n → κ) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (𝒮 : SchwingerFamily κ) (htrans : OSTranslationInvariant 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → κ) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = H n α (wickEmbedN n x)) :
    TubeTranslationInvariant (vladimirovFromTubeExtension h_ana h_growth) :=
  tubeTranslationInvariant_of_schwinger_eq_and_osTranslation
    (vladimirovFromTubeExtension h_ana h_growth) 𝒮 htrans h_schw

theorem vladimirovFromTube_poincareCovariant
    (R : HolomorphicLorentzRep ι)
    {H : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (𝒮 : SchwingerFamily ι) (htrans : OSTranslationInvariant 𝒮)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = H n α (wickEmbedN n x))
    (hcov : TubeCovariant R (vladimirovFromTubeExtension h_ana h_growth)) :
    PoincareCovariant R (vladimirovFromTubeWightmanFamily h_ana h_growth) :=
  poincareCovariant_of_tube_and_osTranslation R
    (vladimirovFromTubeExtension h_ana h_growth) 𝒮 htrans h_schw hcov

theorem vladimirovFromTube_tubePCT
    (R : HolomorphicLorentzRep ι) {η : ℂ}
    {H : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = H n α (wickEmbedN n x))
    (h_sym : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮 n α (-(x ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x) :
    TubePCT η R (vladimirovFromTubeExtension h_ana h_growth) :=
  tubePCT_of_schwinger_eq_and_osPCTSymmetry R
    (vladimirovFromTubeExtension h_ana h_growth) 𝒮 h_schw h_sym

theorem vladimirovFromTube_weakLocality
    (R : HolomorphicLorentzRep ι) {η : ℂ}
    {H : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = H n α (wickEmbedN n x))
    (h_sym : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n →
      𝒮 n α (-(x ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * 𝒮 n (β ∘ Fin.rev) x)
    (hcov : TubeCovariant R (vladimirovFromTubeExtension h_ana h_growth)) :
    WeakLocality η (vladimirovFromTubeWightmanFamily h_ana h_growth) :=
  weakLocality_of_tubePCT R (vladimirovFromTubeWightmanFamily h_ana h_growth)
    (vladimirovFromTubeExtension h_ana h_growth) hcov
    (vladimirovFromTube_tubePCT R h_ana h_growth 𝒮 h_schw h_sym)

noncomputable def osWavepacket (k : ℕ) (y : posOrderedEuclidN k) :
    SchwartzMap (Fin k → Fin 4 → ℝ) ℂ :=
  osToWightmanTest k (wickEmbedN k y.val) (wickEmbedN_mem_posTubeN y.property)

noncomputable def osWavepacketSubmodule (k : ℕ) :
    Submodule ℂ (SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :=
  Submodule.span ℂ (Set.range (osWavepacket k))

lemma borchersConcatSchwartz_zero_left (j k : ℕ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k 0 g = 0 := by
  ext x
  simp [borchersConcatSchwartz_apply]

lemma borchersConcatSchwartz_zero_right (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k f 0 = 0 := by
  ext x
  simp [borchersConcatSchwartz_apply]

lemma borchersConcatSchwartz_add_left (j k : ℕ)
    (f₁ f₂ : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k (f₁ + f₂) g =
      borchersConcatSchwartz j k f₁ g + borchersConcatSchwartz j k f₂ g := by
  ext x
  simp [borchersConcatSchwartz_apply, add_mul]

lemma borchersConcatSchwartz_add_right (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g₁ g₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k f (g₁ + g₂) =
      borchersConcatSchwartz j k f g₁ + borchersConcatSchwartz j k f g₂ := by
  ext x
  simp [borchersConcatSchwartz_apply, mul_add]

lemma borchersConcatSchwartz_sub_left (j k : ℕ)
    (f₁ f₂ : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k (f₁ - f₂) g =
      borchersConcatSchwartz j k f₁ g - borchersConcatSchwartz j k f₂ g := by
  ext x
  simp [borchersConcatSchwartz_apply, sub_mul]

lemma borchersConcatSchwartz_sub_right (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g₁ g₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k f (g₁ - g₂) =
      borchersConcatSchwartz j k f g₁ - borchersConcatSchwartz j k f g₂ := by
  ext x
  simp [borchersConcatSchwartz_apply, mul_sub]

lemma borchersConcatSchwartz_smul_left (j k : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k (c • f) g =
      star c • borchersConcatSchwartz j k f g := by
  ext x
  simp only [borchersConcatSchwartz_apply, _root_.smul_apply, smul_eq_mul,
    map_mul, Complex.star_def]
  ring

lemma borchersConcatSchwartz_smul_right (j k : ℕ) (c : ℂ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k f (c • g) =
      c • borchersConcatSchwartz j k f g := by
  ext x
  simp only [borchersConcatSchwartz_apply, _root_.smul_apply, smul_eq_mul]
  ring

lemma borchersConcatSchwartz_sum_left {α_idx : Type*} (j k : ℕ)
    (s : Finset α_idx) (f : α_idx → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k (∑ a ∈ s, f a) g =
      ∑ a ∈ s, borchersConcatSchwartz j k (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, borchersConcatSchwartz_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, borchersConcatSchwartz_add_left, ih]

lemma borchersConcatSchwartz_sum_right {α_idx : Type*} (j k : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (s : Finset α_idx) (g : α_idx → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    borchersConcatSchwartz j k f (∑ b ∈ s, g b) =
      ∑ b ∈ s, borchersConcatSchwartz j k f (g b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, borchersConcatSchwartz_zero_right]
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, borchersConcatSchwartz_add_right, ih]

lemma tendsto_borchersConcatSchwartz_seq (j k : ℕ)
    {u : ℕ → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ}
    {v : ℕ → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ}
    {f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ}
    {g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ}
    (hu : Tendsto u Filter.atTop (𝓝 f))
    (hv : Tendsto v Filter.atTop (𝓝 g)) :
    Tendsto (fun n => borchersConcatSchwartz j k (u n) (v n))
      Filter.atTop (𝓝 (borchersConcatSchwartz j k f g)) := by
  have hu0 : Tendsto (fun n => u n - f) Filter.atTop (𝓝 0) := by
    simpa [sub_self] using hu.sub (tendsto_const_nhds (x := f))
  have hv0 : Tendsto (fun n => v n - g) Filter.atTop (𝓝 0) := by
    simpa [sub_self] using hv.sub (tendsto_const_nhds (x := g))
  have h_diff0 : Tendsto
      (fun n => borchersConcatSchwartz j k (u n) (v n) - borchersConcatSchwartz j k f g)
      Filter.atTop (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ (Fin (j + k) → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0]
    rintro ⟨l, m⟩ ε hε
    have hu_sem := fun l' m' =>
      ((schwartz_withSeminorms ℝ (Fin j → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0).mp hu0 (l', m')
    have hv_sem := fun l' m' =>
      ((schwartz_withSeminorms ℝ (Fin k → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0).mp hv0 (l', m')
    have h_v_lim : ∀ l' m', Tendsto (fun n => SchwartzMap.seminorm ℝ l' m' (v n))
        Filter.atTop (𝓝 (SchwartzMap.seminorm ℝ l' m' g)) := by
      intro l' m'
      have hc : Continuous (SchwartzMap.seminorm ℝ l' m' :
          SchwartzMap (Fin k → Fin 4 → ℝ) ℂ → ℝ) :=
        ((schwartz_withSeminorms ℝ (Fin k → Fin 4 → ℝ) ℂ).continuous_seminorm (l', m'))
      exact hc.tendsto g |>.comp hv
    let B₁ : ℕ → ℝ := fun n =>
      ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
        (SchwartzMap.seminorm ℝ l q (u n - f) * SchwartzMap.seminorm ℝ 0 (m - q) (v n) +
          SchwartzMap.seminorm ℝ 0 q (u n - f) * SchwartzMap.seminorm ℝ l (m - q) (v n))
    let B₂ : ℕ → ℝ := fun n =>
      ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) *
        (SchwartzMap.seminorm ℝ l q f * SchwartzMap.seminorm ℝ 0 (m - q) (v n - g) +
          SchwartzMap.seminorm ℝ 0 q f * SchwartzMap.seminorm ℝ l (m - q) (v n - g))
    have hB₁_lim : Tendsto B₁ Filter.atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range (m + 1))]
      refine tendsto_finsetSum _ fun q _ => ?_
      have h1 : Tendsto (fun n => SchwartzMap.seminorm ℝ l q (u n - f)) Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hu_sem l q δ hδ] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
        simpa [SchwartzMap.schwartzSeminormFamily_apply] using hn
      have h2 : Tendsto (fun n => SchwartzMap.seminorm ℝ 0 q (u n - f)) Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hu_sem 0 q δ hδ] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
        simpa [SchwartzMap.schwartzSeminormFamily_apply] using hn
      simpa using tendsto_const_nhds.mul
        ((h1.mul (h_v_lim 0 (m - q))).add (h2.mul (h_v_lim l (m - q))))
    have hB₂_lim : Tendsto B₂ Filter.atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.range (m + 1))]
      refine tendsto_finsetSum _ fun q _ => ?_
      have h1 : Tendsto (fun n => SchwartzMap.seminorm ℝ 0 (m - q) (v n - g))
          Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hv_sem 0 (m - q) δ hδ] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
        simpa [SchwartzMap.schwartzSeminormFamily_apply] using hn
      have h2 : Tendsto (fun n => SchwartzMap.seminorm ℝ l (m - q) (v n - g))
          Filter.atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hv_sem l (m - q) δ hδ] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
        simpa [SchwartzMap.schwartzSeminormFamily_apply] using hn
      simpa using tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2))
    have hB_lim : Tendsto (fun n => B₁ n + B₂ n) Filter.atTop (𝓝 0) := by
      simpa using hB₁_lim.add hB₂_lim
    filter_upwards [(tendsto_order.mp hB_lim).2 ε hε] with n hn
    rw [SchwartzMap.schwartzSeminormFamily_apply, sub_zero]
    have h_split : borchersConcatSchwartz j k (u n) (v n) - borchersConcatSchwartz j k f g =
        borchersConcatSchwartz j k (u n - f) (v n) +
          borchersConcatSchwartz j k f (v n - g) := by
      rw [borchersConcatSchwartz_sub_left, borchersConcatSchwartz_sub_right]
      abel
    rw [h_split]
    exact ((map_add_le_add _ _ _).trans
      (add_le_add (seminorm_borchersConcatSchwartz_le j k l m (u n - f) (v n))
        (seminorm_borchersConcatSchwartz_le j k l m f (v n - g)))).trans_lt hn
  simpa using h_diff0.add (tendsto_const_nhds (x := borchersConcatSchwartz j k f g))

theorem exists_fourier_eq_mem_closure_osWavepacketSubmodule (k : ℕ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    ∃ g_cut : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ,
      (∀ q ∈ tailOpenNhd k, minkowskiFourier g_cut q = minkowskiFourier g q) ∧
      g_cut ∈ closure (osWavepacketSubmodule k : Set (SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)) := by
  by_cases hk : 0 < k
  · have hn : ¬ (k + 1 ≤ 1) := by omega
    obtain ⟨f_lift, hf_lift⟩ := exists_zeroSumLift_schwartz k g
    let g_cut : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ :=
      invMinkowskiFourierCLM k
        (pullbackTailSchwartzCLM k (cone_limit_schwartz (k + 1) f_lift))
    refine ⟨g_cut, fun q hq => ?_, ?_⟩
    · dsimp [g_cut]
      rw [minkowskiFourier_invMinkowskiFourierCLM_all, pullbackTailSchwartzCLM_apply,
        cone_limit_schwartz_apply,
        coneSpectralCutoff_eq_one_of_mem_coneOpenNhd (k + 1) hq,
        Complex.ofReal_one, one_mul, hf_lift q]
    · by_contra h_not_cl
      have h_conv : Convex ℝ
          (closure (osWavepacketSubmodule k : Set (SchwartzMap (Fin k → Fin 4 → ℝ) ℂ))) :=
        ((osWavepacketSubmodule k).restrictScalars ℝ).convex.closure
      obtain ⟨φ, u_sep, h_lt_u, h_u_lt⟩ :=
        RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) h_conv isClosed_closure h_not_cl
      have hu_neg : u_sep < 0 := by
        have h0_mem : (0 : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) ∈
            closure (osWavepacketSubmodule k : Set _) :=
          subset_closure (Submodule.zero_mem _)
        have h0 := h_u_lt 0 h0_mem
        simpa using h0
      have hφ_van : ∀ y : posOrderedEuclidN k, φ (osWavepacket k y) = 0 := by
        intro y
        by_contra h_ne
        let c : ℂ := ((u_sep - 1 : ℝ) : ℂ) / φ (osWavepacket k y)
        have hc_mem : c • osWavepacket k y ∈ closure (osWavepacketSubmodule k : Set _) :=
          subset_closure (Submodule.smul_mem _ c (Submodule.subset_span ⟨y, rfl⟩))
        have h_ineq := h_u_lt (c • osWavepacket k y) hc_mem
        rw [map_smul, smul_eq_mul] at h_ineq
        have hc_mul : c * φ (osWavepacket k y) = ((u_sep - 1 : ℝ) : ℂ) :=
          div_mul_cancel₀ _ h_ne
        rw [hc_mul] at h_ineq
        change u_sep < (((u_sep - 1 : ℝ) : ℂ)).re at h_ineq
        rw [Complex.ofReal_re] at h_ineq
        linarith
      let T : SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
        φ.comp ((invMinkowskiFourierCLM k).comp (pullbackTailSchwartzCLM k))
      have hT_ana : AnalyticOn ℂ (fun w => T (cone_psi_schwartz_total (k + 1) hn w))
          (forward_tube_n (k + 1)) :=
        AnalyticOnNhd.analyticOn fun w hw => cone_psi_schwartz_analyticAt hn hw T
      have hT_euclid : ∀ x ∈ posOrderedEuclidN (k + 1),
          T (cone_psi_schwartz_total (k + 1) hn (wickEmbedN (k + 1) x)) = 0 := by
        intro x hx
        have hx_tube : wickEmbedN (k + 1) x ∈ forward_tube_n (k + 1) :=
          wickEmbedN_mem_forward_tube_n (k + 1) hx.2
        rw [cone_psi_schwartz_total_eq hn hx_tube]
        let y_diff : Fin k → Fin 4 → ℝ := fun u => x (Fin.succ u) - x 0
        have hy_diff : y_diff ∈ posOrderedEuclidN k := by
          refine ⟨fun u => ?_, fun u hu => ?_⟩
          · have hlt := orderedEuclidN_time_lt_of_lt hx.2 (Fin.succ_pos u)
            dsimp [y_diff]
            linarith
          · have hlt := hx.2 (Fin.succ u) (Nat.succ_lt_succ hu)
            have h_idx : (⟨(Fin.succ u).val + 1, Nat.succ_lt_succ hu⟩ : Fin (k + 1)) =
                Fin.succ ⟨u.val + 1, hu⟩ := Fin.ext rfl
            rw [h_idx] at hlt
            change x (Fin.succ u) 0 - x 0 0 < x (Fin.succ ⟨u.val + 1, hu⟩) 0 - x 0 0
            linarith
        have h_pull_eq : pullbackTailSchwartzCLM k
            (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube) =
            pullbackTailSchwartzCLM k
              (cone_psi_schwartz (k + 1) hn (posTubeExtendCLM k (wickEmbedN k y_diff))
                (wickEmbedN_mem_posTubeN hy_diff)) := by
          ext q
          change cone_psi (k + 1) (wickEmbedN (k + 1) x) (embedZeroSumMomentumCLM k q) =
            cone_psi (k + 1) (posTubeExtendCLM k (wickEmbedN k y_diff))
              (embedZeroSumMomentumCLM k q)
          unfold cone_psi
          refine congrArg
            (((coneSpectralCutoff (k + 1) (embedZeroSumMomentumCLM k q) : ℝ) : ℂ) * ·) ?_
          rw [vladimirov_kernel_embedZeroSumMomentum,
            vladimirov_kernel_posTubeExtend_embedZeroSumMomentum]
          have h_sub_w : (fun u : Fin k =>
              wickEmbedN (k + 1) x (Fin.succ u) - wickEmbedN (k + 1) x 0) =
              wickEmbedN k y_diff := by
            ext u μ
            by_cases hμ : μ = 0
            · subst hμ
              simp [wickEmbedN, wickEmbed, y_diff]
              ring
            · simp [wickEmbedN, wickEmbed, y_diff, hμ]
          rw [h_sub_w]
        have h_arg_eq : invMinkowskiFourierCLM k (pullbackTailSchwartzCLM k
            (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube)) =
            osWavepacket k ⟨y_diff, hy_diff⟩ := by
          unfold osWavepacket osToWightmanTest
          rw [dite_eq_left hk, h_pull_eq]
        have hT_def : T (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube) =
            φ (invMinkowskiFourierCLM k (pullbackTailSchwartzCLM k
              (cone_psi_schwartz (k + 1) hn (wickEmbedN (k + 1) x) hx_tube))) := rfl
        rw [hT_def, h_arg_eq]
        exact hφ_van ⟨y_diff, hy_diff⟩
      have hT_tube : ∀ w ∈ forward_tube_n (k + 1),
          T (cone_psi_schwartz_total (k + 1) hn w) = 0 :=
        analyticOn_forward_tube_eq_zero_of_posOrderedEuclidN_eq_zero (k + 1) hT_ana hT_euclid
      have hv : unit_time_vector ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
      have h_conv_zero : ∀ (t : ℝ) (ht : 0 < t),
          T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht) = 0 := by
        intro t ht
        rw [clm_conv_schwartz_eq_integral (k + 1) hn T f_lift unit_time_vector hv t ht]
        refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        have hw_mem := tubeApproach_mem_forward_tube_n (k + 1) x unit_time_vector hv t ht
        have h0 := hT_tube _ hw_mem
        rw [cone_psi_schwartz_total_eq hn hw_mem] at h0
        rw [h0, mul_zero]
        rfl
      have h_tend : Tendsto (fun t : ℝ =>
          if ht : 0 < t then T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht) else 0)
          (𝓝[>] 0) (𝓝 (T (cone_limit_schwartz (k + 1) f_lift))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨s, C_T, hCT_pos, hT_bound⟩ := schwartz_clm_bound (k + 1) T
        have h_each : ∀ km ∈ s, ∀ᶠ t : ℝ in 𝓝[>] 0,
            (if ht : 0 < t then
              (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ km)
                (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht -
                  cone_limit_schwartz (k + 1) f_lift)
            else 0) < ε / C_T := fun km _ =>
          (conv_schwartz_tendsto_limit (k + 1) hn f_lift unit_time_vector hv km).eventually
            (Iio_mem_nhds (div_pos hε hCT_pos))
        filter_upwards [self_mem_nhdsWithin, (Filter.eventually_all_finset s).mpr h_each]
          with t ht h_km
        have ht_pos : 0 < t := ht
        rw [dite_eq_left ht_pos, dist_eq_norm, ← map_sub]
        have h_sup_lt : (s.sup (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ))
            (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
              cone_limit_schwartz (k + 1) f_lift) < ε / C_T := by
          classical
          have h_sub : ∀ u : Finset (ℕ × ℕ), u ⊆ s →
              (u.sup (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ))
                (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
                  cone_limit_schwartz (k + 1) f_lift) < ε / C_T := by
            intro u
            induction u using Finset.induction_on with
            | empty =>
              intro _
              rw [Finset.sup_empty, Seminorm.bot_eq_zero, _root_.zero_apply]
              exact div_pos hε hCT_pos
            | @insert a u ha ih =>
              intro hu
              rw [Finset.sup_insert, Seminorm.sup_apply]
              have ha_lt := h_km a (hu (Finset.mem_insert_self a u))
              rw [dite_eq_left ht_pos] at ha_lt
              exact max_lt ha_lt (ih fun km hkm => hu (Finset.mem_insert_of_mem hkm))
          exact h_sub s fun _ h => h
        calc ‖T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
                cone_limit_schwartz (k + 1) f_lift)‖
            ≤ C_T * (s.sup (schwartzSeminormFamily ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ))
                (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht_pos -
                  cone_limit_schwartz (k + 1) f_lift) := hT_bound _
          _ < C_T * (ε / C_T) := mul_lt_mul_of_pos_left h_sup_lt hCT_pos
          _ = ε := mul_div_cancel₀ ε hCT_pos.ne'
      have h_ev0 : (fun t : ℝ =>
          if ht : 0 < t then
            T (conv_schwartz (k + 1) hn f_lift unit_time_vector hv t ht)
          else 0) = fun _ => (0 : ℂ) := by
        ext t
        split_ifs with ht
        · exact h_conv_zero t ht
        · rfl
      rw [h_ev0] at h_tend
      have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
      have h_lim0 : T (cone_limit_schwartz (k + 1) f_lift) = 0 :=
        tendsto_nhds_unique h_tend tendsto_const_nhds
      have hφ_gcut : φ g_cut = 0 := h_lim0
      rw [hφ_gcut, map_zero] at h_lt_u
      linarith
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨g, fun _ _ => rfl, subset_closure ?_⟩
    have hc_ne : momentumWavepacketSchwartz 0 0 0 ≠ 0 := by
      intro hc
      have h_int := integral_momentumWavepacketSchwartz_zero 0
      have h_fn0 : ∀ x : Fin 0 → Fin 4 → ℝ, momentumWavepacketSchwartz 0 0 x = 0 := fun x => by
        rw [Subsingleton.elim x 0, hc]
      have h_int0 : ∫ x : Fin 0 → Fin 4 → ℝ, momentumWavepacketSchwartz 0 0 x = 0 :=
        MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall h_fn0)
      rw [h_int0] at h_int
      exact zero_ne_one h_int
    let y₀ : posOrderedEuclidN 0 :=
      ⟨euclidOrderedBasePoint 0, euclidOrderedBasePoint_mem_posOrderedEuclidN 0⟩
    have hg_smul : g = (g 0 / momentumWavepacketSchwartz 0 0 0) • osWavepacket 0 y₀ := by
      change g = (g 0 / momentumWavepacketSchwartz 0 0 0) • momentumWavepacketSchwartz 0 0
      ext x
      rw [Subsingleton.elim x 0, _root_.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc_ne]
    rw [hg_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y₀, rfl⟩)

theorem positivity_of_osAxioms_and_tube
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    {W : WightmanFamily ι} (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    Positivity S W := by
  refine positivity_of_compactPositivity fun N F => ?_
  classical
  let D := hOS.toReflectionPositiveData
  have h_ex : ∀ (j : ℕ) (α : Fin j → ι),
      ∃ (g_cut : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
        (u : ℕ → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ),
        (∀ q ∈ tailOpenNhd j, minkowskiFourier g_cut q = minkowskiFourier (F j α).val q) ∧
        (∀ m : ℕ, u m ∈ osWavepacketSubmodule j) ∧
        Tendsto u Filter.atTop (𝓝 g_cut) := by
    intro j α
    obtain ⟨g_cut, hg_f, hg_cl⟩ := exists_fourier_eq_mem_closure_osWavepacketSubmodule j (F j α).val
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hg_cl
    exact ⟨g_cut, u, hg_f, hu_mem, hu_lim⟩
  let g_cut : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ :=
    fun j α => (h_ex j α).choose
  let u_seq : ∀ j : ℕ, (Fin j → ι) → ℕ → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ :=
    fun j α => (h_ex j α).choose_spec.choose
  have hg_fourier : ∀ (j : ℕ) (α : Fin j → ι) (q : Fin j → Fin 4 → ℝ),
      q ∈ tailOpenNhd j → minkowskiFourier (g_cut j α) q = minkowskiFourier (F j α).val q :=
    fun j α => (h_ex j α).choose_spec.choose_spec.1
  have hu_mem : ∀ (j : ℕ) (α : Fin j → ι) (m : ℕ), u_seq j α m ∈ osWavepacketSubmodule j :=
    fun j α => (h_ex j α).choose_spec.choose_spec.2.1
  have hu_lim : ∀ (j : ℕ) (α : Fin j → ι),
      Tendsto (u_seq j α) Filter.atTop (𝓝 (g_cut j α)) :=
    fun j α => (h_ex j α).choose_spec.choose_spec.2.2
  have h_term_eq : ∀ (j k : ℕ) (γ : Fin (j + k) → ι) (α : Fin j → ι) (α' : Fin k → ι),
      W (j + k) γ (wightmanConcatSchwartz j k (F j α) (F k α')) =
        W (j + k) γ (borchersConcatSchwartz j k (g_cut j α) (g_cut k α')) := by
    intro j k γ α α'
    rw [← borchersConcatSchwartz_eq_wightmanConcatSchwartz]
    let π_L : (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin j → Fin 4 → ℝ) :=
      -(concatProjLeftCLM j k)
    let π_R : (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) :=
      concatProjRightCLM j k
    let U := π_L ⁻¹' tailOpenNhd j ∩ π_R ⁻¹' tailOpenNhd k
    have hU_open : IsOpen U :=
      ((isOpen_tailOpenNhd j).preimage π_L.continuous).inter
        ((isOpen_tailOpenNhd k).preimage π_R.continuous)
    have hU_sub : spectralRegion (j + k) ⊆ U := fun p hp =>
      ⟨spectralRegion_subset_coneOpenNhd (j + 1)
        (embedZeroSumMomentum_left_mem_spectralRegion j k hp),
       spectralRegion_subset_coneOpenNhd (k + 1)
        (embedZeroSumMomentum_right_mem_spectralRegion j k hp)⟩
    refine W_eq_of_fourier_eq W hspec (j + k) γ
      (borchersConcatSchwartz j k (F j α).val (F k α').val)
      (borchersConcatSchwartz j k (g_cut j α) (g_cut k α'))
      U hU_open hU_sub fun p hp => ?_
    rw [minkowskiFourier_borchersProduct_eq j k (F j α).val (F k α').val _
        (borchersConcatSchwartz_apply j k _ _) p,
      minkowskiFourier_borchersProduct_eq j k (g_cut j α) (g_cut k α') _
        (borchersConcatSchwartz_apply j k _ _) p]
    have hL : (fun i => -p (Fin.castAdd k (Fin.rev i))) ∈ tailOpenNhd j := hp.1
    have hR : (fun i => p (Fin.natAdd j i)) ∈ tailOpenNhd k := hp.2
    rw [hg_fourier j α _ hL, hg_fourier k α' _ hR]
  let seq : ℕ → ℂ := fun m =>
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (borchersConcatSchwartz j k (u_seq j α m) (u_seq k α' m))
  let limVal : ℂ :=
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k (F j α) (F k α'))
  have h_tendsto : Tendsto seq Filter.atTop (𝓝 limVal) := by
    refine tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun k _ =>
        tendsto_finsetSum _ fun α _ =>
          tendsto_finsetSum _ fun α' _ =>
            tendsto_finsetSum _ fun β _ => ?_
    rw [h_term_eq j k (Fin.append (β ∘ Fin.rev) α') α α']
    have h_cat := tendsto_borchersConcatSchwartz_seq j k (hu_lim j α) (hu_lim k α')
    have h_W := (W (j + k) (Fin.append (β ∘ Fin.rev) α')).continuous.tendsto _ |>.comp h_cat
    exact tendsto_const_nhds.mul h_W
  have h_seq_nonneg : ∀ m : ℕ, 0 ≤ seq m := by
    intro m
    let c_fs : ∀ (j : ℕ) (α : Fin j → ι), posOrderedEuclidN j →₀ ℂ := fun j α =>
      (Finsupp.mem_span_range_iff_exists_finsupp.mp (hu_mem j α m)).choose
    have hc_sum : ∀ (j : ℕ) (α : Fin j → ι),
        (c_fs j α).sum (fun y c => c • osWavepacket j y) = u_seq j α m := fun j α =>
      (Finsupp.mem_span_range_iff_exists_finsupp.mp (hu_mem j α m)).choose_spec
    let cfg : ∀ (j : ℕ), (Fin j → ι) → posOrderedEuclidN j → OSConfig ι :=
      fun j α y => ⟨j, (α, y)⟩
    let Ψ_m : OSPreHilbertSpace D :=
      ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
        ∑ y ∈ (c_fs j α).support, (c_fs j α y) • osBasisPre D (cfg j α y)
    have hΨ_def : Ψ_m = ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
        ∑ y ∈ (c_fs j α).support, (c_fs j α y) • osBasisPre D (cfg j α y) := rfl
    have hseq_def : seq m =
        ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
            (∏ i : Fin j, S.C (α i) (β i)) *
              W (j + k) (Fin.append (β ∘ Fin.rev) α')
                (borchersConcatSchwartz j k (u_seq j α m) (u_seq k α' m)) := rfl
    have h_inner_eq : ⟪Ψ_m, Ψ_m⟫_ℂ = seq m := by
      rw [hΨ_def, hseq_def, sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun α' _ => ?_
      rw [← hc_sum j α, ← hc_sum k α', Finsupp.sum, Finsupp.sum]
      simp_rw [sum_inner, inner_smul_left, inner_sum, inner_smul_right, inner_osBasisPre]
      simp_rw [borchersConcatSchwartz_sum_left, borchersConcatSchwartz_sum_right,
        borchersConcatSchwartz_smul_left, borchersConcatSchwartz_smul_right,
        map_sum, map_smul, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := (c_fs j α).support)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := (c_fs k α').support)]
      refine Finset.sum_congr rfl fun y' _ => ?_
      have h_ker_cfg : osKernel S D.𝒮 (cfg j α y) (cfg k α' y') =
          ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
            D.𝒮 (j + k) (Fin.append (β ∘ Fin.rev) α') (osConcatPoint j k y.val y'.val) := rfl
      rw [h_ker_cfg, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h_wp := wightman_borchersConcatSchwartz_osToWightmanTest_eq_schwinger
        R E hspec hP h_schw j k (Fin.append (β ∘ Fin.rev) α') y.property y'.property
      change star (c_fs j α y) * (c_fs k α' y' *
          ((∏ i : Fin j, S.C (α i) (β i)) *
            𝒮 (j + k) (Fin.append (β ∘ Fin.rev) α') (osConcatPoint j k y.val y'.val))) =
        (∏ i : Fin j, S.C (α i) (β i)) *
          (star (c_fs j α y) * (c_fs k α' y' *
            W (j + k) (Fin.append (β ∘ Fin.rev) α')
              (borchersConcatSchwartz j k
                (osToWightmanTest j (wickEmbedN j y.val) (wickEmbedN_mem_posTubeN y.property))
                (osToWightmanTest k (wickEmbedN k y'.val)
                  (wickEmbedN_mem_posTubeN y'.property)))))
      rw [h_wp]
      ring
    have h_re_nn : 0 ≤ (⟪Ψ_m, Ψ_m⟫_ℂ).re := D.positivity Ψ_m.toFinsupp
    have h_im_0 : (⟪Ψ_m, Ψ_m⟫_ℂ).im = 0 := by
      simpa using inner_self_im (𝕜 := ℂ) Ψ_m
    rw [← h_inner_eq]
    exact Complex.nonneg_iff.mpr ⟨h_re_nn, h_im_0.symm⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto (Complex.continuous_re.tendsto limVal |>.comp h_tendsto)
      (Filter.Eventually.of_forall fun m => (Complex.nonneg_iff.mp (h_seq_nonneg m)).1)
  · have h_im_seq : Complex.im ∘ seq = fun _ => (0 : ℝ) :=
      funext fun m => ((Complex.nonneg_iff.mp (h_seq_nonneg m)).2).symm
    have h_im_lim := Complex.continuous_im.tendsto limVal |>.comp h_tendsto
    rw [h_im_seq] at h_im_lim
    exact tendsto_nhds_unique tendsto_const_nhds h_im_lim

theorem vladimirovFromTube_positivity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    {H : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ}
    (h_ana : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n))
    (h_growth : OSTubeGrowthBound H)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = H n α (wickEmbedN n x))
    (hcov : TubeCovariant R (vladimirovFromTubeExtension h_ana h_growth)) :
    Positivity S (vladimirovFromTubeWightmanFamily h_ana h_growth) :=
  positivity_of_osAxioms_and_tube hOS
    (vladimirovFromTubeExtension h_ana h_growth) h_schw
    (vladimirovFromTube_spectrumCondition h_ana h_growth
      (vladimirovFromTube_tubeTranslationInvariant h_ana h_growth 𝒮
        hOS.os1_translation h_schw))
    (vladimirovFromTube_poincareCovariant R h_ana h_growth 𝒮
      hOS.os1_translation h_schw hcov)

structure OSTubeExtensionData (R : HolomorphicLorentzRep ι) (𝒮 : SchwingerFamily ι) where
  H : ∀ n : ℕ, (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ
  analytic : ∀ n α, AnalyticOn ℂ (H n α) (forward_tube_n n)
  growth : OSTubeGrowthBound H
  schwinger_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → 𝒮 n α x = H n α (wickEmbedN n x)
  tube_covariant : ∀ (n : ℕ) (A : SL2C) (z : Fin n → Fin 4 → ℂ),
    z ∈ forward_tube_n n → spinorPhi (A, sl2c_conj A) • z ∈ forward_tube_n n →
    ∀ α : Fin n → ι,
      H n α (spinorPhi (A, sl2c_conj A) • z) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * H n β z

namespace OSTubeExtensionData

section

variable {R : HolomorphicLorentzRep ι} {𝒮 : SchwingerFamily ι}

noncomputable def W (T : OSTubeExtensionData R 𝒮) : WightmanFamily ι :=
  vladimirovFromTubeWightmanFamily T.analytic T.growth

noncomputable def E (T : OSTubeExtensionData R 𝒮) : TubeExtension T.W :=
  vladimirovFromTubeExtension T.analytic T.growth

@[simp]
lemma E_H (T : OSTubeExtensionData R 𝒮) : T.E.H = T.H := rfl

theorem schwingerFromTube_eq (T : OSTubeExtensionData R 𝒮)
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN n) :
    𝒮 n α x = schwingerFromTube T.E n α x :=
  T.schwinger_eq n α x hx

theorem tubeCovariant (T : OSTubeExtensionData R 𝒮) :
    TubeCovariant R T.E :=
  T.tube_covariant

theorem tubeTranslationInvariant (T : OSTubeExtensionData R 𝒮)
    (htrans : OSTranslationInvariant 𝒮) :
    TubeTranslationInvariant T.E :=
  vladimirovFromTube_tubeTranslationInvariant T.analytic T.growth 𝒮 htrans T.schwinger_eq

theorem spectrumCondition (T : OSTubeExtensionData R 𝒮)
    (htrans : OSTranslationInvariant 𝒮) :
    SpectrumCondition T.W :=
  vladimirovFromTube_spectrumCondition T.analytic T.growth
    (T.tubeTranslationInvariant htrans)

theorem poincareCovariant (T : OSTubeExtensionData R 𝒮)
    (htrans : OSTranslationInvariant 𝒮) :
    PoincareCovariant R T.W :=
  vladimirovFromTube_poincareCovariant R T.analytic T.growth 𝒮 htrans
    T.schwinger_eq T.tubeCovariant

theorem tubePCT (T : OSTubeExtensionData R 𝒮) {S : StarStructure R} {η : ℂ}
    (hOS : OSAxioms R S η 𝒮) :
    TubePCT η R T.E :=
  vladimirovFromTube_tubePCT R T.analytic T.growth 𝒮 T.schwinger_eq hOS.os3_symmetry

theorem weakLocality (T : OSTubeExtensionData R 𝒮) {S : StarStructure R} {η : ℂ}
    (hOS : OSAxioms R S η 𝒮) :
    WeakLocality η T.W :=
  vladimirovFromTube_weakLocality R T.analytic T.growth 𝒮
    T.schwinger_eq hOS.os3_symmetry T.tubeCovariant

theorem positivity (T : OSTubeExtensionData R 𝒮) {S : StarStructure R} {η : ℂ}
    (hOS : OSAxioms R S η 𝒮) :
    Positivity S T.W :=
  vladimirovFromTube_positivity hOS T.analytic T.growth T.schwinger_eq T.tubeCovariant

noncomputable def toForwardConeOSEuclideanTubeBridge (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 :=
  ForwardConeOSEuclideanTubeBridge.ofOSAxiomsTube hOS T.W T.E
    (fun n α _ hx => T.schwingerFromTube_eq n α hx)
    T.tubeCovariant
    (T.spectrumCondition hOS.os1_translation)
    (T.weakLocality hOS)
    (T.positivity hOS)

noncomputable def toForwardConeOSReconstructedWightman (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfBridge R S η 𝒮 hOS hcluster
    (T.toForwardConeOSEuclideanTubeBridge hOS)

noncomputable def toForwardConeOSReconstructedWightmanOfDiagonalBounded
    (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfDiagonalBoundedBridge R S η 𝒮 hOS hdiag
    (T.toForwardConeOSEuclideanTubeBridge hOS)

noncomputable def toWightmanAxiomsOfDiagonalBounded (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮) :
    WightmanAxioms R S η :=
  (T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag).toWightmanAxioms

noncomputable def osToWightmanUnitaryEquivOfDiagonalBounded (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮) :
    (T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag).Hilbert ≃ₗᵢ[ℂ]
      (T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag).WightmanHilbertSpace :=
  ForwardConeOSReconstructedWightman.osToWightmanLinearIsometryEquiv
    (T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag)

noncomputable def toWightmanAxioms (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    WightmanAxioms R S η :=
  (T.toForwardConeOSReconstructedWightman hOS hcluster).toWightmanAxioms

noncomputable def toGeneralWightmanAxiomsWithUniqueVacuum (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hnorm : OSVacuumNormalized 𝒮) :
    GeneralWightmanAxiomsWithUniqueVacuum R S η :=
  generalWightmanAxiomsWithUniqueVacuumOfBridge hOS hcluster hnorm
    (T.toForwardConeOSEuclideanTubeBridge hOS)

noncomputable def osToWightmanUnitaryEquiv (T : OSTubeExtensionData R 𝒮)
    {S : StarStructure R} {η : ℂ} (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    (T.toForwardConeOSReconstructedWightman hOS hcluster).Hilbert ≃ₗᵢ[ℂ]
      (T.toForwardConeOSReconstructedWightman hOS hcluster).WightmanHilbertSpace :=
  (T.toForwardConeOSReconstructedWightman hOS hcluster).osToWightmanLinearIsometryEquiv

end

end OSTubeExtensionData

def vacOSTubeExtensionData (R : HolomorphicLorentzRep ι) :
    OSTubeExtensionData R (vacS (ι := ι)) where
  H := vacH
  analytic n α := (vacTubeExtension (ι := ι)).analytic n α
  growth n α := by
    refine ⟨1, 0, 0, zero_le_one, fun z _ => ?_⟩
    cases n with
    | zero => simp [vacH_zero]
    | succ m => simp [vacH_succ]
  schwinger_eq n α x _ := by
    cases n <;> rfl
  tube_covariant := vacTubeCovariant R

def PositivityUpTo (N₀ : ℕ) {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) : Prop :=
  ∀ (N : ℕ), N ≤ N₀ →
  ∀ (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) → SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ),
    (∀ j k α α' x,
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F k α' (fun i => x (Fin.natAdd j i))) →
    0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')

theorem positivityUpTo_of_osAxioms_and_tube
    (N₀ : ℕ) {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    {W : WightmanFamily ι} (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ), n ≤ 2 * N₀ → ∀ (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W) :
    PositivityUpTo N₀ S W := by
  intro N hN F_in G_in hG_in
  have hcpos_N : ∀ F : ∀ j : ℕ, (Fin j → ι) →
      { f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ //
        HasCompactSupport (f : (Fin j → Fin 4 → ℝ) → ℂ) },
      0 ≤ ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            W (j + k) (Fin.append (β ∘ Fin.rev) α')
              (wightmanConcatSchwartz j k (F j α) (F k α')) := by
    intro F
    classical
    let D := hOS.toReflectionPositiveData
    have h_ex : ∀ (j : ℕ) (α : Fin j → ι),
        ∃ (g_cut : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
          (u : ℕ → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ),
          (∀ q ∈ tailOpenNhd j, minkowskiFourier g_cut q = minkowskiFourier (F j α).val q) ∧
          (∀ m : ℕ, u m ∈ osWavepacketSubmodule j) ∧
          Tendsto u Filter.atTop (𝓝 g_cut) := by
      intro j α
      obtain ⟨g_cut, hg_f, hg_cl⟩ :=
        exists_fourier_eq_mem_closure_osWavepacketSubmodule j (F j α).val
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hg_cl
      exact ⟨g_cut, u, hg_f, hu_mem, hu_lim⟩
    let g_cut : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ :=
      fun j α => (h_ex j α).choose
    let u_seq : ∀ j : ℕ, (Fin j → ι) → ℕ → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ :=
      fun j α => (h_ex j α).choose_spec.choose
    have hg_fourier : ∀ (j : ℕ) (α : Fin j → ι) (q : Fin j → Fin 4 → ℝ),
        q ∈ tailOpenNhd j → minkowskiFourier (g_cut j α) q = minkowskiFourier (F j α).val q :=
      fun j α => (h_ex j α).choose_spec.choose_spec.1
    have hu_mem : ∀ (j : ℕ) (α : Fin j → ι) (m : ℕ), u_seq j α m ∈ osWavepacketSubmodule j :=
      fun j α => (h_ex j α).choose_spec.choose_spec.2.1
    have hu_lim : ∀ (j : ℕ) (α : Fin j → ι),
        Tendsto (u_seq j α) Filter.atTop (𝓝 (g_cut j α)) :=
      fun j α => (h_ex j α).choose_spec.choose_spec.2.2
    have h_term_eq : ∀ (j k : ℕ) (γ : Fin (j + k) → ι) (α : Fin j → ι) (α' : Fin k → ι),
        W (j + k) γ (wightmanConcatSchwartz j k (F j α) (F k α')) =
          W (j + k) γ (borchersConcatSchwartz j k (g_cut j α) (g_cut k α')) := by
      intro j k γ α α'
      rw [← borchersConcatSchwartz_eq_wightmanConcatSchwartz]
      let π_L : (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin j → Fin 4 → ℝ) :=
        -(concatProjLeftCLM j k)
      let π_R : (Fin (j + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) :=
        concatProjRightCLM j k
      let U := π_L ⁻¹' tailOpenNhd j ∩ π_R ⁻¹' tailOpenNhd k
      have hU_open : IsOpen U :=
        ((isOpen_tailOpenNhd j).preimage π_L.continuous).inter
          ((isOpen_tailOpenNhd k).preimage π_R.continuous)
      have hU_sub : spectralRegion (j + k) ⊆ U := fun p hp =>
        ⟨spectralRegion_subset_coneOpenNhd (j + 1)
          (embedZeroSumMomentum_left_mem_spectralRegion j k hp),
         spectralRegion_subset_coneOpenNhd (k + 1)
          (embedZeroSumMomentum_right_mem_spectralRegion j k hp)⟩
      refine W_eq_of_fourier_eq W hspec (j + k) γ
        (borchersConcatSchwartz j k (F j α).val (F k α').val)
        (borchersConcatSchwartz j k (g_cut j α) (g_cut k α'))
        U hU_open hU_sub fun p hp => ?_
      rw [minkowskiFourier_borchersProduct_eq j k (F j α).val (F k α').val _
          (borchersConcatSchwartz_apply j k _ _) p,
        minkowskiFourier_borchersProduct_eq j k (g_cut j α) (g_cut k α') _
          (borchersConcatSchwartz_apply j k _ _) p]
      have hL : (fun i => -p (Fin.castAdd k (Fin.rev i))) ∈ tailOpenNhd j := hp.1
      have hR : (fun i => p (Fin.natAdd j i)) ∈ tailOpenNhd k := hp.2
      rw [hg_fourier j α _ hL, hg_fourier k α' _ hR]
    let seq : ℕ → ℂ := fun m =>
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            W (j + k) (Fin.append (β ∘ Fin.rev) α')
              (borchersConcatSchwartz j k (u_seq j α m) (u_seq k α' m))
    let limVal : ℂ :=
      ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            W (j + k) (Fin.append (β ∘ Fin.rev) α')
              (wightmanConcatSchwartz j k (F j α) (F k α'))
    have h_tendsto : Tendsto seq Filter.atTop (𝓝 limVal) := by
      refine tendsto_finsetSum _ fun j _ =>
        tendsto_finsetSum _ fun k _ =>
          tendsto_finsetSum _ fun α _ =>
            tendsto_finsetSum _ fun α' _ =>
              tendsto_finsetSum _ fun β _ => ?_
      rw [h_term_eq j k (Fin.append (β ∘ Fin.rev) α') α α']
      have h_cat := tendsto_borchersConcatSchwartz_seq j k (hu_lim j α) (hu_lim k α')
      have h_W := (W (j + k) (Fin.append (β ∘ Fin.rev) α')).continuous.tendsto _ |>.comp h_cat
      exact tendsto_const_nhds.mul h_W
    have h_seq_nonneg : ∀ m : ℕ, 0 ≤ seq m := by
      intro m
      let c_fs : ∀ (j : ℕ) (α : Fin j → ι), posOrderedEuclidN j →₀ ℂ := fun j α =>
        (Finsupp.mem_span_range_iff_exists_finsupp.mp (hu_mem j α m)).choose
      have hc_sum : ∀ (j : ℕ) (α : Fin j → ι),
          (c_fs j α).sum (fun y c => c • osWavepacket j y) = u_seq j α m := fun j α =>
        (Finsupp.mem_span_range_iff_exists_finsupp.mp (hu_mem j α m)).choose_spec
      let cfg : ∀ (j : ℕ), (Fin j → ι) → posOrderedEuclidN j → OSConfig ι :=
        fun j α y => ⟨j, (α, y)⟩
      let Ψ_m : OSPreHilbertSpace D :=
        ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
          ∑ y ∈ (c_fs j α).support, (c_fs j α y) • osBasisPre D (cfg j α y)
      have hΨ_def : Ψ_m = ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
          ∑ y ∈ (c_fs j α).support, (c_fs j α y) • osBasisPre D (cfg j α y) := rfl
      have hseq_def : seq m =
          ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
              (∏ i : Fin j, S.C (α i) (β i)) *
                W (j + k) (Fin.append (β ∘ Fin.rev) α')
                  (borchersConcatSchwartz j k (u_seq j α m) (u_seq k α' m)) := rfl
      have h_inner_eq : ⟪Ψ_m, Ψ_m⟫_ℂ = seq m := by
        rw [hΨ_def, hseq_def, sum_inner]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hjk_le : j + k ≤ 2 * N₀ := by
          have hj_lt := Finset.mem_range.mp hj
          have hk_lt := Finset.mem_range.mp hk
          omega
        rw [sum_inner]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun α' _ => ?_
        rw [← hc_sum j α, ← hc_sum k α', Finsupp.sum, Finsupp.sum]
        simp_rw [sum_inner, inner_smul_left, inner_sum, inner_smul_right, inner_osBasisPre]
        simp_rw [borchersConcatSchwartz_sum_left, borchersConcatSchwartz_sum_right,
          borchersConcatSchwartz_smul_left, borchersConcatSchwartz_smul_right,
          map_sum, map_smul, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := (c_fs j α).support)]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := (c_fs k α').support)]
        refine Finset.sum_congr rfl fun y' _ => ?_
        have h_ker_cfg : osKernel S D.𝒮 (cfg j α y) (cfg k α' y') =
            ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
              D.𝒮 (j + k) (Fin.append (β ∘ Fin.rev) α') (osConcatPoint j k y.val y'.val) := rfl
        rw [h_ker_cfg, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have h_wp := wightman_borchersConcatSchwartz_osToWightmanTest_eq_schwinger
          R E hspec hP (fun _ _ _ _ => rfl) j k (Fin.append (β ∘ Fin.rev) α')
          y.property y'.property
        have h_ord := osConcatPoint_mem_orderedEuclidN j k y.property y'.property
        rw [← h_schw (j + k) hjk_le (Fin.append (β ∘ Fin.rev) α') _ h_ord] at h_wp
        change star (c_fs j α y) * (c_fs k α' y' *
            ((∏ i : Fin j, S.C (α i) (β i)) *
              𝒮 (j + k) (Fin.append (β ∘ Fin.rev) α') (osConcatPoint j k y.val y'.val))) =
          (∏ i : Fin j, S.C (α i) (β i)) *
            (star (c_fs j α y) * (c_fs k α' y' *
              W (j + k) (Fin.append (β ∘ Fin.rev) α')
                (borchersConcatSchwartz j k
                  (osToWightmanTest j (wickEmbedN j y.val) (wickEmbedN_mem_posTubeN y.property))
                  (osToWightmanTest k (wickEmbedN k y'.val)
                    (wickEmbedN_mem_posTubeN y'.property)))))
        rw [h_wp]
        ring
      have h_re_nn : 0 ≤ (⟪Ψ_m, Ψ_m⟫_ℂ).re := D.positivity Ψ_m.toFinsupp
      have h_im_0 : (⟪Ψ_m, Ψ_m⟫_ℂ).im = 0 := by
        simpa using inner_self_im (𝕜 := ℂ) Ψ_m
      rw [← h_inner_eq]
      exact Complex.nonneg_iff.mpr ⟨h_re_nn, h_im_0.symm⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · exact ge_of_tendsto (Complex.continuous_re.tendsto limVal |>.comp h_tendsto)
        (Filter.Eventually.of_forall fun m => (Complex.nonneg_iff.mp (h_seq_nonneg m)).1)
    · have h_im_seq : Complex.im ∘ seq = fun _ => (0 : ℝ) :=
        funext fun m => ((Complex.nonneg_iff.mp (h_seq_nonneg m)).2).symm
      have h_im_lim := Complex.continuous_im.tendsto limVal |>.comp h_tendsto
      rw [h_im_seq] at h_im_lim
      exact tendsto_nhds_unique tendsto_const_nhds h_im_lim
  let seq_cut : ℕ → ℂ := fun m =>
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α')
            (wightmanConcatSchwartz j k
              (compactCutoff j (F_in j α) m) (compactCutoff k (F_in k α') m))
  let lim_cut : ℂ :=
    ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G_in j k α α')
  have h_tend_cut : Tendsto seq_cut Filter.atTop (𝓝 lim_cut) := by
    refine tendsto_finsetSum _ fun j _ =>
      tendsto_finsetSum _ fun k _ =>
        tendsto_finsetSum _ fun α _ =>
          tendsto_finsetSum _ fun α' _ =>
            tendsto_finsetSum _ fun β _ => ?_
    have h_cat := tendsto_wightmanConcatSchwartz_compactCutoff j k
      (F_in j α) (F_in k α') (G_in j k α α') (hG_in j k α α')
    have h_W := (W (j + k) (Fin.append (β ∘ Fin.rev) α')).continuous.tendsto
      (G_in j k α α') |>.comp h_cat
    exact tendsto_const_nhds.mul h_W
  have h_nn_cut : ∀ m : ℕ, 0 ≤ seq_cut m := fun m =>
    hcpos_N (fun j α => compactCutoff j (F_in j α) m)
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto (Complex.continuous_re.tendsto lim_cut |>.comp h_tend_cut)
      (Filter.Eventually.of_forall fun m => (Complex.nonneg_iff.mp (h_nn_cut m)).1)
  · have h_im_seq : Complex.im ∘ seq_cut = fun _ => (0 : ℝ) :=
      funext fun m => ((Complex.nonneg_iff.mp (h_nn_cut m)).2).symm
    have h_im_lim := Complex.continuous_im.tendsto lim_cut |>.comp h_tend_cut
    rw [h_im_seq] at h_im_lim
    exact tendsto_nhds_unique tendsto_const_nhds h_im_lim

def sl2cPairEntrySum (p : SL2C × SL2C) : ℝ :=
  ∑ r : Fin 2, ∑ s : Fin 2, (‖p.1.1 r s‖ + ‖p.2.1 r s‖)

lemma sl2cPairEntrySum_nonneg (p : SL2C × SL2C) : 0 ≤ sl2cPairEntrySum p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma norm_polyPt_le_one_add_sl2cPairEntrySum (p : SL2C × SL2C) (v : PolyVar) :
    ‖polyPt p v‖ ≤ 1 + sl2cPairEntrySum p := by
  rcases v with ⟨r, s⟩ | ⟨r, s⟩
  · have h1 : ‖p.1.1 r s‖ ≤ ‖p.1.1 r s‖ + ‖p.2.1 r s‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    have h2 : ‖p.1.1 r s‖ + ‖p.2.1 r s‖ ≤ ∑ s' : Fin 2, (‖p.1.1 r s'‖ + ‖p.2.1 r s'‖) :=
      Finset.single_le_sum (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ s)
    have h3 : (∑ s' : Fin 2, (‖p.1.1 r s'‖ + ‖p.2.1 r s'‖)) ≤ sl2cPairEntrySum p :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ r)
    change ‖p.1.1 r s‖ ≤ 1 + sl2cPairEntrySum p
    linarith
  · have h1 : ‖p.2.1 r s‖ ≤ ‖p.1.1 r s‖ + ‖p.2.1 r s‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    have h2 : ‖p.1.1 r s‖ + ‖p.2.1 r s‖ ≤ ∑ s' : Fin 2, (‖p.1.1 r s'‖ + ‖p.2.1 r s'‖) :=
      Finset.single_le_sum (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ s)
    have h3 : (∑ s' : Fin 2, (‖p.1.1 r s'‖ + ‖p.2.1 r s'‖)) ≤ sl2cPairEntrySum p :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ r)
    change ‖p.2.1 r s‖ ≤ 1 + sl2cPairEntrySum p
    linarith

lemma norm_mvPolynomial_eval_polyPt_le (P : MvPolynomial PolyVar ℂ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ p : SL2C × SL2C, ‖MvPolynomial.eval (polyPt p) P‖ ≤ C * (1 + sl2cPairEntrySum p) ^ K := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖, 0, norm_nonneg a, fun p => ?_⟩
    simp
  | add P Q ihP ihQ =>
    rcases ihP with ⟨CP, KP, hCP, hP⟩
    rcases ihQ with ⟨CQ, KQ, hCQ, hQ⟩
    refine ⟨CP + CQ, max KP KQ, add_nonneg hCP hCQ, fun p => ?_⟩
    have hb1 : 1 ≤ 1 + sl2cPairEntrySum p := by linarith [sl2cPairEntrySum_nonneg p]
    have hKP : (1 + sl2cPairEntrySum p) ^ KP ≤ (1 + sl2cPairEntrySum p) ^ max KP KQ :=
      pow_le_pow_right₀ hb1 (le_max_left KP KQ)
    have hKQ : (1 + sl2cPairEntrySum p) ^ KQ ≤ (1 + sl2cPairEntrySum p) ^ max KP KQ :=
      pow_le_pow_right₀ hb1 (le_max_right KP KQ)
    rw [map_add]
    calc ‖MvPolynomial.eval (polyPt p) P + MvPolynomial.eval (polyPt p) Q‖
        ≤ ‖MvPolynomial.eval (polyPt p) P‖ + ‖MvPolynomial.eval (polyPt p) Q‖ := norm_add_le _ _
      _ ≤ CP * (1 + sl2cPairEntrySum p) ^ max KP KQ +
            CQ * (1 + sl2cPairEntrySum p) ^ max KP KQ :=
          add_le_add
            ((hP p).trans (mul_le_mul_of_nonneg_left hKP hCP))
            ((hQ p).trans (mul_le_mul_of_nonneg_left hKQ hCQ))
      _ = (CP + CQ) * (1 + sl2cPairEntrySum p) ^ max KP KQ := by ring
  | mul_X P v ihP =>
    rcases ihP with ⟨CP, KP, hCP, hP⟩
    refine ⟨CP, KP + 1, hCP, fun p => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hP p) (norm_polyPt_le_one_add_sl2cPairEntrySum p v) (norm_nonneg _)
      (mul_nonneg hCP (pow_nonneg (by linarith [sl2cPairEntrySum_nonneg p]) KP))

private lemma continuous_isPoly {f : SL2C × SL2C → ℂ} (hf : IsPoly f) : Continuous f := by
  rcases hf with ⟨P, hP⟩
  suffices h : ∀ Q : MvPolynomial PolyVar ℂ, Continuous fun p => MvPolynomial.eval (polyPt p) Q by
    rw [funext hP]
    exact h P
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add Q₁ Q₂ ih₁ ih₂ =>
    have h_eq : (fun p => MvPolynomial.eval (polyPt p) (Q₁ + Q₂)) =
        (fun p => MvPolynomial.eval (polyPt p) Q₁) +
          (fun p => MvPolynomial.eval (polyPt p) Q₂) :=
      funext fun p => map_add _ Q₁ Q₂
    rw [h_eq]
    exact ih₁.add ih₂
  | mul_X Q₁ v ih₁ =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ih₁.mul ?_
    have h_coe : Continuous (fun A : SL2C => (A : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_induced_dom
    rcases v with ⟨r, s⟩ | ⟨r, s⟩
    · exact (continuous_apply s).comp ((continuous_apply r).comp (h_coe.comp continuous_fst))
    · exact (continuous_apply s).comp ((continuous_apply r).comp (h_coe.comp continuous_snd))

lemma differentiable_isPoly_comp {f : SL2C × SL2C → ℂ} (hf : IsPoly f)
    {g : ℂ → SL2C × SL2C}
    (hg1 : ∀ r s : Fin 2, Differentiable ℂ fun z : ℂ => (g z).1.1 r s)
    (hg2 : ∀ r s : Fin 2, Differentiable ℂ fun z : ℂ => (g z).2.1 r s) :
    Differentiable ℂ fun z : ℂ => f (g z) := by
  rcases hf with ⟨P, hP⟩
  suffices h : ∀ Q : MvPolynomial PolyVar ℂ,
      Differentiable ℂ fun z : ℂ => MvPolynomial.eval (polyPt (g z)) Q by
    rw [funext fun z => hP (g z)]
    exact h P
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add Q₁ Q₂ ih₁ ih₂ =>
    have h_eq : (fun z => MvPolynomial.eval (polyPt (g z)) (Q₁ + Q₂)) =
        (fun z => MvPolynomial.eval (polyPt (g z)) Q₁) +
          (fun z => MvPolynomial.eval (polyPt (g z)) Q₂) :=
      funext fun z => map_add _ Q₁ Q₂
    rw [h_eq]
    exact ih₁.add ih₂
  | mul_X Q₁ v ih₁ =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine ih₁.mul ?_
    rcases v with ⟨r, s⟩ | ⟨r, s⟩
    · exact hg1 r s
    · exact hg2 r s

def contragredientSL2C : SL2C →* SL2C where
  toFun B := ⟨(B⁻¹).1ᵀ, by rw [Matrix.det_transpose, (B⁻¹).2]⟩
  map_one' := by
    apply Subtype.ext
    change ((1 : SL2C)⁻¹).1ᵀ = 1
    rw [inv_one]
    exact Matrix.transpose_one
  map_mul' A B := by
    apply Subtype.ext
    change ((A * B)⁻¹).1ᵀ = (A⁻¹).1ᵀ * (B⁻¹).1ᵀ
    rw [_root_.mul_inv_rev]
    exact Matrix.transpose_mul (B⁻¹).1 (A⁻¹).1

lemma contragredientSL2C_entries (B : SL2C) :
    (contragredientSL2C B).1 0 0 = B.1 1 1 ∧
    (contragredientSL2C B).1 0 1 = -B.1 1 0 ∧
    (contragredientSL2C B).1 1 0 = -B.1 0 1 ∧
    (contragredientSL2C B).1 1 1 = B.1 0 0 := by
  change (B⁻¹).1ᵀ 0 0 = B.1 1 1 ∧ (B⁻¹).1ᵀ 0 1 = -B.1 1 0 ∧
    (B⁻¹).1ᵀ 1 0 = -B.1 0 1 ∧ (B⁻¹).1ᵀ 1 1 = B.1 0 0
  simp [Matrix.transpose_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

@[simp]
lemma contragredientSL2C_involutive (B : SL2C) :
    contragredientSL2C (contragredientSL2C B) = B := by
  ext i j
  have h1 := contragredientSL2C_entries (contragredientSL2C B)
  have h2 := contragredientSL2C_entries B
  fin_cases i <;> fin_cases j <;> simp [h1, h2]

@[simp]
lemma contragredientSL2C_val_transpose (B : SL2C) :
    (contragredientSL2C B).1ᵀ = (B⁻¹).1 :=
  Matrix.transpose_transpose (B⁻¹).1

lemma contragredientSL2C_su2ToSL2C (U : SU2) :
    contragredientSL2C (su2ToSL2C U) = su2ToSL2C (su2Conj U) := by
  have h_inv : (su2ToSL2C U)⁻¹ = su2ToSL2C U⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    ext i j
    change ((su2ToSL2C U).1 * (su2ToSL2C U⁻¹).1) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    have hU : U.val * (U⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel U)
    exact congrFun (congrFun hU i) j
  ext i j
  change ((su2ToSL2C U)⁻¹).1ᵀ i j = (su2Conj U).val i j
  rw [h_inv]
  rfl

lemma convex_re_gt (a : ℝ) : Convex ℝ { s : ℂ | a < s.re } := by
  intro x hx y hy u v hu hv huv
  change a < (u • x + v • y).re
  change a < x.re at hx
  change a < y.re at hy
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    rw [hv1, zero_smul, one_smul, zero_add]
    exact hy
  · have h1 : u * a < u * x.re := mul_lt_mul_of_pos_left hx hu_pos
    have h2 : v * a ≤ v * y.re := mul_le_mul_of_nonneg_left hy.le hv
    have ha : u * a + v * a = a := by linear_combination a * huv
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    linarith

private lemma eq_on_re_gt_of_real_gt_eq {a : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ { s : ℂ | a < s.re })
    (hf₂ : DifferentiableOn ℂ f₂ { s : ℂ | a < s.re })
    (h_real : ∀ t : ℝ, a < t → f₁ (t : ℂ) = f₂ (t : ℂ)) :
    ∀ s : ℂ, a < s.re → f₁ s = f₂ s := by
  let U : Set ℂ := { s : ℂ | a < s.re }
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_re_gt a).isPreconnected
  let g : ℂ → ℂ := fun s => f₁ s - f₂ s
  have hg_ana : AnalyticOnNhd ℂ g U :=
    hU_open.analyticOn_iff_analyticOnNhd.mp ((hf₁.sub hf₂).analyticOn hU_open)
  let s₀ : ℂ := ((a + 1 : ℝ) : ℂ)
  have hs₀_mem : s₀ ∈ U := by
    change a < (((a + 1 : ℝ) : ℂ)).re
    simp
  let w_seq : ℕ → ℂ := fun n => ((a + 1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hw_lim : Tendsto w_seq Filter.atTop (𝓝 s₀) := by
    have h_inv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h_r : Tendsto (fun n : ℕ => a + 1 + ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (a + 1)) := by
      simpa using (tendsto_const_nhds (x := a + 1)).add h_inv
    exact (Complex.continuous_ofReal.tendsto (a + 1)).comp h_r
  have hw_ne : ∀ n : ℕ, w_seq n ≠ s₀ := by
    intro n heq
    have hre := congrArg Complex.re heq
    dsimp [w_seq, s₀] at hre
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hw_nhds : Tendsto w_seq Filter.atTop (𝓝[≠] s₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_lim, Filter.Eventually.of_forall hw_ne⟩
  have hw_zero : ∀ n : ℕ, g (w_seq n) = 0 := by
    intro n
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    dsimp [g, w_seq]
    exact sub_eq_zero.mpr (h_real (a + 1 + ((n : ℝ) + 1)⁻¹) (by linarith))
  have h_freq : ∃ᶠ w in 𝓝[≠] s₀, g w = 0 :=
    hw_nhds.frequently (Filter.Eventually.of_forall hw_zero).frequently
  have h_eq0 := hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre hs₀_mem h_freq
  intro s hs
  exact sub_eq_zero.mp (h_eq0 hs)

private lemma eq_zero_of_differentiable_and_real_eq_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h_real : ∀ t : ℝ, f (t : ℂ) = 0) :
    ∀ z : ℂ, f z = 0 := by
  have hf_ana : AnalyticOnNhd ℂ f Set.univ :=
    isOpen_univ.analyticOn_iff_analyticOnNhd.mp (hf.differentiableOn.analyticOn isOpen_univ)
  have h_half : ∀ s : ℂ, -1 < s.re → f s = 0 :=
    eq_on_re_gt_of_real_gt_eq hf.differentiableOn (differentiableOn_const 0)
      (fun t _ => h_real t)
  have h_ev : f =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have h_m1 : (-1 : ℝ) < (0 : ℂ).re := by simp
    have h_open : IsOpen {s : ℂ | (-1 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [h_open.mem_nhds h_m1] with s hs
    exact h_half s hs
  intro z
  exact hf_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ (0 : ℂ)) h_ev (Set.mem_univ z)

private def su2ExpDiag (t : ℝ) : SU2 :=
  ⟨!![Complex.exp (Complex.I * (t : ℂ)), 0; 0, Complex.exp (-Complex.I * (t : ℂ))], by
    let e₁ : ℂ := Complex.exp (Complex.I * (t : ℂ))
    let e₂ : ℂ := Complex.exp (-Complex.I * (t : ℂ))
    have h_conj1 : star e₁ = e₂ := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * (t : ℂ))) = _
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h_conj2 : star e₂ = e₁ := by
      change (starRingEnd ℂ) (Complex.exp (-Complex.I * (t : ℂ))) = _
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    have h_prod1 : e₁ * e₂ = 1 := by
      dsimp [e₁, e₂]
      rw [← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have h_prod2 : e₂ * e₁ = 1 := by rw [mul_comm, h_prod1]
    change !![e₁, 0; 0, e₂] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> dsimp only
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change e₁ * star e₁ + 0 * star 0 = 1
        rw [h_conj1, h_prod1, zero_mul, add_zero]
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change e₁ * star 0 + 0 * star e₂ = 0
        simp
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change 0 * star e₁ + e₂ * star 0 = 0
        simp
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change 0 * star 0 + e₂ * star e₂ = 1
        rw [h_conj2, h_prod2, zero_mul, zero_add]
    · rw [Matrix.det_fin_two]
      change e₁ * e₂ - 0 * 0 = 1
      rw [h_prod1]
      ring⟩

private def su2RotReal (θ : ℝ) : SU2 :=
  ⟨!![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)], by
    let c : ℂ := (Real.cos θ : ℂ)
    let s : ℂ := (Real.sin θ : ℂ)
    have hc_star : star c = c := Complex.conj_ofReal _
    have hs_star : star s = s := Complex.conj_ofReal _
    have h_cs : c * c + s * s = 1 := by
      dsimp [c, s]
      norm_cast
      simpa [sq] using Real.cos_sq_add_sin_sq θ
    change !![c, -s; s, c] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> dsimp only
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change c * star c + (-s) * star (-s) = 1
        rw [star_neg, hc_star, hs_star]
        linear_combination h_cs
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change c * star s + (-s) * star c = 0
        rw [hc_star, hs_star]
        ring
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change s * star c + c * star (-s) = 0
        rw [star_neg, hc_star, hs_star]
        ring
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        change s * star s + c * star c = 1
        rw [hc_star, hs_star]
        linear_combination h_cs
    · rw [Matrix.det_fin_two]
      change c * c - (-s) * s = 1
      linear_combination h_cs⟩

private def sl2cExpDiag (z : ℂ) : SL2C :=
  ⟨!![Complex.exp (Complex.I * z), 0; 0, Complex.exp (-Complex.I * z)], by
    simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

private def sl2cDiag (a : ℂ) (ha : a ≠ 0) : SL2C :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

private def sl2cUpper (z : ℂ) : SL2C :=
  ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two]⟩

private def sl2cLower (z : ℂ) : SL2C :=
  ⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two]⟩

private theorem su2_to_sl2c_stabilizer_lift {J : Type*} [Fintype J] [DecidableEq J]
    (Φ : SL2C →* Matrix J J ℂ)
    (h_cont : ∀ i j : J, Continuous fun B : SL2C => Φ B i j)
    (h_holo : ∀ γ : ℂ → SL2C,
      (∀ r s : Fin 2, Differentiable ℂ fun z : ℂ => (γ z).1 r s) →
      ∀ i j : J, Differentiable ℂ fun z : ℂ => Φ (γ z) i j)
    {v : J → ℂ} (h_su2 : ∀ U : SU2, Φ (su2ToSL2C U) *ᵥ v = v) :
    ∀ B : SL2C, Φ B *ᵥ v = v := by
  let H_set : Set SL2C := { B : SL2C | Φ B *ᵥ v = v }
  have h_mul : ∀ {B₁ B₂ : SL2C}, B₁ ∈ H_set → B₂ ∈ H_set → B₁ * B₂ ∈ H_set := by
    intro B₁ B₂ h₁ h₂
    change Φ (B₁ * B₂) *ᵥ v = v
    rw [map_mul, ← Matrix.mulVec_mulVec, h₂, h₁]
  have h_closed : IsClosed H_set := by
    have h_eq_set : H_set = ⋂ i : J, { B : SL2C | (∑ j : J, Φ B i j * v j) = v i } := by
      ext B
      simp [H_set, funext_iff, Matrix.mulVec, dotProduct]
    rw [h_eq_set]
    refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun j _ => (h_cont i j).mul continuous_const
  have h_curve : ∀ γ : ℂ → SL2C,
      (∀ r s : Fin 2, Differentiable ℂ fun z : ℂ => (γ z).1 r s) →
      (∀ t : ℝ, γ (t : ℂ) ∈ H_set) →
      ∀ z : ℂ, γ z ∈ H_set := by
    intro γ hγ_diff hγ_real z
    change Φ (γ z) *ᵥ v = v
    ext i
    simp only [Matrix.mulVec, dotProduct]
    apply sub_eq_zero.mp
    refine eq_zero_of_differentiable_and_real_eq_zero
      (f := fun w : ℂ => (∑ j : J, Φ (γ w) i j * v j) - v i) ?_ (fun t => ?_) z
    · refine (Differentiable.fun_sum fun j _ => ?_).sub (differentiable_const _)
      exact (h_holo γ hγ_diff i j).mul (differentiable_const _)
    · have ht := congrFun (hγ_real t) i
      simp only [Matrix.mulVec, dotProduct] at ht
      exact sub_eq_zero.mpr ht
  have h_expDiag : ∀ z : ℂ, sl2cExpDiag z ∈ H_set := by
    refine h_curve sl2cExpDiag (fun r s => ?_) (fun t => ?_)
    · fin_cases r <;> fin_cases s
      · exact Complex.differentiable_exp.comp
          ((differentiable_const Complex.I).mul differentiable_id)
      · exact differentiable_const 0
      · exact differentiable_const 0
      · exact Complex.differentiable_exp.comp
          ((differentiable_const (-Complex.I)).mul differentiable_id)
    · have h_eq : sl2cExpDiag (t : ℂ) = su2ToSL2C (su2ExpDiag t) := rfl
      rw [h_eq]
      exact h_su2 (su2ExpDiag t)
  have h_diag : ∀ (a : ℂ) (ha : a ≠ 0), sl2cDiag a ha ∈ H_set := by
    intro a ha
    have h_eq : sl2cDiag a ha = sl2cExpDiag (-Complex.I * Complex.log a) := by
      ext i j
      fin_cases i <;> fin_cases j
      · change a = Complex.exp (Complex.I * (-Complex.I * Complex.log a))
        have hz : Complex.I * (-Complex.I * Complex.log a) = Complex.log a := by
          rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        rw [hz, Complex.exp_log ha]
      · rfl
      · rfl
      · change a⁻¹ = Complex.exp (-Complex.I * (-Complex.I * Complex.log a))
        have hz : -Complex.I * (-Complex.I * Complex.log a) = -Complex.log a := by
          rw [← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]
        rw [hz, Complex.exp_neg, Complex.exp_log ha]
    rw [h_eq]
    exact h_expDiag _
  have h_upper_real : ∀ r : ℝ, sl2cUpper (r : ℂ) ∈ H_set := by
    intro r
    let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
    have h_sqrt_ne : ∀ n, (Real.sqrt (ε n) : ℂ) ≠ 0 :=
      fun n => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hε_pos n)).ne'
    have h_inv_ne : ∀ n, ((Real.sqrt (ε n) : ℂ)⁻¹) ≠ 0 :=
      fun n => inv_ne_zero (h_sqrt_ne n)
    let g_seq : ℕ → SL2C := fun n =>
      sl2cDiag ((Real.sqrt (ε n) : ℂ)⁻¹) (h_inv_ne n) *
        su2ToSL2C (su2RotReal (-(ε n * r))) *
        sl2cDiag (Real.sqrt (ε n) : ℂ) (h_sqrt_ne n)
    have hg_mem : ∀ n, g_seq n ∈ H_set := fun n =>
      h_mul (h_mul (h_diag _ _) (h_su2 _)) (h_diag _ _)
    have hε_lim : Tendsto ε Filter.atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hεr_lim : Tendsto (fun n => ε n * r) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using hε_lim.mul (tendsto_const_nhds (x := r))
    have h_cos_lim : Tendsto (fun n => (Real.cos (ε n * r) : ℂ)) Filter.atTop (𝓝 (1 : ℂ)) := by
      have h1 := (Real.continuous_cos.tendsto 0).comp hεr_lim
      rw [Real.cos_zero] at h1
      have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
      rw [Complex.ofReal_one] at h2
      exact h2
    have h_sin_div : Tendsto (fun n => ((Real.sin (ε n * r) / ε n : ℝ) : ℂ))
        Filter.atTop (𝓝 (r : ℂ)) := by
      refine (Complex.continuous_ofReal.tendsto r).comp ?_
      by_cases hr : r = 0
      · subst hr
        simp
      · have h_nhds : Tendsto (fun n => ε n * r) Filter.atTop (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨hεr_lim,
            Filter.Eventually.of_forall fun n => mul_ne_zero (hε_pos n).ne' hr⟩
        have h_sl : Tendsto (fun t : ℝ => t⁻¹ • (Real.sin (0 + t) - Real.sin 0))
            (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
          simpa using (Real.hasDerivAt_sin 0).tendsto_slope_zero
        have h_comp := (tendsto_const_nhds (x := r)).mul (h_sl.comp h_nhds)
        rw [mul_one] at h_comp
        refine h_comp.congr' (Filter.Eventually.of_forall fun n => ?_)
        dsimp only [Function.comp_apply, smul_eq_mul]
        rw [zero_add, Real.sin_zero, sub_zero]
        have hε_ne : ε n ≠ 0 := (hε_pos n).ne'
        field_simp [hr, hε_ne]
    have h_sin_mul : Tendsto (fun n => ((-(ε n * Real.sin (ε n * r)) : ℝ) : ℂ))
        Filter.atTop (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto (fun n => -(ε n * Real.sin (ε n * r))) Filter.atTop (𝓝 (0 : ℝ)) := by
        simpa using (hε_lim.mul ((Real.continuous_sin.tendsto 0).comp hεr_lim)).neg
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    have hg_lim : Tendsto g_seq Filter.atTop (𝓝 (sl2cUpper (r : ℂ))) := by
      refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
      fin_cases i <;> fin_cases j <;> dsimp only
      · refine h_cos_lim.congr' (Filter.Eventually.of_forall fun n => ?_)
        have hc_ne := h_sqrt_ne n
        simp only [g_seq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [sl2cDiag, su2ToSL2C, su2RotReal]
        rw [Real.cos_neg]
        field_simp [hc_ne]
        ring
      · refine h_sin_div.congr' (Filter.Eventually.of_forall fun n => ?_)
        have h_sq : (Real.sqrt (ε n) : ℂ) * (Real.sqrt (ε n) : ℂ) = (ε n : ℂ) := by
          norm_cast
          exact Real.mul_self_sqrt (hε_pos n).le
        simp only [g_seq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [sl2cDiag, su2ToSL2C, su2RotReal]
        rw [Real.sin_neg, Complex.ofReal_neg]
        push_cast
        rw [div_eq_mul_inv, ← h_sq, mul_inv]
        ring
      · refine h_sin_mul.congr' (Filter.Eventually.of_forall fun n => ?_)
        have h_sq : (Real.sqrt (ε n) : ℂ) * (Real.sqrt (ε n) : ℂ) = (ε n : ℂ) := by
          norm_cast
          exact Real.mul_self_sqrt (hε_pos n).le
        simp only [g_seq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [sl2cDiag, su2ToSL2C, su2RotReal]
        rw [Real.sin_neg, Complex.ofReal_neg, inv_inv]
        push_cast
        rw [← h_sq]
        ring
      · refine h_cos_lim.congr' (Filter.Eventually.of_forall fun n => ?_)
        have hc_ne := h_sqrt_ne n
        simp only [g_seq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [sl2cDiag, su2ToSL2C, su2RotReal]
        rw [Real.cos_neg, inv_inv]
        field_simp [hc_ne]
        ring
    exact h_closed.mem_of_tendsto hg_lim (Filter.Eventually.of_forall hg_mem)
  have h_upper : ∀ z : ℂ, sl2cUpper z ∈ H_set := by
    refine h_curve sl2cUpper (fun r s => ?_) h_upper_real
    fin_cases r <;> fin_cases s
    · exact differentiable_const 1
    · exact differentiable_id
    · exact differentiable_const 0
    · exact differentiable_const 1
  have h_lower : ∀ z : ℂ, sl2cLower z ∈ H_set := by
    intro z
    have h_eq : sl2cLower z =
        su2ToSL2C (su2RotReal (Real.pi / 2)) * sl2cUpper (-z) *
          su2ToSL2C (su2RotReal (-(Real.pi / 2))) := by
      apply Subtype.ext
      change (sl2cLower z).1 =
        (su2ToSL2C (su2RotReal (Real.pi / 2))).1 * (sl2cUpper (-z)).1 *
          (su2ToSL2C (su2RotReal (-(Real.pi / 2)))).1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2cLower, sl2cUpper, su2ToSL2C, su2RotReal,
          Matrix.mul_apply, Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [h_eq]
    exact h_mul (h_mul (h_su2 _) (h_upper (-z))) (h_su2 _)
  intro B
  have hdet : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact B.2
  by_cases hc : B.1 1 0 = 0
  · have ha : B.1 0 0 ≠ 0 := by
      intro ha0
      rw [ha0, hc, zero_mul, mul_zero, sub_self] at hdet
      exact zero_ne_one hdet
    have h_decomp : B = sl2cUpper (B.1 0 1 * B.1 0 0) * sl2cDiag (B.1 0 0) ha := by
      apply Subtype.ext
      change B.1 = (sl2cUpper (B.1 0 1 * B.1 0 0)).1 * (sl2cDiag (B.1 0 0) ha).1
      ext i j
      fin_cases i <;> fin_cases j
      · simp [sl2cUpper, sl2cDiag, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [sl2cUpper, sl2cDiag, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc,
          mul_inv_cancel₀ ha]
      · simp [sl2cUpper, sl2cDiag, Matrix.mul_apply, Fin.sum_univ_two, hc]
      · change B.1 1 1 = ((sl2cUpper (B.1 0 1 * B.1 0 0)).1 * (sl2cDiag (B.1 0 0) ha).1) 1 1
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [sl2cUpper, sl2cDiag]
        rw [zero_mul, zero_add, one_mul]
        rw [hc, mul_zero, sub_zero] at hdet
        exact eq_inv_of_mul_eq_one_right hdet
    rw [h_decomp]
    exact h_mul (h_upper _) (h_diag _ ha)
  · have h_decomp : B =
        sl2cUpper ((B.1 0 0 - 1) / B.1 1 0) * sl2cLower (B.1 1 0) *
          sl2cUpper ((B.1 1 1 - 1) / B.1 1 0) := by
      apply Subtype.ext
      change B.1 = (sl2cUpper ((B.1 0 0 - 1) / B.1 1 0)).1 * (sl2cLower (B.1 1 0)).1 *
        (sl2cUpper ((B.1 1 1 - 1) / B.1 1 0)).1
      ext i j
      fin_cases i <;> fin_cases j
      · simp [sl2cUpper, sl2cLower, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc]
        ring
      · simp [sl2cUpper, sl2cLower, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc]
        linear_combination -hdet
      · simp [sl2cUpper, sl2cLower, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [sl2cUpper, sl2cLower, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc]
        ring
    rw [h_decomp]
    exact h_mul (h_mul (h_upper _) (h_lower _)) (h_upper _)

def repTensorHom (R : HolomorphicLorentzRep ι) (n : ℕ) :
    (SL2C × SL2C) →* Matrix (Fin n → ι) (Fin n → ι) ℂ where
  toFun g α β := ∏ i : Fin n, R.σ g (α i) (β i)
  map_one' := by
    ext α β
    rw [map_one]
    by_cases h : α = β
    · subst h
      simp
    · rw [Matrix.one_apply_ne h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
  map_mul' g₁ g₂ := by
    ext α γ
    simp only [Matrix.mul_apply, map_mul]
    have h_ps : ∀ (A B : ι → ι → ℂ),
        (∏ i : Fin n, ∑ k : ι, A (α i) k * B k (γ i)) =
          ∑ β : Fin n → ι, (∏ i : Fin n, A (α i) (β i)) * (∏ i : Fin n, B (β i) (γ i)) := by
      intro A B
      simp_rw [← Finset.prod_mul_distrib]
      rw [Fintype.prod_sum]
    exact h_ps (R.σ g₁) (R.σ g₂)

lemma isPoly_repTensorHom_entry (R : HolomorphicLorentzRep ι) (n : ℕ)
    (α β : Fin n → ι) :
    IsPoly fun p : SL2C × SL2C => repTensorHom R n p α β := by
  change IsPoly fun p : SL2C × SL2C => ∏ i ∈ (Finset.univ : Finset (Fin n)), R.σ p (α i) (β i)
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simpa using IsPoly.const 1) ?_
  intro i s hi ih
  simp only [Finset.prod_insert hi]
  exact IsPoly.mul (R.polynomial (α i) (β i)) ih

private lemma isPoly_contragredient_entry (R : HolomorphicLorentzRep ι) (n : ℕ)
    (α β : Fin n → ι) :
    IsPoly fun p : SL2C × SL2C =>
      repTensorHom R n (p.1, contragredientSL2C p.1) α β := by
  rcases isPoly_repTensorHom_entry R n α β with ⟨P, hP⟩
  have h_ind : ∀ Q : MvPolynomial PolyVar ℂ,
      IsPoly fun p : SL2C × SL2C =>
        MvPolynomial.eval (polyPt (p.1, contragredientSL2C p.1)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using IsPoly.const a
    | add Q₁ Q₂ ih₁ ih₂ =>
      simpa only [map_add] using ih₁.add ih₂
    | mul_X Q₁ v ih₁ =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine ih₁.mul ?_
      rcases v with ⟨r, s⟩ | ⟨r, s⟩
      · exact IsPoly.coordA r s
      · fin_cases r <;> fin_cases s
        · refine ⟨MvPolynomial.X (Sum.inl (1, 1)), fun p => ?_⟩
          simp [polyPt, (contragredientSL2C_entries p.1).1]
        · refine ⟨-MvPolynomial.X (Sum.inl (1, 0)), fun p => ?_⟩
          simp [polyPt, (contragredientSL2C_entries p.1).2.1]
        · refine ⟨-MvPolynomial.X (Sum.inl (0, 1)), fun p => ?_⟩
          simp [polyPt, (contragredientSL2C_entries p.1).2.2.1]
        · refine ⟨MvPolynomial.X (Sum.inl (0, 0)), fun p => ?_⟩
          simp [polyPt, (contragredientSL2C_entries p.1).2.2.2]
  rcases h_ind P with ⟨Q, hQ⟩
  exact ⟨Q, fun p => (hP (p.1, contragredientSL2C p.1)).trans (hQ p)⟩

def OSPositiveTimeTwoPointPowerBound (𝒮 : SchwingerFamily ι) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (α : Fin 2 → ι) (t : ℝ), 0 < t →
      ‖𝒮 2 α ![0, euclidTimeVec t]‖ ≤ C * (1 + t + t⁻¹) ^ K

private def posSingleTimeVec (ε : ℝ) (hε : 0 < ε) : posOrderedEuclidN 1 :=
  ⟨![euclidTimeVec ε], ⟨fun i => by
    fin_cases i
    simp [euclidTimeVec, hε], fun i hi => by omega⟩⟩

private def osSingleTimeConfig (γ : ι) (ε : ℝ) (hε : 0 < ε) : OSConfig ι :=
  ⟨1, (fun _ => γ, posSingleTimeVec ε hε)⟩

private noncomputable def osTwoPointRestSlice
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ε : ℝ) (hε : 0 < ε) (α : Fin 2 → ι) (s : ℂ) : ℂ :=
  let D := hOS.toReflectionPositiveData
  let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
  let Z_tot := canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
  ∑ β₀ : ι, star (S.C (α 0) β₀) *
    ⟪osBasis D (osSingleTimeConfig β₀ ε hε),
      Z_tot (s - ((2 * ε : ℝ) : ℂ)) (osBasis D (osSingleTimeConfig (α 1) ε hε))⟫_ℂ

private lemma differentiableOn_osTwoPointRestSlice
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ε : ℝ) (hε : 0 < ε) (α : Fin 2 → ι) :
    DifferentiableOn ℂ (osTwoPointRestSlice hOS hcluster ε hε α) { s : ℂ | 2 * ε < s.re } := by
  let D := hOS.toReflectionPositiveData
  let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
  let Z_tot := canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
  unfold osTwoPointRestSlice
  refine DifferentiableOn.fun_sum fun β₀ _ => ?_
  refine (differentiableOn_const _).mul ?_
  let L : (OSHilbert D →L[ℂ] OSHilbert D) →L[ℂ] ℂ :=
    (innerSL ℂ (osBasis D (osSingleTimeConfig β₀ ε hε))).comp
      (ContinuousLinearMap.apply ℂ (OSHilbert D) (osBasis D (osSingleTimeConfig (α 1) ε hε)))
  have h_sub : DifferentiableOn ℂ (fun s : ℂ => s - ((2 * ε : ℝ) : ℂ))
      { s : ℂ | 2 * ε < s.re } :=
    (differentiable_id.sub (differentiable_const _)).differentiableOn
  have h_maps : Set.MapsTo (fun s : ℂ => s - ((2 * ε : ℝ) : ℂ))
      { s : ℂ | 2 * ε < s.re } { z : ℂ | 0 < z.re } := by
    intro s hs
    change 2 * ε < s.re at hs
    change 0 < (s - ((2 * ε : ℝ) : ℂ)).re
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  exact L.differentiable.comp_differentiableOn
    ((differentiableOn_canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr
      hOS.os0_smooth).comp h_sub h_maps)

private lemma osTwoPointRestSlice_real_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ε : ℝ) (hε : 0 < ε) (α : Fin 2 → ι) {t : ℝ} (ht : 2 * ε < t) :
    osTwoPointRestSlice hOS hcluster ε hε α (t : ℂ) = 𝒮 2 α ![0, euclidTimeVec t] := by
  let D := hOS.toReflectionPositiveData
  let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
  let τ : ℝ := t - 2 * ε
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  have h_sub_eq : (t : ℂ) - ((2 * ε : ℝ) : ℂ) = (τ : ℂ) := by
    dsimp [τ]
    push_cast
    ring
  have hτ_rhp : (τ : ℂ) ∈ rightHalfPlane := by
    change 0 ≤ ((τ : ℝ) : ℂ).re
    simpa using hτ
  have hZ : canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
      (τ : ℂ) = osContractionSemigroup D hcontr τ hτ := by
    rw [canonicalOSHolomorphicSemigroupTotal_eq D hOS.os1_translation hcontr hOS.os0_smooth hτ_rhp]
    exact (canonicalOSHolomorphicSemigroup D hOS.os1_translation hcontr hOS.os0_smooth).real_eq τ hτ
  have h_act : osContractionSemigroup D hcontr τ hτ
      (osBasis D (osSingleTimeConfig (α 1) ε hε)) =
      osBasis D (osConfigTimeShift τ hτ (osSingleTimeConfig (α 1) ε hε)) := by
    dsimp [osBasis]
    rw [osContractionSemigroup_toOSHilbert]
    dsimp [osTimeShiftLM]
    rw [osLiftConfigMap_osBasisPre]
  let B_cfg := osConfigTimeShift τ hτ (osSingleTimeConfig (α 1) ε hε)
  have h_sum_step : osTwoPointRestSlice hOS hcluster ε hε α (t : ℂ) =
      ∑ β₀ : ι, star (S.C (α 0) β₀) *
        osKernel S D.𝒮 (osSingleTimeConfig β₀ ε hε) B_cfg := by
    refine Finset.sum_congr rfl fun β₀ _ => ?_
    congr 1
    change ⟪osBasis D (osSingleTimeConfig β₀ ε hε),
      canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
        ((t : ℂ) - ((2 * ε : ℝ) : ℂ)) (osBasis D (osSingleTimeConfig (α 1) ε hε))⟫_ℂ = _
    rw [h_sub_eq, hZ, h_act, inner_osBasis]
  have h_pt : (fun m : Fin 2 =>
      osConcatPoint 1 1 (posSingleTimeVec ε hε).val B_cfg.2.2.val m + euclidTimeVec ε) =
      ![0, euclidTimeVec t] := by
    ext m μ
    dsimp only [B_cfg, osConfigTimeShift, osSingleTimeConfig]
    fin_cases m
    · change osConcatPoint 1 1 (posSingleTimeVec ε hε).val
          (fun i => (posSingleTimeVec ε hε).val i + euclidTimeVec τ)
          (Fin.castAdd 1 (0 : Fin 1)) μ + euclidTimeVec ε μ = (0 : Fin 4 → ℝ) μ
      rw [osConcatPoint_castAdd]
      dsimp [posSingleTimeVec, euclidTimeReflectRev]
      rw [euclidTimeReflect_euclidTimeVec]
      simp
    · change osConcatPoint 1 1 (posSingleTimeVec ε hε).val
          (fun i => (posSingleTimeVec ε hε).val i + euclidTimeVec τ)
          (Fin.natAdd 1 (0 : Fin 1)) μ + euclidTimeVec ε μ = euclidTimeVec t μ
      rw [osConcatPoint_natAdd]
      dsimp [posSingleTimeVec]
      have h_sum : euclidTimeVec ε + euclidTimeVec τ + euclidTimeVec ε = euclidTimeVec t := by
        rw [← euclidTimeVec_add, ← euclidTimeVec_add]
        congr 1
        dsimp [τ]
        ring
      exact congrFun h_sum μ
  have h_ord : osConcatPoint 1 1 (posSingleTimeVec ε hε).val B_cfg.2.2.val ∈ orderedEuclidN 2 :=
    osConcatPoint_mem_orderedEuclidN 1 1 (posSingleTimeVec ε hε).property B_cfg.2.2.property
  have h_ker : ∀ β₀ : ι,
      osKernel S D.𝒮 (osSingleTimeConfig β₀ ε hε) B_cfg =
        ∑ γ₀ : ι, S.C β₀ γ₀ * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t] := by
    intro β₀
    dsimp [osKernel, osSingleTimeConfig]
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    refine Finset.sum_congr rfl fun γ₀ _ => ?_
    simp only [Fin.prod_univ_one]
    congr 1
    have h_tr := hOS.os1_translation 2
      (osConcatIdx 1 1 (fun _ => γ₀) (fun _ => α 1))
      (osConcatPoint 1 1 (posSingleTimeVec ε hε).val B_cfg.2.2.val) h_ord (euclidTimeVec ε)
    rw [h_pt] at h_tr
    change 𝒮 2 (osConcatIdx 1 1 (fun _ => γ₀) (fun _ => α 1))
      (osConcatPoint 1 1 (posSingleTimeVec ε hε).val B_cfg.2.2.val) = _
    rw [← h_tr]
    have h_idx : osConcatIdx 1 1 (fun _ : Fin 1 => γ₀) (fun _ : Fin 1 => α 1) = ![γ₀, α 1] := by
      ext m
      fin_cases m <;> rfl
    rw [h_idx]
  rw [h_sum_step]
  have h_ker_sum :
      (∑ β₀ : ι, star (S.C (α 0) β₀) * osKernel S D.𝒮 (osSingleTimeConfig β₀ ε hε) B_cfg) =
        ∑ β₀ : ι, ∑ γ₀ : ι,
          star (S.C (α 0) β₀) * (S.C β₀ γ₀ * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t]) := by
    refine Finset.sum_congr rfl fun β₀ _ => ?_
    rw [h_ker β₀, Finset.mul_sum]
  rw [h_ker_sum, Finset.sum_comm]
  have h_collapse : ∀ γ₀ : ι,
      (∑ β₀ : ι, star (S.C (α 0) β₀) * (S.C β₀ γ₀ * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t])) =
        (if α 0 = γ₀ then 1 else 0) * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t] := by
    intro γ₀
    have h_sum_eq : (∑ β₀ : ι, star (S.C (α 0) β₀) * S.C β₀ γ₀) =
        (S.C.map star * S.C) (α 0) γ₀ := by
      simp [Matrix.mul_apply]
    have h_id := congrFun (congrFun (starStructure_map_star_mul_self S) (α 0)) γ₀
    calc (∑ β₀ : ι, star (S.C (α 0) β₀) * (S.C β₀ γ₀ * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t]))
        = (∑ β₀ : ι, star (S.C (α 0) β₀) * S.C β₀ γ₀) *
            𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t] := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = (if α 0 = γ₀ then 1 else 0) * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t] := by
            rw [h_sum_eq, h_id]
            simp [Matrix.one_apply]
  have h_final :
      (∑ γ₀ : ι, ∑ β₀ : ι,
        star (S.C (α 0) β₀) * (S.C β₀ γ₀ * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t])) =
        𝒮 2 ![α 0, α 1] ![0, euclidTimeVec t] := by
    calc _ = ∑ γ₀ : ι, (if α 0 = γ₀ then 1 else 0) * 𝒮 2 ![γ₀, α 1] ![0, euclidTimeVec t] :=
          Finset.sum_congr rfl fun γ₀ _ => h_collapse γ₀
      _ = 𝒮 2 ![α 0, α 1] ![0, euclidTimeVec t] := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h_final]
  have h_α : ![α 0, α 1] = α := by
    ext i
    fin_cases i <;> rfl
  rw [h_α]

private lemma osTwoPointRestSlice_congr
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (α : Fin 2 → ι)
    {s : ℂ} (hs : 2 * max ε₁ ε₂ < s.re) :
    osTwoPointRestSlice hOS hcluster ε₁ hε₁ α s =
      osTwoPointRestSlice hOS hcluster ε₂ hε₂ α s := by
  let a : ℝ := 2 * max ε₁ ε₂
  have h_sub₁ : { w : ℂ | a < w.re } ⊆ { w : ℂ | 2 * ε₁ < w.re } := fun w hw => by
    change a < w.re at hw
    change 2 * ε₁ < w.re
    linarith [le_max_left ε₁ ε₂]
  have h_sub₂ : { w : ℂ | a < w.re } ⊆ { w : ℂ | 2 * ε₂ < w.re } := fun w hw => by
    change a < w.re at hw
    change 2 * ε₂ < w.re
    linarith [le_max_right ε₁ ε₂]
  refine eq_on_re_gt_of_real_gt_eq
    ((differentiableOn_osTwoPointRestSlice hOS hcluster ε₁ hε₁ α).mono h_sub₁)
    ((differentiableOn_osTwoPointRestSlice hOS hcluster ε₂ hε₂ α).mono h_sub₂)
    (fun t ht => ?_) s hs
  have ht₁ : 2 * ε₁ < t := by dsimp [a] at ht; linarith [le_max_left ε₁ ε₂]
  have ht₂ : 2 * ε₂ < t := by dsimp [a] at ht; linarith [le_max_right ε₁ ε₂]
  rw [osTwoPointRestSlice_real_eq hOS hcluster ε₁ hε₁ α ht₁,
      osTwoPointRestSlice_real_eq hOS hcluster ε₂ hε₂ α ht₂]

noncomputable def osTwoPointRestH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (α : Fin 2 → ι) (s : ℂ) : ℂ :=
  if hs : 0 < s.re then
    osTwoPointRestSlice hOS hcluster (s.re / 4) (by linarith) α s
  else 0

theorem differentiableOn_osTwoPointRestH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (α : Fin 2 → ι) :
    DifferentiableOn ℂ (osTwoPointRestH hOS hcluster α) { s : ℂ | 0 < s.re } := by
  intro s₀ hs₀
  change 0 < s₀.re at hs₀
  let ε₀ : ℝ := s₀.re / 3
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  let V : Set ℂ := { s : ℂ | 2 * ε₀ < s.re }
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_V : s₀ ∈ V := by
    change 2 * (s₀.re / 3) < s₀.re
    linarith
  have h_diff_slice : DifferentiableAt ℂ (osTwoPointRestSlice hOS hcluster ε₀ hε₀ α) s₀ :=
    (differentiableOn_osTwoPointRestSlice hOS hcluster ε₀ hε₀ α).differentiableAt
      (hV_open.mem_nhds hs₀_V)
  have h_ev : osTwoPointRestH hOS hcluster α =ᶠ[𝓝 s₀]
      osTwoPointRestSlice hOS hcluster ε₀ hε₀ α := by
    filter_upwards [hV_open.mem_nhds hs₀_V] with s hs
    change 2 * ε₀ < s.re at hs
    have hs_pos : 0 < s.re := by linarith
    unfold osTwoPointRestH
    rw [dite_eq_left hs_pos]
    refine osTwoPointRestSlice_congr hOS hcluster (by linarith) hε₀ α ?_
    have h_max : 2 * max (s.re / 4) ε₀ < s.re := by
      rcases max_choice (s.re / 4) ε₀ with h_eq | h_eq <;> rw [h_eq] <;> linarith
    exact h_max
  exact (h_diff_slice.congr_of_eventuallyEq h_ev).differentiableWithinAt

theorem analyticOn_osTwoPointRestH
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (α : Fin 2 → ι) :
    AnalyticOn ℂ (osTwoPointRestH hOS hcluster α) { s : ℂ | 0 < s.re } :=
  (differentiableOn_osTwoPointRestH hOS hcluster α).analyticOn
    (isOpen_lt continuous_const Complex.continuous_re)

theorem osTwoPointRestH_real_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (α : Fin 2 → ι) {t : ℝ} (ht : 0 < t) :
    osTwoPointRestH hOS hcluster α (t : ℂ) = 𝒮 2 α ![0, euclidTimeVec t] := by
  have ht_re : 0 < ((t : ℝ) : ℂ).re := by simpa using ht
  unfold osTwoPointRestH
  rw [dite_eq_left ht_re]
  have hε_pos : 0 < ((t : ℝ) : ℂ).re / 4 := by
    simp only [Complex.ofReal_re]
    linarith
  have ht_gt : 2 * (((t : ℝ) : ℂ).re / 4) < t := by
    simp only [Complex.ofReal_re]
    linarith
  exact osTwoPointRestSlice_real_eq hOS hcluster (((t : ℝ) : ℂ).re / 4) hε_pos α ht_gt

private def contragredientProdHom : SL2C →* (SL2C × SL2C) where
  toFun B := (B, contragredientSL2C B)
  map_one' := by simp
  map_mul' A B := by simp

theorem osTwoPointRestH_stabilizer
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (B : SL2C) {s : ℂ} (hs : 0 < s.re) :
    repTensorHom R 2 (B, contragredientSL2C B) *ᵥ
        (fun β : Fin 2 → ι => osTwoPointRestH hOS hcluster β s) =
      fun α : Fin 2 → ι => osTwoPointRestH hOS hcluster α s := by
  let Φ : SL2C →* Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ :=
    (repTensorHom R 2).comp contragredientProdHom
  refine su2_to_sl2c_stabilizer_lift Φ
    (fun α β => ?_) (fun γ hγ α β => ?_) (fun U => ?_) B
  · have h_eq : (fun X : SL2C => Φ X α β) =
        (fun p : SL2C × SL2C => repTensorHom R 2 (p.1, contragredientSL2C p.1) α β) ∘
          (fun X : SL2C => (X, (1 : SL2C))) := rfl
    rw [h_eq]
    exact (continuous_isPoly (isPoly_contragredient_entry R 2 α β)).comp
      (continuous_id.prodMk continuous_const)
  · have h_eq : (fun z : ℂ => Φ (γ z) α β) =
        fun z : ℂ => repTensorHom R 2 ((γ z, (1 : SL2C)).1,
          contragredientSL2C (γ z, (1 : SL2C)).1) α β := rfl
    rw [h_eq]
    exact differentiable_isPoly_comp (isPoly_contragredient_entry R 2 α β)
      (g := fun z => (γ z, (1 : SL2C))) hγ (fun _ _ => differentiable_const _)
  · ext α
    simp only [Φ, MonoidHom.comp_apply, contragredientProdHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.mulVec, dotProduct]
    refine eq_on_re_gt_of_real_gt_eq
      (f₁ := fun w : ℂ => ∑ β : Fin 2 → ι,
        repTensorHom R 2 (su2ToSL2C U, contragredientSL2C (su2ToSL2C U)) α β *
          osTwoPointRestH hOS hcluster β w)
      (f₂ := osTwoPointRestH hOS hcluster α) ?_
      (differentiableOn_osTwoPointRestH hOS hcluster α) (fun t ht => ?_) s hs
    · exact DifferentiableOn.fun_sum fun β _ =>
        (differentiableOn_const _).mul (differentiableOn_osTwoPointRestH hOS hcluster β)
    · rw [osTwoPointRestH_real_eq hOS hcluster α ht, contragredientSL2C_su2ToSL2C U]
      have h_rhs_eq : ∀ β : Fin 2 → ι,
          osTwoPointRestH hOS hcluster β (t : ℂ) = 𝒮 2 β ![0, euclidTimeVec t] :=
        fun β => osTwoPointRestH_real_eq hOS hcluster β ht
      simp_rw [h_rhs_eq]
      have h_ord : (![0, euclidTimeVec t] : Fin 2 → Fin 4 → ℝ) ∈ orderedEuclidN 2 := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [euclidTimeVec] using ht
      have h_fix : euclidRotN 2 U (su2Conj U) ![0, euclidTimeVec t] = ![0, euclidTimeVec t] := by
        ext i μ
        fin_cases i
        · change ((euclidRotOfSU2 U (su2Conj U)).mulVec 0) μ = (0 : Fin 4 → ℝ) μ
          simp
        · change ((euclidRotOfSU2 U (su2Conj U)).mulVec (euclidTimeVec t)) μ = euclidTimeVec t μ
          rw [euclidRotOfSU2_mulVec, euclidRotApply_su2Conj_euclidTimeVec]
      have h_rot := hOS.os1_rotation 2 U (su2Conj U) ![0, euclidTimeVec t] h_ord
        (by rwa [h_fix]) α
      rw [h_fix] at h_rot
      exact h_rot.symm

lemma osOnePoint_sl2c_covariant
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (A B : SL2C) :
    repTensorHom R 1 (A, B) *ᵥ (fun β : Fin 1 → ι => 𝒮 1 β 0) =
      fun α : Fin 1 → ι => 𝒮 1 α 0 := by
  have h_ord0 : (0 : Fin 1 → Fin 4 → ℝ) ∈ orderedEuclidN 1 := fun _ hi => by omega
  have h_rot0 : ∀ U V : SU2, euclidRotN 1 U V 0 = (0 : Fin 1 → Fin 4 → ℝ) := by
    intro U V
    ext i μ
    change ((euclidRotOfSU2 U V).mulVec 0) μ = 0
    simp
  let ΦL : SL2C →* Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ :=
    (repTensorHom R 1).comp (MonoidHom.inl SL2C SL2C)
  let ΦR : SL2C →* Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ :=
    (repTensorHom R 1).comp (MonoidHom.inr SL2C SL2C)
  have hL : ΦL A *ᵥ (fun β : Fin 1 → ι => 𝒮 1 β 0) = fun α : Fin 1 → ι => 𝒮 1 α 0 := by
    refine su2_to_sl2c_stabilizer_lift ΦL
      (fun α β => (continuous_isPoly (isPoly_repTensorHom_entry R 1 α β)).comp
        (continuous_id.prodMk continuous_const))
      (fun γ hγ α β => differentiable_isPoly_comp (isPoly_repTensorHom_entry R 1 α β)
        (g := fun z => (γ z, (1 : SL2C))) hγ (fun _ _ => differentiable_const _))
      (fun U => ?_) A
    ext α
    have h := hOS.os1_rotation 1 U 1 0 h_ord0 (by rw [h_rot0]; exact h_ord0) α
    rw [h_rot0] at h
    have h1 : su2ToSL2C 1 = (1 : SL2C) := by ext r s; rfl
    rw [h1] at h
    exact h.symm
  have hR : ΦR B *ᵥ (fun β : Fin 1 → ι => 𝒮 1 β 0) = fun α : Fin 1 → ι => 𝒮 1 α 0 := by
    refine su2_to_sl2c_stabilizer_lift ΦR
      (fun α β => (continuous_isPoly (isPoly_repTensorHom_entry R 1 α β)).comp
        (continuous_const.prodMk continuous_id))
      (fun γ hγ α β => differentiable_isPoly_comp (isPoly_repTensorHom_entry R 1 α β)
        (g := fun z => ((1 : SL2C), γ z)) (fun _ _ => differentiable_const _) hγ)
      (fun V => ?_) B
    ext α
    have h := hOS.os1_rotation 1 1 V 0 h_ord0 (by rw [h_rot0]; exact h_ord0) α
    rw [h_rot0] at h
    have h1 : su2ToSL2C 1 = (1 : SL2C) := by ext r s; rfl
    rw [h1] at h
    exact h.symm
  have h_prod : (A, B) = (A, (1 : SL2C)) * ((1 : SL2C), B) := by simp
  rw [h_prod, map_mul, ← Matrix.mulVec_mulVec]
  change ΦL A *ᵥ (ΦR B *ᵥ fun β : Fin 1 → ι => 𝒮 1 β 0) = _
  rw [hR, hL]

theorem norm_osTwoPointRestH_le_of_powerBound
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hpow : OSPositiveTimeTwoPointPowerBound 𝒮) :
    ∃ (C_r : ℝ) (K : ℕ), 0 ≤ C_r ∧
      ∀ (α : Fin 2 → ι) {s : ℂ}, 0 < s.re →
        ‖osTwoPointRestH hOS hcluster α s‖ ≤
          C_r * (1 + ‖s‖) ^ K * (1 + (s.re)⁻¹) ^ K := by
  rcases hpow with ⟨C, K, hC_nn, hC_bd⟩
  let D := hOS.toReflectionPositiveData
  let hcontr := osContractionCondition_of_timeCluster D hOS.os1_translation hcluster
  let C_star : ℝ := ∑ a : ι, ∑ b : ι, ‖S.C a b‖
  have hC_star_nn : 0 ≤ C_star :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C_star * C_star * C * 2 ^ K, K, by positivity, fun α {s} hs => ?_⟩
  let ε : ℝ := s.re / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have h2ε : 0 < 2 * ε := by linarith
  have h_norm_sq : ∀ γ : ι,
      ‖osBasis D (osSingleTimeConfig γ ε hε)‖ ^ 2 ≤
        C_star * (C * (1 + 2 * ε + (2 * ε)⁻¹) ^ K) := by
    intro γ
    have h_sq_re : ‖osBasis D (osSingleTimeConfig γ ε hε)‖ ^ 2 =
        (osKernel S D.𝒮 (osSingleTimeConfig γ ε hε) (osSingleTimeConfig γ ε hε)).re := by
      have h := norm_sq_eq_re_inner (𝕜 := ℂ) (osBasis D (osSingleTimeConfig γ ε hε))
      rwa [inner_osBasis] at h
    rw [h_sq_re]
    have h_re_le : (osKernel S D.𝒮 (osSingleTimeConfig γ ε hε) (osSingleTimeConfig γ ε hε)).re ≤
        ‖osKernel S D.𝒮 (osSingleTimeConfig γ ε hε) (osSingleTimeConfig γ ε hε)‖ :=
      Complex.re_le_norm _
    refine h_re_le.trans ?_
    have h_pt : (fun m : Fin 2 =>
        osConcatPoint 1 1 (posSingleTimeVec ε hε).val (posSingleTimeVec ε hε).val m +
          euclidTimeVec ε) = ![0, euclidTimeVec (2 * ε)] := by
      ext m μ
      fin_cases m
      · change osConcatPoint 1 1 (posSingleTimeVec ε hε).val (posSingleTimeVec ε hε).val
            (Fin.castAdd 1 (0 : Fin 1)) μ + euclidTimeVec ε μ = (0 : Fin 4 → ℝ) μ
        rw [osConcatPoint_castAdd]
        dsimp [posSingleTimeVec, euclidTimeReflectRev]
        rw [euclidTimeReflect_euclidTimeVec]
        simp
      · change osConcatPoint 1 1 (posSingleTimeVec ε hε).val (posSingleTimeVec ε hε).val
            (Fin.natAdd 1 (0 : Fin 1)) μ + euclidTimeVec ε μ = euclidTimeVec (2 * ε) μ
        rw [osConcatPoint_natAdd]
        dsimp [posSingleTimeVec]
        have h_sum : euclidTimeVec ε + euclidTimeVec ε = euclidTimeVec (2 * ε) := by
          rw [← euclidTimeVec_add]
          congr 1
          ring
        exact congrFun h_sum μ
    have h_ord := osConcatPoint_mem_orderedEuclidN 1 1
      (posSingleTimeVec ε hε).property (posSingleTimeVec ε hε).property
    have h_ker_eq : osKernel S D.𝒮 (osSingleTimeConfig γ ε hε) (osSingleTimeConfig γ ε hε) =
        ∑ δ : ι, S.C γ δ * 𝒮 2 ![δ, γ] ![0, euclidTimeVec (2 * ε)] := by
      dsimp [osKernel, osSingleTimeConfig]
      rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
      refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [Fin.prod_univ_one]
      congr 1
      have h_tr := hOS.os1_translation 2
        (osConcatIdx 1 1 (fun _ => δ) (fun _ => γ))
        (osConcatPoint 1 1 (posSingleTimeVec ε hε).val (posSingleTimeVec ε hε).val) h_ord
        (euclidTimeVec ε)
      rw [h_pt] at h_tr
      change 𝒮 2 (osConcatIdx 1 1 (fun _ => δ) (fun _ => γ))
        (osConcatPoint 1 1 (posSingleTimeVec ε hε).val (posSingleTimeVec ε hε).val) = _
      rw [← h_tr]
      have h_idx : osConcatIdx 1 1 (fun _ : Fin 1 => δ) (fun _ : Fin 1 => γ) = ![δ, γ] := by
        ext m
        fin_cases m <;> rfl
      rw [h_idx]
    rw [h_ker_eq]
    have h_sum_norm : ‖∑ δ : ι, S.C γ δ * 𝒮 2 ![δ, γ] ![0, euclidTimeVec (2 * ε)]‖ ≤
        (∑ δ : ι, ‖S.C γ δ‖) * (C * (1 + 2 * ε + (2 * ε)⁻¹) ^ K) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC_bd ![δ, γ] (2 * ε) h2ε) (norm_nonneg _)
    have h_le_Cstar : (∑ δ : ι, ‖S.C γ δ‖) ≤ C_star :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ γ)
    exact h_sum_norm.trans
      (mul_le_mul_of_nonneg_right h_le_Cstar (by positivity))
  unfold osTwoPointRestH
  rw [dite_eq_left hs]
  change ‖osTwoPointRestSlice hOS hcluster ε hε α s‖ ≤ _
  unfold osTwoPointRestSlice
  have hs_rhp : s - ((2 * ε : ℝ) : ℂ) ∈ rightHalfPlane := by
    change 0 ≤ (s - ((2 * ε : ℝ) : ℂ)).re
    simp only [Complex.sub_re, Complex.ofReal_re]
    dsimp [ε]
    linarith
  let M_bd : ℝ := C_star * (C * (1 + 2 * ε + (2 * ε)⁻¹) ^ K)
  have hM_nn : 0 ≤ M_bd := by dsimp [M_bd]; positivity
  have h_inner_le : ∀ β₀ : ι,
      ‖⟪osBasis D (osSingleTimeConfig β₀ ε hε),
          canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
            (s - ((2 * ε : ℝ) : ℂ)) (osBasis D (osSingleTimeConfig (α 1) ε hε))⟫_ℂ‖ ≤ M_bd := by
    intro β₀
    rw [canonicalOSHolomorphicSemigroupTotal_eq D hOS.os1_translation hcontr hOS.os0_smooth hs_rhp]
    have h_cs := norm_inner_le_norm (𝕜 := ℂ) (osBasis D (osSingleTimeConfig β₀ ε hε))
      ((canonicalOSHolomorphicSemigroup D hOS.os1_translation hcontr hOS.os0_smooth).Z
        (s - ((2 * ε : ℝ) : ℂ)) hs_rhp (osBasis D (osSingleTimeConfig (α 1) ε hε)))
    have h_ct := (canonicalOSHolomorphicSemigroup D hOS.os1_translation hcontr
      hOS.os0_smooth).contraction (s - ((2 * ε : ℝ) : ℂ)) hs_rhp
      (osBasis D (osSingleTimeConfig (α 1) ε hε))
    have h_prod_le :
        ‖osBasis D (osSingleTimeConfig β₀ ε hε)‖ *
          ‖osBasis D (osSingleTimeConfig (α 1) ε hε)‖ ≤ M_bd := by
      have hA := h_norm_sq β₀
      have hB := h_norm_sq (α 1)
      have h_amgm := sq_nonneg (‖osBasis D (osSingleTimeConfig β₀ ε hε)‖ -
        ‖osBasis D (osSingleTimeConfig (α 1) ε hε)‖)
      nlinarith
    exact h_cs.trans ((mul_le_mul_of_nonneg_left h_ct (norm_nonneg _)).trans h_prod_le)
  have h_sum1 : ‖∑ β₀ : ι, star (S.C (α 0) β₀) *
      ⟪osBasis D (osSingleTimeConfig β₀ ε hε),
        canonicalOSHolomorphicSemigroupTotal D hOS.os1_translation hcontr hOS.os0_smooth
          (s - ((2 * ε : ℝ) : ℂ)) (osBasis D (osSingleTimeConfig (α 1) ε hε))⟫_ℂ‖ ≤
      C_star * M_bd := by
    have h_le1 : (∑ β₀ : ι, ‖S.C (α 0) β₀‖) ≤ C_star :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ (α 0))
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun β₀ => ‖S.C (α 0) β₀‖ * M_bd) fun β₀ _ => ?_).trans ?_)
    · rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (h_inner_le β₀) (norm_nonneg _)
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right h_le1 hM_nn
  have h_base : 1 + 2 * ε + (2 * ε)⁻¹ ≤ 2 * ((1 + ‖s‖) * (1 + (s.re)⁻¹)) := by
    have h_eq1 : 2 * ε = s.re / 2 := by dsimp [ε]; ring
    have h_eq2 : (2 * ε)⁻¹ = 2 * (s.re)⁻¹ := by
      rw [h_eq1, inv_div, div_eq_mul_inv]
    rw [h_eq2, h_eq1]
    have h_re_le : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have h_s_nn : 0 ≤ ‖s‖ := norm_nonneg s
    have h_inv_nn : 0 ≤ (s.re)⁻¹ := inv_nonneg.mpr hs.le
    nlinarith
  have h_pow_le : (1 + 2 * ε + (2 * ε)⁻¹) ^ K ≤
      2 ^ K * (1 + ‖s‖) ^ K * (1 + (s.re)⁻¹) ^ K := by
    calc (1 + 2 * ε + (2 * ε)⁻¹) ^ K
        ≤ (2 * ((1 + ‖s‖) * (1 + (s.re)⁻¹))) ^ K :=
          pow_le_pow_left₀ (by positivity) h_base K
      _ = 2 ^ K * (1 + ‖s‖) ^ K * (1 + (s.re)⁻¹) ^ K := by
          rw [mul_pow, mul_pow, mul_assoc]
  calc _ ≤ C_star * M_bd := h_sum1
    _ = C_star * C_star * C * (1 + 2 * ε + (2 * ε)⁻¹) ^ K := by dsimp [M_bd]; ring
    _ ≤ C_star * C_star * C * (2 ^ K * (1 + ‖s‖) ^ K * (1 + (s.re)⁻¹) ^ K) :=
        mul_le_mul_of_nonneg_left h_pow_le (by positivity)
    _ = C_star * C_star * C * 2 ^ K * (1 + ‖s‖) ^ K * (1 + (s.re)⁻¹) ^ K := by ring

private lemma minkowskiInner_mul_le_sq_of_mem_forward_cone
    {y : Fin 4 → ℝ} (hy : y ∈ forward_light_cone) (x : Fin 4 → ℝ) :
    minkowskiInner y y * minkowskiInner x x ≤ (minkowskiInner x y) ^ 2 := by
  have hy0 : 0 < y 0 := hy.1
  have hyy : 0 < minkowskiInner y y := hy.2
  let u : Fin 4 → ℝ := minkowskiInner y y • x - minkowskiInner x y • y
  have huy : minkowskiInner u y = 0 := by
    dsimp [u]
    simp only [minkowskiInner_explicit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu0_eq : u 0 * y 0 = u 1 * y 1 + u 2 * y 2 + u 3 * y 3 := by
    rw [minkowskiInner_explicit] at huy
    linarith
  have h_cs := cauchy_schwarz_3 (u 1) (u 2) (u 3) (y 1) (y 2) (y 3)
  have hy_sp : (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 ≤ (y 0) ^ 2 := by
    have h := hy.2
    rw [minkowskiInner_explicit] at h
    linarith
  have hu0_sq : (u 0) ^ 2 * (y 0) ^ 2 ≤ ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) * (y 0) ^ 2 := by
    calc (u 0) ^ 2 * (y 0) ^ 2
        = (u 0 * y 0) ^ 2 := by ring
      _ = (u 1 * y 1 + u 2 * y 2 + u 3 * y 3) ^ 2 := by rw [hu0_eq]
      _ ≤ ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := h_cs
      _ ≤ ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) * (y 0) ^ 2 :=
          mul_le_mul_of_nonneg_left hy_sp (by positivity)
  have huu_le : minkowskiInner u u ≤ 0 := by
    rw [minkowskiInner_explicit]
    have hy0_sq_pos : 0 < (y 0) ^ 2 := sq_pos_of_pos hy0
    nlinarith
  have huu_expand : minkowskiInner u u =
      minkowskiInner y y *
        (minkowskiInner y y * minkowskiInner x x - (minkowskiInner x y) ^ 2) := by
    dsimp [u]
    simp only [minkowskiInner_explicit, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [huu_expand] at huu_le
  nlinarith

def negMinkowskiSqC (ζ : Fin 4 → ℂ) : ℂ :=
  -minkowskiInnerC ζ ζ

private lemma negMinkowskiSqC_re_im (ζ : Fin 4 → ℂ) :
    (negMinkowskiSqC ζ).re =
      minkowskiInner (fun μ => (ζ μ).im) (fun μ => (ζ μ).im) -
        minkowskiInner (fun μ => (ζ μ).re) (fun μ => (ζ μ).re) ∧
    (negMinkowskiSqC ζ).im =
      -2 * minkowskiInner (fun μ => (ζ μ).re) (fun μ => (ζ μ).im) := by
  have hζ_decomp : ∀ μ : Fin 4, ζ μ = ((ζ μ).re : ℂ) + ((ζ μ).im : ℂ) * Complex.I :=
    fun μ => (Complex.re_add_im (ζ μ)).symm
  dsimp [negMinkowskiSqC, minkowskiInnerC]
  rw [minkowskiInner_explicit, minkowskiInner_explicit, minkowskiInner_explicit]
  conv_lhs =>
    rw [hζ_decomp 0, hζ_decomp 1, hζ_decomp 2, hζ_decomp 3]
  constructor
  · simp
    ring
  · simp
    ring

lemma two_mul_minkowskiInner_im_le_norm_add_re {ζ : Fin 4 → ℂ}
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) :
    2 * minkowskiInner (fun μ => (ζ μ).im) (fun μ => (ζ μ).im) ≤
      ‖negMinkowskiSqC ζ‖ + (negMinkowskiSqC ζ).re := by
  let x : Fin 4 → ℝ := fun μ => (ζ μ).re
  let y : Fin 4 → ℝ := fun μ => (ζ μ).im
  have h_re_im := negMinkowskiSqC_re_im ζ
  have h_rev_cs := minkowskiInner_mul_le_sq_of_mem_forward_cone hζ x
  have h_norm_sq : ‖negMinkowskiSqC ζ‖ ^ 2 =
      (negMinkowskiSqC ζ).re ^ 2 + (negMinkowskiSqC ζ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h_sq_le : (minkowskiInner y y + minkowskiInner x x) ^ 2 ≤ ‖negMinkowskiSqC ζ‖ ^ 2 := by
    rw [h_norm_sq, h_re_im.1, h_re_im.2]
    dsimp [x, y]
    nlinarith
  have h_le_norm : minkowskiInner y y + minkowskiInner x x ≤ ‖negMinkowskiSqC ζ‖ := by
    have h_abs : |minkowskiInner y y + minkowskiInner x x| ≤ ‖negMinkowskiSqC ζ‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h_sq_le
    exact (le_abs_self _).trans h_abs
  rw [h_re_im.1]
  dsimp [x, y] at h_le_norm
  linarith

lemma negMinkowskiSqC_mem_slitPlane {ζ : Fin 4 → ℂ}
    (hζ : (fun μ => (ζ μ).im) ∈ forward_light_cone) :
    negMinkowskiSqC ζ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h_not
  push Not at h_not
  rcases h_not with ⟨hre_le, him_eq⟩
  have hw_eq : negMinkowskiSqC ζ = ((negMinkowskiSqC ζ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him_eq
  have h_norm : ‖negMinkowskiSqC ζ‖ = -(negMinkowskiSqC ζ).re := by
    conv_lhs => rw [hw_eq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hre_le]
  have h_pos : 0 < 2 * minkowskiInner (fun μ => (ζ μ).im) (fun μ => (ζ μ).im) :=
    mul_pos two_pos hζ.2
  have h_le := two_mul_minkowskiInner_im_le_norm_add_re hζ
  linarith


end

end QFT
