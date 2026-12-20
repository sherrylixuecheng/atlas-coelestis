import QFT.OS.Vacuum
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import QFT.OS.Bridge.FullEuclideanGluing

namespace QFT
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
  MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace
  Interval ContDiff InnerProductSpace Convolution

noncomputable section Phase2LocalityEquivalence

open scoped Distributions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spinor_H_ext_congr_of_wightman_eq
    (R : HolomorphicLorentzRep ι) {W : WightmanFamily ι}
    (E₁ E₂ : TubeExtension W) (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    spinor_H_ext R W E₁ n α z = spinor_H_ext R W E₂ n α z := by
  dsimp [spinor_H_ext]
  split_ifs with hz
  · refine Finset.sum_congr rfl fun β _ => ?_
    have hw := (Classical.choose_spec (Classical.choose_spec (Set.mem_iUnion.mp hz))).1
    rw [tubeExtension_eq_of_wightman_eq E₁ E₂ n β hw]
  · rfl

theorem spinor_H_ext_wickEmbedN_eq_of_ordered_eq
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (E : TubeExtension W)
    (h_cov : TubeCovariant R E) {𝒮 : SchwingerFamily ι}
    (hrot : FullEuclidRotCovariant R 𝒮)
    (h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (n : ℕ) (α : Fin n → ι) {y : Fin n → Fin 4 → ℝ}
    (hy : wickEmbedN n y ∈ extended_tube_n n) :
    y ∈ nonCoincidentEuclidN n ∧ 𝒮 n α y = spinor_H_ext R W E n α (wickEmbedN n y) := by
  obtain ⟨u, hu_ne, hu_sep⟩ := (wickEmbedN_mem_extended_tube_iff_exists_euclidSep n y).mp hy
  have hv_pos : 0 < euclidInner u u :=
    lt_of_le_of_ne (euclidInner_self_nonneg u)
      (Ne.symm ((euclidInner_self_eq_zero_iff u).not.mpr hu_ne))
  let r : ℝ := Real.sqrt (euclidInner u u)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
  have h_align : euclidRotApply (alignPosTimeSU2 u) 1 u = ![r, 0, 0, 0] :=
    euclidRotApply_alignPosTimeSU2 u
  generalize alignPosTimeSU2 u = U at h_align
  obtain ⟨y', hy'_def⟩ : ∃ y' : Fin n → Fin 4 → ℝ, y' = euclidRotN n U 1 y := ⟨_, rfl⟩
  have hy'_ord : y' ∈ orderedEuclidN n := by
    intro i hi
    have h_in : euclidInner u (y ⟨i.val + 1, hi⟩ - y i) =
        r * (y' ⟨i.val + 1, hi⟩ 0 - y' i 0) := by
      have h1 := (euclidInner_euclidRotApply U 1 u (y ⟨i.val + 1, hi⟩ - y i)).symm
      rw [h_align] at h1
      have h2 : euclidRotApply U 1 (y ⟨i.val + 1, hi⟩ - y i) =
          y' ⟨i.val + 1, hi⟩ - y' i := by
        rw [hy'_def]
        change euclidRotLM U 1 (y ⟨i.val + 1, hi⟩ - y i) =
          (euclidRotOfSU2 U 1).mulVec (y ⟨i.val + 1, hi⟩) -
            (euclidRotOfSU2 U 1).mulVec (y i)
        rw [map_sub, euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
        rfl
      have h_zero : euclidInner ![r, 0, 0, 0] (y' ⟨i.val + 1, hi⟩ - y' i) =
          r * (y' ⟨i.val + 1, hi⟩ 0 - y' i 0) := by
        simp [euclidInner_explicit]
      rw [h2, h_zero] at h1
      exact h1
    have h_pos := hu_sep i hi
    rw [h_in] at h_pos
    have h_sub_pos : 0 < y' ⟨i.val + 1, hi⟩ 0 - y' i 0 :=
      pos_of_mul_pos_right h_pos hr_pos.le
    exact sub_pos.mp h_sub_pos
  have hy'_nc : y' ∈ nonCoincidentEuclidN n :=
    orderedEuclidN_subset_nonCoincidentEuclidN n hy'_ord
  have hy_eq : y = euclidRotN n U⁻¹ 1 y' := by
    rw [hy'_def]
    ext i μ
    change y i μ = ((euclidRotOfSU2 U⁻¹ 1).mulVec ((euclidRotOfSU2 U 1).mulVec (y i))) μ
    rw [euclidRotOfSU2_mulVec, euclidRotOfSU2_mulVec]
    have h_inv : euclidRotApply U⁻¹ 1 (euclidRotApply U 1 (y i)) = y i := by
      simpa using euclidRotApply_inv_self U 1 (y i)
    rw [h_inv]
  have hy_nc : y ∈ nonCoincidentEuclidN n := by
    intro i j hij heq
    apply hy'_nc i j hij
    rw [hy'_def]
    change (euclidRotOfSU2 U 1).mulVec (y i) = (euclidRotOfSU2 U 1).mulVec (y j)
    rw [heq]
  refine ⟨hy_nc, ?_⟩
  calc 𝒮 n α y
      = 𝒮 n α (euclidRotN n U⁻¹ 1 y') := congrArg (𝒮 n α) hy_eq
    _ = ∑ β : Fin n → ι,
          (∏ i : Fin n, R.σ (su2ToSL2C U⁻¹, su2ToSL2C 1) (α i) (β i)) * 𝒮 n β y' :=
        hrot n U⁻¹ 1 α y' hy'_nc
    _ = ∑ β : Fin n → ι,
          (∏ i : Fin n, R.σ (su2ToSL2C U⁻¹, su2ToSL2C 1) (α i) (β i)) *
            spinor_H_ext R W E n β (wickEmbedN n y') := by
        refine Finset.sum_congr (M := ℂ) rfl fun β _ => ?_
        refine congrArg
          ((∏ i : Fin n, R.σ (su2ToSL2C U⁻¹, su2ToSL2C 1) (α i) (β i)) * ·) ?_
        exact (h_ord n β y' hy'_ord).trans
          (spinor_H_ext_eq_on_forward_tube R W E h_cov n β
            (wickEmbedN_mem_forward_tube_n n hy'_ord)).symm
    _ = spinor_H_ext R W E n α
          (spinorPhi (su2ToSL2C U⁻¹, su2ToSL2C 1) • wickEmbedN n y') :=
        (spinor_H_ext_complexCovariant R W E h_cov n (su2ToSL2C U⁻¹, su2ToSL2C 1)
          (wickEmbedN n y') α).symm
    _ = spinor_H_ext R W E n α (wickEmbedN n y) := by
        rw [← wickEmbedN_euclidRotN, ← hy_eq]

theorem euclidExtendedTubePermLocality_of_fullEuclid
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) {𝒮 : SchwingerFamily ι}
    (hrot : FullEuclidRotCovariant R 𝒮) (hperm : OSPermutationSymmetry η 𝒮)
    (h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x) :
    EuclidExtendedTubePermLocality η (spinor_H_ext R W E) := by
  intro n π α x hx hxπ
  obtain ⟨hx_nc, hx_eq⟩ :=
    spinor_H_ext_wickEmbedN_eq_of_ordered_eq R W E h_cov hrot h_ord n α hx
  obtain ⟨_, hxπ_eq⟩ :=
    spinor_H_ext_wickEmbedN_eq_of_ordered_eq R W E h_cov hrot h_ord n (α ∘ π) hxπ
  rw [← hxπ_eq, ← hx_eq]
  exact hperm n π α x hx_nc

theorem euclidExtendedTubePermLocality_of_fullEuclidOSAxioms
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hFull : FullEuclidOSAxioms R S η 𝒮) {W : WightmanFamily ι} (E : TubeExtension W)
    (h_cov : TubeCovariant R E)
    (h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x) :
    EuclidExtendedTubePermLocality η (spinor_H_ext R W E) :=
  euclidExtendedTubePermLocality_of_fullEuclid R W E h_cov
    hFull.os1_rotation hFull.os3_permutation h_ord

theorem spinor_H_ext_adj_swap_eq_on_ball
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E))
    {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    {x₀ : Fin n → Fin 4 → ℝ} (hx₀ : is_spacelike (x₀ i - x₀ ⟨i.val + 1, hi⟩)) :
    let σ := Equiv.swap i ⟨i.val + 1, hi⟩
    ∃ (ρ δ₀ : ℝ), 0 < ρ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
      Metric.ball x₀ ρ ⊆ { x | is_spacelike (x i - x ⟨i.val + 1, hi⟩) } ∧
      ∀ {x : Fin n → Fin 4 → ℝ}, x ∈ Metric.ball x₀ ρ →
        ∀ {t₀ s : ℝ}, 0 < t₀ → t₀ ≤ 1 → |s| < δ₀ * t₀ → ∀ α : Fin n → ι,
          let z := fun k μ =>
            (x k μ : ℂ) + ((t₀ • adjCoincVec n i + s • adjBaseVec n) k μ : ℂ) * Complex.I
          z ∈ extended_tube_n n ∧
          spinor_H_ext R W E n α z = η * spinor_H_ext R W E n (α ∘ σ) (z ∘ σ) := by
  intro σ
  obtain ⟨ρ, δ₀, hρ_pos, hδ₀_pos, hδ₀_le, hB_sub, h_rect⟩ :=
    exists_adjSpacelike_ball_rect_mem_extended_tube i hi hx₀
  refine ⟨ρ, δ₀, hρ_pos, hδ₀_pos, hδ₀_le, hB_sub, ?_⟩
  intro x hx t₀ s ht₀ ht₀_le hs α z
  obtain ⟨a_rect, b_rect, ha_gt1, hb_pos, h_mem⟩ := h_rect hx ht₀ ht₀_le hs
  let R_rect : Set ℂ := { ζ : ℂ | |ζ.re| < a_rect ∧ |ζ.im| < b_rect }
  have hR_conv : Convex ℝ R_rect := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hz₁_re : |z₁.re| < a_rect := hz₁.1
    have hz₂_re : |z₂.re| < a_rect := hz₂.1
    have hz₁_im : |z₁.im| < b_rect := hz₁.2
    have hz₂_im : |z₂.im| < b_rect := hz₂.2
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have h1 := abs_add_le (a * z₁.re) (b * z₂.re)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
      have ha_le : a * |z₁.re| ≤ a * a_rect := mul_le_mul_of_nonneg_left hz₁_re.le ha
      have hb_le : b * |z₂.re| ≤ b * a_rect := mul_le_mul_of_nonneg_left hz₂_re.le hb
      have h_ab : a * a_rect + b * a_rect = a_rect := by linear_combination a_rect * hab
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have ha_lt : a * |z₁.re| < a * a_rect := mul_lt_mul_of_pos_left hz₁_re ha_pos
        linarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      have h1 := abs_add_le (a * z₁.im) (b * z₂.im)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
      have ha_le : a * |z₁.im| ≤ a * b_rect := mul_le_mul_of_nonneg_left hz₁_im.le ha
      have hb_le : b * |z₂.im| ≤ b * b_rect := mul_le_mul_of_nonneg_left hz₂_im.le hb
      have h_ab : a * b_rect + b * b_rect = b_rect := by linear_combination b_rect * hab
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have ha_lt : a * |z₁.im| < a * b_rect := mul_lt_mul_of_pos_left hz₁_im ha_pos
        linarith
  have h0_mem : (0 : ℂ) ∈ R_rect := by
    refine ⟨?_, ?_⟩ <;> simp <;> linarith
  have h1_mem : (1 : ℂ) ∈ R_rect := by
    refine ⟨?_, ?_⟩
    · simpa using ha_gt1
    · simpa using hb_pos
  have hz_eq_z1 : z = zRectAdj i x t₀ s 1 := by
    ext k μ
    by_cases hμ : μ = 0
    · subst hμ
      simp [z, zRectAdj]
    · simp [z, zRectAdj, adjCoincVec, adjBaseVec, hμ]
  have hz_ext : z ∈ extended_tube_n n := by
    rw [hz_eq_z1]
    exact (h_mem 1 h1_mem.1 h1_mem.2).1
  refine ⟨hz_ext, ?_⟩
  let v_x : Fin n → Fin 4 → ℂ := fun k μ => if μ = 0 then (x k 0 : ℂ) else 0
  let z_base : Fin n → Fin 4 → ℂ := zRectAdj i x t₀ s 0
  let L₁ : ℂ →L[ℂ] (Fin n → Fin 4 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v_x
  let L₂ : ℂ →L[ℂ] (Fin n → Fin 4 → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight (v_x ∘ σ)
  let zSwap : ℂ → (Fin n → Fin 4 → ℂ) := fun w => zRectAdj i x t₀ s w ∘ σ
  have hz_aff : ∀ ζ : ℂ, zRectAdj i x t₀ s ζ = L₁ ζ + z_base := by
    intro ζ
    ext k μ
    dsimp [L₁, v_x, z_base, zRectAdj]
    split_ifs <;> simp
  have hz_swap_aff : ∀ ζ : ℂ, zSwap ζ = L₂ ζ + (z_base ∘ σ) := by
    intro ζ
    ext k μ
    dsimp [zSwap, L₂, v_x, z_base, zRectAdj]
    split_ifs <;> simp
  let g : ℂ → ℂ := fun ζ =>
    spinor_H_ext R W E n α (zRectAdj i x t₀ s ζ) -
      η * spinor_H_ext R W E n (α ∘ σ) (zSwap ζ)
  have hg_an : AnalyticOnNhd ℂ g R_rect := by
    intro ζ hζ
    obtain ⟨hζ₁, hζ₂⟩ := h_mem ζ hζ.1 hζ.2
    have ha₁ : AnalyticAt ℂ (fun w => zRectAdj i x t₀ s w) ζ := by
      rw [funext hz_aff]
      exact (L₁.analyticAt ζ).add analyticAt_const
    have ha₂ : AnalyticAt ℂ zSwap ζ := by
      rw [funext hz_swap_aff]
      exact (L₂.analyticAt ζ).add analyticAt_const
    exact ((spinor_H_ext_analyticOnNhd R W E h_cov n α (zRectAdj i x t₀ s ζ) hζ₁).comp ha₁).sub
      (analyticAt_const.mul
        ((spinor_H_ext_analyticOnNhd R W E h_cov n (α ∘ σ) (zSwap ζ) hζ₂).comp ha₂))
  have hg_im_zero : ∀ ξ : ℝ, |ξ| < b_rect → g ((ξ : ℂ) * Complex.I) = 0 := by
    intro ξ hξ
    let y_ξ : Fin n → Fin 4 → ℝ := fun k μ =>
      if μ = 0 then ξ * x k 0 + (t₀ • adjCoincVec n i + s • adjBaseVec n) k 0 else x k μ
    have hZ_wick : zRectAdj i x t₀ s ((ξ : ℂ) * Complex.I) = wickEmbedN n y_ξ := by
      ext k μ
      dsimp [zRectAdj, wickEmbedN, wickEmbed, y_ξ]
      split_ifs
      · push_cast
        ring
      · rfl
    have hZ_wick_swap : zSwap ((ξ : ℂ) * Complex.I) = wickEmbedN n (y_ξ ∘ σ) := by
      dsimp [zSwap]
      rw [hZ_wick]
      rfl
    have h_re_ξ : |((ξ : ℂ) * Complex.I).re| < a_rect := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, abs_zero]
      linarith
    have h_im_ξ : |((ξ : ℂ) * Complex.I).im| < b_rect := by
      simpa [Complex.mul_im] using hξ
    have h_mem_ξ := h_mem ((ξ : ℂ) * Complex.I) h_re_ξ h_im_ξ
    rw [hZ_wick] at h_mem_ξ
    have hZ_swap_mem : wickEmbedN n (y_ξ ∘ σ) ∈ extended_tube_n n := h_mem_ξ.2
    have h_inv_y : (y_ξ ∘ σ) ∘ σ = y_ξ := by ext k μ; simp [σ]
    have h_inv_α : (α ∘ σ) ∘ σ = α := by ext k; simp [σ]
    have hZ_mem_inv : wickEmbedN n ((y_ξ ∘ σ) ∘ σ) ∈ extended_tube_n n := by
      rw [h_inv_y]
      exact h_mem_ξ.1
    have hp := hperm_ext n σ (α ∘ σ) (y_ξ ∘ σ) hZ_swap_mem hZ_mem_inv
    rw [h_inv_y, h_inv_α, permInversions_adjacent_swap i hi, pow_one] at hp
    dsimp [g]
    rw [hZ_wick_swap, hZ_wick, hp, sub_self]
  have h_freq : ∃ᶠ ζ in 𝓝[≠] 0, g ζ = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h0V, hVU⟩ := hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    let ξ : ℝ := min (δ / 2) (b_rect / 2)
    have hξ_pos : 0 < ξ := lt_min (half_pos hδ_pos) (half_pos hb_pos)
    have hξ_lt_b : |ξ| < b_rect := by
      rw [abs_of_pos hξ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hb_pos)
    refine ⟨(ξ : ℂ) * Complex.I, hVU ⟨hball ?_, ?_⟩, hg_im_zero ξ hξ_lt_b⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_of_nonneg hξ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    · rw [Set.mem_compl_singleton_iff]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ_pos.ne') Complex.I_ne_zero
  have hg_zero_on :=
    hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hR_conv.isPreconnected h0_mem h_freq
  have hg1 : g 1 = 0 := hg_zero_on h1_mem
  dsimp [g, zSwap] at hg1
  rw [← hz_eq_z1] at hg1
  exact sub_eq_zero.mp hg1

theorem localCommutativity_of_euclidExtendedTubePermLocality
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (hperm_ext : EuclidExtendedTubePermLocality η (spinor_H_ext R W E)) :
    LocalCommutativity η W := by
  let E₀ : TubeExtension W := coneVladimirovTubeExtension R W hspec hP
  have h_cov₀ : TubeCovariant R E₀ := coneVladimirov_tubeCovariant R W hspec hP
  have hperm_ext₀ : EuclidExtendedTubePermLocality η (spinor_H_ext R W E₀) := by
    intro n π α x hx hxπ
    rw [spinor_H_ext_congr_of_wightman_eq R E₀ E, spinor_H_ext_congr_of_wightman_eq R E₀ E]
    exact hperm_ext n π α x hx hxπ
  intro n i hi α f f' hf_supp hf'
  have hn : ¬ n ≤ 1 := by omega
  let σ : Equiv.Perm (Fin n) := Equiv.swap i ⟨i.val + 1, hi⟩
  have hf'_eq : f' = schwartzPermCLM n σ f := by
    ext y
    rw [schwartzPermCLM_apply, ← hf' (y ∘ σ)]
    congr 1
    ext k μ
    simp [σ]
  rw [hf'_eq]
  let W_perm : TemperedDistribution (Fin n → Fin 4 → ℝ) ℂ :=
    η • ((W n (α ∘ σ)).comp (schwartzPermCLM n σ))
  let L_diff : TemperedDistribution (Fin n → Fin 4 → ℝ) ℂ := W n α - W_perm
  let Ω_i : TopologicalSpace.Opens (Fin n → Fin 4 → ℝ) :=
    ⟨{ x | is_spacelike (x i - x ⟨i.val + 1, hi⟩) }, isOpen_adjSpacelikeSet i hi⟩
  let T_diff : 𝓓'(Ω_i, ℂ) := Distribution.temperedToDistribution Ω_i L_diff
  have h_vanish_balls : ∀ x₀ ∈ (Ω_i : Set (Fin n → Fin 4 → ℝ)),
      ∃ (U : TopologicalSpace.Opens (Fin n → Fin 4 → ℝ))
        (hU : (U : Set (Fin n → Fin 4 → ℝ)) ⊆ (Ω_i : Set (Fin n → Fin 4 → ℝ))),
        x₀ ∈ U ∧ Distribution.VanishesOn Ω_i T_diff U hU := by
    intro x₀ hx₀
    obtain ⟨ρ, δ₀, hρ_pos, hδ₀_pos, hδ₀_le, hB_sub, h_ball⟩ :=
      spinor_H_ext_adj_swap_eq_on_ball R W E₀ h_cov₀ hperm_ext₀ i hi hx₀
    let U : TopologicalSpace.Opens (Fin n → Fin 4 → ℝ) := ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩
    refine ⟨U, hB_sub, Metric.mem_ball_self hρ_pos, ?_⟩
    intro φ hφ_supp
    by_contra h_ne
    have h_norm_pos : 0 < ‖T_diff φ‖ := norm_pos_iff.mpr h_ne
    let ε : ℝ := ‖T_diff φ‖ / 8
    have hε_pos : 0 < ε := by positivity
    let φ_flat : 𝓓((⊤ : TopologicalSpace.Opens (Fin (n * 4) → ℝ)), ℝ) :=
      { toFun := fun u => φ ((spacetimeFlatCLE n).symm u)
        contDiff' := φ.contDiff'.comp (spacetimeFlatCLE n).symm.contDiff
        hasCompactSupport' :=
          φ.hasCompactSupport'.comp_homeomorph (spacetimeFlatCLE n).symm.toHomeomorph
        tsupport_subset' := Set.subset_univ _ }
    let φ_perm_flat : 𝓓((⊤ : TopologicalSpace.Opens (Fin (n * 4) → ℝ)), ℝ) :=
      { toFun := fun u => φ (permCoordCLE n σ ((spacetimeFlatCLE n).symm u))
        contDiff' :=
          φ.contDiff'.comp ((permCoordCLE n σ).contDiff.comp (spacetimeFlatCLE n).symm.contDiff)
        hasCompactSupport' :=
          (φ.hasCompactSupport'.comp_homeomorph (permCoordCLE n σ).toHomeomorph).comp_homeomorph
            (spacetimeFlatCLE n).symm.toHomeomorph
        tsupport_subset' := Set.subset_univ _ }
    let c₁ : ℂ := W n α (Distribution.testFunctionToSchwartzCLM Ω_i φ)
    let c₂ : ℂ := W n (α ∘ σ) (schwartzPermCLM n σ (Distribution.testFunctionToSchwartzCLM Ω_i φ))
    have hT_eq : T_diff φ = c₁ - η * c₂ := rfl
    have hb₁ := coneVladimirov_hasBoundaryValue_forward R W hspec hP hn α ⊤ φ_flat
    have hb₂ := coneVladimirov_hasBoundaryValue_forward R W hspec hP hn (α ∘ σ) ⊤ φ_perm_flat
    have hc₁_eq : (Distribution.temperedToDistribution ⊤ (wightmanFlatTD W n α)) φ_flat = c₁ := by
      change W n α (schwartzFlatCLM n (Distribution.testFunctionToSchwartzCLM ⊤ φ_flat)) =
        W n α (Distribution.testFunctionToSchwartzCLM Ω_i φ)
      refine congrArg (W n α) ?_
      ext x
      rw [schwartzFlatCLM_apply, Distribution.testFunctionToSchwartzCLM_apply,
        Distribution.testFunctionToSchwartzCLM_apply]
      refine congrArg (fun r : ℝ => (r : ℂ)) ?_
      change φ ((spacetimeFlatCLE n).symm ((spacetimeFlatCLE n) x)) = φ x
      rw [(spacetimeFlatCLE n).symm_apply_apply]
    have hc₂_eq :
        (Distribution.temperedToDistribution ⊤ (wightmanFlatTD W n (α ∘ σ))) φ_perm_flat = c₂ := by
      change W n (α ∘ σ) (schwartzFlatCLM n
        (Distribution.testFunctionToSchwartzCLM ⊤ φ_perm_flat)) =
        W n (α ∘ σ) (schwartzPermCLM n σ (Distribution.testFunctionToSchwartzCLM Ω_i φ))
      refine congrArg (W n (α ∘ σ)) ?_
      ext x
      rw [schwartzFlatCLM_apply, Distribution.testFunctionToSchwartzCLM_apply,
        schwartzPermCLM_apply, Distribution.testFunctionToSchwartzCLM_apply]
      refine congrArg (fun r : ℝ => (r : ℂ)) ?_
      change φ (permCoordCLE n σ ((spacetimeFlatCLE n).symm ((spacetimeFlatCLE n) x))) =
        φ (x ∘ ⇑σ)
      rw [(spacetimeFlatCLE n).symm_apply_apply]
      rfl
    rw [hc₁_eq] at hb₁
    rw [hc₂_eq] at hb₂
    obtain ⟨r₁, hr₁_pos, hr₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb₁ ε hε_pos
    obtain ⟨r₂, hr₂_pos, hr₂_bd⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hb₂ (ε / (2 * (‖η‖ + 1))) (by positivity)
    let r₀ : ℝ := min r₁ r₂
    have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
    let w₀ := adjCoincVec n i
    let u₀ := adjBaseVec n
    let C_w : ℝ := ‖spacetimeFlatCLE n w₀‖ + 1
    have hCw_pos : 0 < C_w := by positivity
    let t₀ : ℝ := min 1 (r₀ / (4 * C_w))
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (by positivity)
    have ht₀_le : t₀ ≤ 1 := min_le_left _ _
    have ht₀_norm : ‖spacetimeFlatCLE n (t₀ • w₀)‖ < r₀ / 2 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht₀_pos.le]
      have h1 : t₀ ≤ r₀ / (4 * C_w) := min_le_right _ _
      have h2 : t₀ * ‖spacetimeFlatCLE n w₀‖ ≤ (r₀ / (4 * C_w)) * C_w := by
        refine mul_le_mul h1 ?_ (norm_nonneg _) (by positivity)
        dsimp [C_w]
        linarith
      have hc : (r₀ / (4 * C_w)) * C_w = r₀ / 4 := by field_simp [hCw_pos.ne']
      linarith
    let z_line : ℝ → (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) := fun s x k μ =>
      (x k μ : ℂ) + ((t₀ • w₀ + s • u₀) k μ : ℂ) * Complex.I
    let F_int : ℝ → (Fin n → Fin 4 → ℝ) → ℂ := fun s x =>
      spinor_H_ext R W E₀ n α (z_line s x) * (φ x : ℂ)
    let G : ℝ → ℂ := fun s => ∫ x : Fin n → Fin 4 → ℝ, F_int s x
    let b₀ : ℝ := δ₀ * t₀ / 2
    have hb₀_pos : 0 < b₀ := by positivity
    let I_s : Set ℝ := Set.Icc (-b₀) b₀
    let K_φ : Set (Fin n → Fin 4 → ℝ) := tsupport (fun x => φ x)
    have h_Is_lt : ∀ {s : ℝ}, s ∈ I_s → |s| < δ₀ * t₀ := by
      intro s hs
      have h_le : |s| ≤ b₀ := abs_le.mpr hs
      dsimp [b₀] at h_le
      linarith [mul_pos hδ₀_pos ht₀_pos]
    have h_zline_cont : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => z_line p.1 p.2) := by
      refine continuous_pi fun k => continuous_pi fun μ => ?_
      dsimp [z_line]
      fun_prop
    let Ψ : ℝ × (Fin n → Fin 4 → ℝ) → ℂ := fun p => spinor_H_ext R W E₀ n α (z_line p.1 p.2)
    have hΨ_contOn : ContinuousOn Ψ (I_s ×ˢ K_φ) :=
      (spinor_H_ext_analyticOnNhd R W E₀ h_cov₀ n α).continuousOn.comp h_zline_cont.continuousOn
        fun p hp => (h_ball (hφ_supp hp.2) ht₀_pos ht₀_le (h_Is_lt hp.1) α).1
    obtain ⟨M_Ψ, hM_Ψ⟩ :=
      (isCompact_Icc.prod φ.hasCompactSupport').exists_bound_of_continuousOn hΨ_contOn
    let M_bd : ℝ := max M_Ψ 0
    have hM_nn : 0 ≤ M_bd := le_max_right _ _
    have hF_cont_x : ∀ {s : ℝ}, s ∈ I_s → Continuous (F_int s) := by
      intro s hs
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx_ball : x ∈ Metric.ball x₀ ρ
      · have h_zx_cont : Continuous (fun y : Fin n → Fin 4 → ℝ => z_line s y) :=
          h_zline_cont.comp (continuous_const.prodMk continuous_id)
        have h_contOn_ball : ContinuousOn (F_int s) (Metric.ball x₀ ρ) :=
          ((spinor_H_ext_analyticOnNhd R W E₀ h_cov₀ n α).continuousOn.comp h_zx_cont.continuousOn
            (fun y hy => (h_ball hy ht₀_pos ht₀_le (h_Is_lt hs) α).1)).mul
            (Complex.continuous_ofReal.comp φ.contDiff'.continuous).continuousOn
        exact h_contOn_ball.continuousAt (Metric.isOpen_ball.mem_nhds hx_ball)
      · have hx_not : x ∈ (K_φ)ᶜ := fun hxK => hx_ball (hφ_supp hxK)
        have h_zero_nhds : F_int s =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_tsupport (fun y => φ y) |>.isOpen_compl.mem_nhds hx_not]
            with y hy
          dsimp [F_int]
          rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero]
        exact continuousAt_const.congr h_zero_nhds.symm
    have hG_contOn : ContinuousOn G I_s := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun s hs => (hF_cont_x hs).aestronglyMeasurable)
        (fun s hs => Filter.Eventually.of_forall fun x => ?_)
        ((φ.contDiff'.continuous.norm.integrable_of_hasCompactSupport
          (φ.hasCompactSupport'.comp_left norm_zero)).const_mul M_bd)
        (Filter.Eventually.of_forall fun x => ?_)
      · by_cases hxK : x ∈ K_φ
        · dsimp [F_int]
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right
            ((hM_Ψ (s, x) ⟨hs, hxK⟩).trans (le_max_left _ _)) (norm_nonneg _)
        · dsimp [F_int]
          rw [image_eq_zero_of_notMem_tsupport hxK, Complex.ofReal_zero, mul_zero, norm_zero]
          positivity
      · by_cases hxK : x ∈ K_φ
        · have h_map : Set.MapsTo (fun s : ℝ => (s, x)) I_s (I_s ×ˢ K_φ) := fun s hs => ⟨hs, hxK⟩
          exact (hΨ_contOn.comp (continuous_id.prodMk continuous_const).continuousOn h_map).mul
            continuousOn_const
        · have h_eq0 : Set.EqOn (fun s => F_int s x) 0 I_s := fun s _ => by
            dsimp [F_int]
            rw [image_eq_zero_of_notMem_tsupport hxK, Complex.ofReal_zero, mul_zero]
          exact continuousOn_const.congr h_eq0
    have hG_cont0 : ContinuousAt G 0 :=
      hG_contOn.continuousAt (Icc_mem_nhds (by linarith) hb₀_pos)
    obtain ⟨δ_G, hδG_pos, hδG_bd⟩ := Metric.continuousAt_iff.mp hG_cont0 ε hε_pos
    let C_u : ℝ := ‖spacetimeFlatCLE n u₀‖ + ‖spacetimeFlatCLE n (u₀ ∘ σ)‖ + 1
    have hCu_pos : 0 < C_u := by positivity
    let s₁ : ℝ := min (min (δ_G / 2) (b₀ / 2)) (r₀ / (4 * C_u))
    have hs₁_pos : 0 < s₁ := lt_min (lt_min (half_pos hδG_pos) (half_pos hb₀_pos)) (by positivity)
    have hs₁_lt_δG : s₁ < δ_G :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδG_pos)
    have hs₁_lt_b₀ : s₁ < b₀ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hb₀_pos)
    have hs₁_le_r : s₁ ≤ r₀ / (4 * C_u) := min_le_right _ _
    have hs₁_lt_δt : s₁ < δ₀ * t₀ := by dsimp [b₀] at hs₁_lt_b₀; linarith
    have h3s₁_lt_t₀ : 3 * s₁ < t₀ := by
      have h_δt : δ₀ * t₀ ≤ (1 / 8) * t₀ := mul_le_mul_of_nonneg_right hδ₀_le ht₀_pos.le
      dsimp [b₀] at hs₁_lt_b₀
      linarith
    have hG_pos_dist : ‖G s₁ - G 0‖ < ε := by
      have hd : dist s₁ 0 < δ_G := by
        rw [dist_zero_right, Real.norm_of_nonneg hs₁_pos.le]
        exact hs₁_lt_δG
      simpa [dist_eq_norm] using hδG_bd hd
    have hG_neg_dist : ‖G (-s₁) - G 0‖ < ε := by
      have hd : dist (-s₁) 0 < δ_G := by
        rw [dist_zero_right, norm_neg, Real.norm_of_nonneg hs₁_pos.le]
        exact hs₁_lt_δG
      simpa [dist_eq_norm] using hδG_bd hd
    let v_pos : Fin (n * 4) → ℝ := spacetimeFlatCLE n (t₀ • w₀ + s₁ • u₀)
    let v_neg : Fin (n * 4) → ℝ := spacetimeFlatCLE n ((t₀ • w₀ - s₁ • u₀) ∘ σ)
    have hv_pos_mem : v_pos ∈ forwardTubeConeFlat n :=
      pos_shift_mem_forwardTubeConeFlat i ht₀_pos hs₁_pos
    have hv_neg_mem : v_neg ∈ forwardTubeConeFlat n :=
      neg_shift_swap_mem_forwardTubeConeFlat i hi hs₁_pos h3s₁_lt_t₀
    have hv_pos_norm : dist v_pos 0 < r₁ := by
      rw [dist_zero_right]
      dsimp [v_pos]
      rw [map_add, map_smul (spacetimeFlatCLE n) s₁]
      have h_tri := norm_add_le (spacetimeFlatCLE n (t₀ • w₀)) (s₁ • spacetimeFlatCLE n u₀)
      rw [norm_smul, Real.norm_of_nonneg hs₁_pos.le] at h_tri
      have h_u1 : s₁ * ‖spacetimeFlatCLE n u₀‖ < r₀ / 2 := by
        have h1 : s₁ * ‖spacetimeFlatCLE n u₀‖ ≤ (r₀ / (4 * C_u)) * C_u := by
          refine mul_le_mul hs₁_le_r ?_ (norm_nonneg _) (by positivity)
          dsimp [C_u]
          linarith [norm_nonneg (spacetimeFlatCLE n (u₀ ∘ σ))]
        have hc : (r₀ / (4 * C_u)) * C_u = r₀ / 4 := by field_simp [hCu_pos.ne']
        linarith
      have hr₀_le : r₀ ≤ r₁ := min_le_left _ _
      linarith
    have hv_neg_norm : dist v_neg 0 < r₂ := by
      rw [dist_zero_right]
      have h_comp : (t₀ • w₀ - s₁ • u₀) ∘ σ = t₀ • w₀ - s₁ • (u₀ ∘ σ) := by
        have hw_s := adjCoincVec_comp_swap i hi
        ext k μ
        have hwk := congrFun (congrFun hw_s k) μ
        dsimp [w₀, Function.comp_apply] at hwk ⊢
        rw [hwk]
      dsimp [v_neg]
      rw [h_comp, map_sub, map_smul (spacetimeFlatCLE n) s₁]
      have h_tri := norm_sub_le (spacetimeFlatCLE n (t₀ • w₀)) (s₁ • spacetimeFlatCLE n (u₀ ∘ σ))
      rw [norm_smul, Real.norm_of_nonneg hs₁_pos.le] at h_tri
      have h_u2 : s₁ * ‖spacetimeFlatCLE n (u₀ ∘ σ)‖ < r₀ / 2 := by
        have h1 : s₁ * ‖spacetimeFlatCLE n (u₀ ∘ σ)‖ ≤ (r₀ / (4 * C_u)) * C_u := by
          refine mul_le_mul hs₁_le_r ?_ (norm_nonneg _) (by positivity)
          dsimp [C_u]
          linarith [norm_nonneg (spacetimeFlatCLE n u₀)]
        have hc : (r₀ / (4 * C_u)) * C_u = r₀ / 4 := by field_simp [hCu_pos.ne']
        linarith
      have hr₀_le : r₀ ≤ r₂ := min_le_right _ _
      linarith
    have hGs₁_eq :
        G s₁ = Distribution.boundaryIntegral ⊤ (tubeForwardFlat E₀ n α) φ_flat v_pos := by
      dsimp only [G, F_int, Distribution.boundaryIntegral]
      rw [← integral_comp_spacetimeFlatCLE n]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [tubeForwardFlat, v_pos]
      have hφ_fl : φ_flat (spacetimeFlatCLE n x) = φ x := by
        change φ ((spacetimeFlatCLE n).symm (spacetimeFlatCLE n x)) = φ x
        rw [(spacetimeFlatCLE n).symm_apply_apply]
      rw [hφ_fl]
      have h_symm : ((spacetimeFlatCLE_C n).symm fun p =>
          (spacetimeFlatCLE n x p : ℂ) +
            (spacetimeFlatCLE n (t₀ • w₀ + s₁ • u₀) p : ℂ) * Complex.I) = z_line s₁ x := by
        apply (spacetimeFlatCLE_C n).injective
        rw [(spacetimeFlatCLE_C n).apply_symm_apply]
        ext p
        rfl
      rw [h_symm]
      have hz_fwd : z_line s₁ x ∈ forward_tube_n n := by
        rw [← mem_tubeDomain_forwardTubeConeFlat_iff n]
        have him : (fun p => (spacetimeFlatCLE_C n (z_line s₁ x) p).im) = v_pos := by
          ext p
          simp [z_line, v_pos, spacetimeFlatCLE_C, spacetimeFlatLinearEquivC,
            spacetimeFlatCLE, spacetimeFlatLinearEquiv]
        change (fun p => (spacetimeFlatCLE_C n (z_line s₁ x) p).im) ∈ forwardTubeConeFlat n
        rw [him]
        exact hv_pos_mem
      rw [spinor_H_ext_eq_on_forward_tube R W E₀ h_cov₀ n α hz_fwd]
    have hG_negs₁_eq :
        G (-s₁) = η * Distribution.boundaryIntegral ⊤ (tubeForwardFlat E₀ n (α ∘ σ))
          φ_perm_flat v_neg := by
      dsimp only [G, F_int, Distribution.boundaryIntegral]
      rw [← integral_comp_spacetimeFlatCLE n,
          ← integral_comp_perm n σ (fun z : Fin n → Fin 4 → ℝ =>
            tubeForwardFlat E₀ n (α ∘ σ) (fun p =>
              (spacetimeFlatCLE n z p : ℂ) + (v_neg p : ℂ) * Complex.I) *
              (φ_perm_flat (spacetimeFlatCLE n z) : ℂ)),
          ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [tubeForwardFlat, v_neg]
      have h_perm_inv : permCoordCLE n σ (x ∘ σ) = x := by
        ext k μ
        change x (σ (σ k)) μ = x k μ
        simp [σ]
      have hφ_pfl : φ_perm_flat (spacetimeFlatCLE n (x ∘ σ)) = φ x := by
        change φ (permCoordCLE n σ ((spacetimeFlatCLE n).symm (spacetimeFlatCLE n (x ∘ σ)))) = φ x
        rw [(spacetimeFlatCLE n).symm_apply_apply, h_perm_inv]
      rw [hφ_pfl]
      by_cases hxK : x ∈ K_φ
      · have h_symm : ((spacetimeFlatCLE_C n).symm fun p =>
            (spacetimeFlatCLE n (x ∘ σ) p : ℂ) +
              (spacetimeFlatCLE n ((t₀ • w₀ - s₁ • u₀) ∘ σ) p : ℂ) * Complex.I) =
            (z_line (-s₁) x ∘ σ) := by
          apply (spacetimeFlatCLE_C n).injective
          rw [(spacetimeFlatCLE_C n).apply_symm_apply]
          ext p
          dsimp [z_line, spacetimeFlatCLE_C, spacetimeFlatLinearEquivC,
            spacetimeFlatCLE, spacetimeFlatLinearEquiv]
          congr 1
          congr 1
          push_cast
          ring
        rw [h_symm]
        have hz_neg_fwd : (z_line (-s₁) x ∘ σ) ∈ forward_tube_n n := by
          rw [← mem_tubeDomain_forwardTubeConeFlat_iff n]
          have him : (fun p => (spacetimeFlatCLE_C n (z_line (-s₁) x ∘ σ) p).im) = v_neg := by
            ext p
            dsimp [z_line, v_neg, spacetimeFlatCLE_C, spacetimeFlatCLE,
              spacetimeFlatLinearEquivC, spacetimeFlatLinearEquiv]
            simp [Complex.add_im, Complex.mul_im]
            ring
          change (fun p => (spacetimeFlatCLE_C n (z_line (-s₁) x ∘ σ) p).im) ∈
            forwardTubeConeFlat n
          rw [him]
          exact hv_neg_mem
        have hs_neg_lt : |-s₁| < δ₀ * t₀ := by
          rw [abs_neg, abs_of_pos hs₁_pos]
          exact hs₁_lt_δt
        have h_swap_eq := (h_ball (hφ_supp hxK) ht₀_pos ht₀_le hs_neg_lt α).2
        rw [h_swap_eq, spinor_H_ext_eq_on_forward_tube R W E₀ h_cov₀ n (α ∘ σ) hz_neg_fwd,
            mul_assoc]
      · rw [image_eq_zero_of_notMem_tsupport hxK, Complex.ofReal_zero, mul_zero, mul_zero,
            mul_zero]
    have hb₁_close : ‖c₁ - G s₁‖ < ε := by
      rw [hGs₁_eq, norm_sub_rev]
      simpa [dist_eq_norm] using hr₁_bd hv_pos_mem hv_pos_norm
    have hb₂_close : ‖G (-s₁) - η * c₂‖ < ε := by
      rw [hG_negs₁_eq, ← mul_sub, norm_mul]
      have hd₂ : ‖Distribution.boundaryIntegral ⊤ (tubeForwardFlat E₀ n (α ∘ σ))
          φ_perm_flat v_neg - c₂‖ < ε / (2 * (‖η‖ + 1)) := by
        simpa [dist_eq_norm] using hr₂_bd hv_neg_mem hv_neg_norm
      have h1 : ‖η‖ * ‖Distribution.boundaryIntegral ⊤ (tubeForwardFlat E₀ n (α ∘ σ))
          φ_perm_flat v_neg - c₂‖ ≤ (‖η‖ + 1) * (ε / (2 * (‖η‖ + 1))) := by
        refine mul_le_mul ?_ hd₂.le (norm_nonneg _) (by positivity)
        linarith
      have h2 : (‖η‖ + 1) * (ε / (2 * (‖η‖ + 1))) = ε / 2 := by
        have hne : ‖η‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have h_tot : ‖T_diff φ‖ < 4 * ε := by
      rw [hT_eq]
      have h_id : c₁ - η * c₂ =
          (c₁ - G s₁) + (G s₁ - G 0) + (G 0 - G (-s₁)) + (G (-s₁) - η * c₂) := by ring
      rw [h_id]
      have h_t1 := (norm_add_le _ (G (-s₁) - η * c₂)).trans
        (add_le_add ((norm_add_le _ (G 0 - G (-s₁))).trans
          (add_le_add (norm_add_le (c₁ - G s₁) (G s₁ - G 0)) le_rfl)) le_rfl)
      rw [norm_sub_rev (G 0) (G (-s₁))] at h_t1
      linarith
    dsimp [ε] at h_tot
    linarith
  have hT_zero : ∀ φ : 𝓓(Ω_i, ℝ), T_diff φ = 0 := by
    intro φ
    refine Distribution.vanishing_on_disjoint_support Ω_i T_diff φ ?_
    rw [Distribution.compl_support_eq]
    intro x hx
    obtain ⟨U, hU, hxU, hV⟩ := h_vanish_balls x (φ.tsupport_subset' hx)
    exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hU, Set.mem_iUnion.mpr ⟨hV, hxU⟩⟩⟩
  have h_compact_zero : ∀ g : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      HasCompactSupport (g : (Fin n → Fin 4 → ℝ) → ℂ) →
      tsupport (g : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ (Ω_i : Set (Fin n → Fin 4 → ℝ)) →
      L_diff g = 0 := by
    intro g hg_supp hg_tsupp
    let φ_re : 𝓓(Ω_i, ℝ) :=
      { toFun := fun x => (g x).re
        contDiff' := Complex.reCLM.contDiff.comp g.smooth'
        hasCompactSupport' := hg_supp.comp_left Complex.zero_re
        tsupport_subset' :=
          (closure_mono fun x hx =>
            Function.mem_support.mpr fun h0 =>
              (Function.mem_support.mp hx) (by rw [h0, Complex.zero_re])).trans hg_tsupp }
    let φ_im : 𝓓(Ω_i, ℝ) :=
      { toFun := fun x => (g x).im
        contDiff' := Complex.imCLM.contDiff.comp g.smooth'
        hasCompactSupport' := hg_supp.comp_left Complex.zero_im
        tsupport_subset' :=
          (closure_mono fun x hx =>
            Function.mem_support.mpr fun h0 =>
              (Function.mem_support.mp hx) (by rw [h0, Complex.zero_im])).trans hg_tsupp }
    have hg_decomp : g = Distribution.testFunctionToSchwartzCLM Ω_i φ_re +
        Complex.I • Distribution.testFunctionToSchwartzCLM Ω_i φ_im := by
      ext x
      change g x = ((g x).re : ℂ) + Complex.I * ((g x).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hg_decomp, map_add, map_smul]
    change T_diff φ_re + Complex.I • T_diff φ_im = 0
    rw [hT_zero φ_re, hT_zero φ_im, smul_zero, add_zero]
  have h_lim : Filter.Tendsto (fun k : ℕ => L_diff (schwartzCutoffSeq n f k))
      Filter.atTop (𝓝 (L_diff f)) :=
    (L_diff.continuous.tendsto f).comp (schwartzCutoffSeq_tendsto n f)
  have h_seq0 : (fun k : ℕ => L_diff (schwartzCutoffSeq n f k)) = fun _ => 0 :=
    funext fun k => h_compact_zero (schwartzCutoffSeq n f k)
      (schwartzCutoffSeq_hasCompactSupport n f k)
      ((tsupport_schwartzCutoffSeq_subset n f k).trans hf_supp)
  have h_zero_lim : Filter.Tendsto (fun k : ℕ => L_diff (schwartzCutoffSeq n f k))
      Filter.atTop (𝓝 0) := by
    rw [h_seq0]
    exact tendsto_const_nhds
  have hL_f : L_diff f = 0 := tendsto_nhds_unique h_lim h_zero_lim
  exact sub_eq_zero.mp hL_f

theorem localCommutativity_of_fullEuclidOSAxioms_and_tube
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hFull : FullEuclidOSAxioms R S η 𝒮) {W : WightmanFamily ι} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hspec : SpectrumCondition W) (hP : PoincareCovariant R W)
    (h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x) :
    LocalCommutativity η W :=
  localCommutativity_of_euclidExtendedTubePermLocality R W E hspec hP
    (euclidExtendedTubePermLocality_of_fullEuclidOSAxioms hFull E h_cov h_ord)

theorem OSTubeExtensionData.localCommutativity_of_fullEuclid
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (T : OSTubeExtensionData R 𝒮) (hFull : FullEuclidOSAxioms R S η 𝒮) :
    LocalCommutativity η T.W :=
  localCommutativity_of_fullEuclidOSAxioms_and_tube hFull T.E T.tubeCovariant
    (T.spectrumCondition hFull.toOSAxioms.os1_translation)
    (T.poincareCovariant hFull.toOSAxioms.os1_translation)
    (fun n α _ hx => T.schwingerFromTube_eq n α hx)

theorem OSTubeExtensionData.toFullEuclidOSAxioms_of_localCommutativity
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (T : OSTubeExtensionData R 𝒮) (hOS : OSAxioms R S η 𝒮)
    (hη : η = 1 ∨ η = -1) (hloc : LocalCommutativity η T.W) :
    FullEuclidOSAxioms R S η (schwingerFromPermutedTube R T.W η T.E) ∧
    ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → schwingerFromPermutedTube R T.W η T.E n α x = 𝒮 n α x := by
  have h_ord : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → schwingerFromPermutedTube R T.W η T.E n α x = 𝒮 n α x :=
    fun n α _ hx =>
      (schwingerFromPermutedTube_eq_schwingerFromTube_on_orderedEuclidN_of_localCommutativity
        R T.W hη T.E T.tubeCovariant hloc n α hx).trans (T.schwingerFromTube_eq n α hx).symm
  refine ⟨?_, h_ord⟩
  exact
    { os0_smooth :=
        schwingerFromPermutedTube_contDiffOn_of_localCommutativity
          R T.W hη T.E T.tubeCovariant hloc
      os1_translation :=
        schwingerFromPermutedTube_translation_invariant_of_localCommutativity
          R T.W hη T.E T.tubeCovariant (T.tubeTranslationInvariant hOS.os1_translation) hloc
      os1_rotation :=
        schwingerFromPermutedTube_rotCovariant_of_localCommutativity
          R T.W hη T.E T.tubeCovariant hloc
      os2_hermiticity :=
        (osHermiticity_congr_of_eq_on_orderedEuclidN S h_ord).mpr hOS.os2_hermiticity
      os2_positivity :=
        (osReflectionPositive_congr_of_eq_on_orderedEuclidN S h_ord).mpr hOS.os2_positivity
      os3_permutation :=
        schwingerFromPermutedTube_permutation_of_localCommutativity
          R T.W hη T.E T.tubeCovariant hloc }

theorem os_full_euclid_wightman_equivalence_of_tube
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (T : OSTubeExtensionData R 𝒮) (hη : η = 1 ∨ η = -1) :
    ((∃ 𝒮_full : SchwingerFamily ι,
        FullEuclidOSAxioms R S η 𝒮_full ∧
        ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n → 𝒮_full n α x = 𝒮 n α x) ↔
      LocalCommutativity η T.W) ∧
    ∀ 𝒮₁ 𝒮₂ : SchwingerFamily ι,
      FullEuclidOSAxioms R S η 𝒮₁ → FullEuclidOSAxioms R S η 𝒮₂ →
      (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → 𝒮₁ n α x = 𝒮 n α x) →
      (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → 𝒮₂ n α x = 𝒮 n α x) →
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ nonCoincidentEuclidN n → 𝒮₁ n α x = 𝒮₂ n α x := by
  refine ⟨⟨?_, fun hloc => ⟨schwingerFromPermutedTube R T.W η T.E,
    T.toFullEuclidOSAxioms_of_localCommutativity hOS hη hloc⟩⟩, ?_⟩
  · rintro ⟨𝒮_full, hFull, h_ord⟩
    exact localCommutativity_of_fullEuclidOSAxioms_and_tube hFull T.E T.tubeCovariant
      (T.spectrumCondition hOS.os1_translation)
      (T.poincareCovariant hOS.os1_translation)
      (fun n α x hx => (h_ord n α x hx).trans (T.schwingerFromTube_eq n α hx))
  · intro 𝒮₁ 𝒮₂ hF₁ hF₂ h₁ h₂ n α x hx
    exact fullEuclid_eq_of_eq_on_orderedEuclidN hF₁.os1_rotation hF₁.os3_permutation
      hF₂.os1_rotation hF₂.os3_permutation
      (fun β y hy => (h₁ n β y hy).trans (h₂ n β y hy).symm) α hx

theorem osReconstructed_localCommutativity_of_fullEuclid_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hFull : FullEuclidOSAxioms R S η 𝒮) (hlg : OSLinearGrowthCondition 𝒮) :
    LocalCommutativity η
      (osReconstructedWightmanFamily_of_linearGrowth hFull.toOSAxioms hlg) := by
  rw [← osReconstructedTubeExtensionData_of_linearGrowth_W_eq hFull.toOSAxioms hlg]
  exact (osReconstructedTubeExtensionData_of_linearGrowth
    hFull.toOSAxioms hlg).localCommutativity_of_fullEuclid hFull

theorem os_full_euclid_wightman_equivalence_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮) (hlg : OSLinearGrowthCondition 𝒮) (hη : η = 1 ∨ η = -1) :
    ((∃ 𝒮_full : SchwingerFamily ι,
        FullEuclidOSAxioms R S η 𝒮_full ∧
        ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n → 𝒮_full n α x = 𝒮 n α x) ↔
      LocalCommutativity η (osReconstructedWightmanFamily_of_linearGrowth hOS hlg)) ∧
    ∀ 𝒮₁ 𝒮₂ : SchwingerFamily ι,
      FullEuclidOSAxioms R S η 𝒮₁ → FullEuclidOSAxioms R S η 𝒮₂ →
      (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → 𝒮₁ n α x = 𝒮 n α x) →
      (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ orderedEuclidN n → 𝒮₂ n α x = 𝒮 n α x) →
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ nonCoincidentEuclidN n → 𝒮₁ n α x = 𝒮₂ n α x := by
  rw [← osReconstructedTubeExtensionData_of_linearGrowth_W_eq hOS hlg]
  exact os_full_euclid_wightman_equivalence_of_tube hOS
    (osReconstructedTubeExtensionData_of_linearGrowth hOS hlg) hη

theorem fullEuclid_os_wightman_full_reconstruction_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hFull : FullEuclidOSAxioms R S η 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮) :
    let hOS := hFull.toOSAxioms
    let hdiag := osDiagonalKernelBounded_of_linearGrowth S hlg
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
    let A := T.toWightmanAxiomsOfDiagonalBounded hOS hdiag
    let U := T.osToWightmanUnitaryEquivOfDiagonalBounded hOS hdiag
    A.WData.W = osReconstructedWightmanFamily_of_linearGrowth hOS hlg ∧
    LocalCommutativity η A.WData.W ∧
    PermSpacelikeLocality η A.WData.W ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι,
          osReconstructedWightmanFamily_of_linearGrowth hOS hlg 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) := by
  have hsyn := os_wightman_reconstruction_of_linearGrowth hFull.toOSAxioms hlg
  have hloc := osReconstructed_localCommutativity_of_fullEuclid_linearGrowth hFull hlg
  rcases hsyn with ⟨hA, hschw, hvac, htr, hss, hfull⟩
  have hlocA : LocalCommutativity η
      ((osReconstructedTubeExtensionData_of_linearGrowth hFull.toOSAxioms hlg
        |>.toWightmanAxiomsOfDiagonalBounded hFull.toOSAxioms
          (osDiagonalKernelBounded_of_linearGrowth S hlg)).WData.W) := by
    rwa [hA]
  refine ⟨hA, hlocA, PermSpacelikeLocality.of_localCommutativity hlocA,
    hschw, hvac, htr, hss, fun hη => ?_⟩
  rcases hfull hη hloc with ⟨hFE, hperm⟩
  refine ⟨hFE, fun n α x hx => ?_⟩
  exact fullEuclid_eq_of_eq_on_orderedEuclidN hFE.os1_rotation hFE.os3_permutation
    hFull.os1_rotation hFull.os3_permutation (fun β y hy => hperm n β y hy) α hx

theorem fullEuclid_os_generalWightman_reconstruction_of_linearGrowth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hFull : FullEuclidOSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hFull.toOSAxioms.toReflectionPositiveData)
    (hlg : OSLinearGrowthCondition 𝒮)
    (hnorm : OSVacuumNormalized 𝒮) :
    let hOS := hFull.toOSAxioms
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = osReconstructedWightmanFamily_of_linearGrowth hOS hlg ∧
    LocalCommutativity η G.WData.W ∧
    PermSpacelikeLocality η G.WData.W ∧
    (∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare R P.poincare) a (U Ψ)) ∧
    ((∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ β : Fin 2 → ι,
          osReconstructedWightmanFamily_of_linearGrowth hOS hlg 2 β ≠ 0) →
        η = ε) ∧
      (∀ {ε : ℂ}, R.HasSpinParity ε →
        (∃ (n : ℕ) (_ : 1 ≤ n) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
          x ∈ orderedEuclidN n ∧ 𝒮 n α x ≠ 0) → η = ε)) ∧
    ((η = 1 ∨ η = -1) →
      FullEuclidOSAxioms R S η P.permutedSchwinger ∧
      ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
        x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = 𝒮 n α x) := by
  have hsyn := os_full_wightman_reconstruction_of_linearGrowth
    hFull.toOSAxioms hcluster hlg hnorm
  have hloc := osReconstructed_localCommutativity_of_fullEuclid_linearGrowth hFull hlg
  rcases hsyn with ⟨hG, hschw, hvac, htr, hss, hfull⟩
  have hlocG : LocalCommutativity η
      ((osReconstructedTubeExtensionData_of_linearGrowth hFull.toOSAxioms hlg
        |>.toGeneralWightmanAxiomsWithUniqueVacuum hFull.toOSAxioms hcluster hnorm).WData.W) := by
    rwa [hG]
  refine ⟨hG, hlocG, PermSpacelikeLocality.of_localCommutativity hlocG,
    hschw, hvac, htr, hss, fun hη => ?_⟩
  rcases hfull hη hloc with ⟨hFE, hperm⟩
  refine ⟨hFE, fun n α x hx => ?_⟩
  exact fullEuclid_eq_of_eq_on_orderedEuclidN hFE.os1_rotation hFE.os3_permutation
    hFull.os1_rotation hFull.os3_permutation (fun β y hy => hperm n β y hy) α hx

theorem z2FreeFullEuclidOSAxioms :
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 z2FreeS where
  os0_smooth _ _ := contDiffOn_const
  os1_translation _ _ _ _ _ := rfl
  os1_rotation n U _ _ _ _ := by
    simp [z2FreeS, momentS, trivialRep]
  os2_hermiticity := z2FreeOSReconstructedWightman.osAxioms.os2_hermiticity
  os2_positivity := z2FreeOSReconstructedWightman.osAxioms.os2_positivity
  os3_permutation n π α x _ := by
    change z2FreeCoeff n = 1 ^ permInversions π * z2FreeCoeff n
    rw [one_pow, one_mul]

theorem z2Free_fullEuclid_os_wightman_reconstruction_of_linearGrowth :
    let hFull := z2FreeFullEuclidOSAxioms
    let hOS := hFull.toOSAxioms
    let hlg := z2FreeOSLinearGrowthCondition
    let hdiag := osDiagonalKernelBounded_of_linearGrowth trivialStarStructure hlg
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightmanOfDiagonalBounded hOS hdiag
    let A := T.toWightmanAxiomsOfDiagonalBounded hOS hdiag
    let U := T.osToWightmanUnitaryEquivOfDiagonalBounded hOS hdiag
    ¬ OSTimeClusterDecomposition hOS.toReflectionPositiveData ∧
    A.WData.W = z2FreeW ∧
    LocalCommutativity 1 z2FreeW ∧
    PermSpacelikeLocality 1 z2FreeW ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → z2FreeS n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare trivialRep P.poincare) a (U Ψ)) ∧
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 P.permutedSchwinger ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = z2FreeS n α x) := by
  have hsyn := fullEuclid_os_wightman_full_reconstruction_of_linearGrowth
    z2FreeFullEuclidOSAxioms z2FreeOSLinearGrowthCondition
  have hW : osReconstructedWightmanFamily_of_linearGrowth
      z2FreeFullEuclidOSAxioms.toOSAxioms z2FreeOSLinearGrowthCondition = z2FreeW :=
    z2Free_osReconstructedWightmanFamily_of_linearGrowth_eq
  rcases hsyn with ⟨hA, hloc, hperm_loc, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inl rfl) with ⟨hFE, hperm⟩
  have hW_eq : (osReconstructedTubeExtensionData_of_linearGrowth
      z2FreeFullEuclidOSAxioms.toOSAxioms z2FreeOSLinearGrowthCondition
        |>.toWightmanAxiomsOfDiagonalBounded z2FreeFullEuclidOSAxioms.toOSAxioms
          (osDiagonalKernelBounded_of_linearGrowth trivialStarStructure
            z2FreeOSLinearGrowthCondition)).WData.W = z2FreeW := hA.trans hW
  rw [hW_eq] at hloc hperm_loc
  exact ⟨not_osTimeClusterDecomposition_z2FreeOSData,
    hW_eq, hloc, hperm_loc, hschw, hvac, htr, hFE, hperm⟩

end Phase2LocalityEquivalence

end QFT
