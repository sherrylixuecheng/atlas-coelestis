import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.ReconstructionData

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

attribute [instance] ForwardConeSpectralMeasureFamily.instMeas
attribute [instance] ForwardConeSpectralMeasureFamily.instSFinite

namespace ForwardConeSpectralMeasureFamily

variable {ι : Type*}

theorem integrable_ρ_mul_schwartz (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) :
    Integrable (fun a : F.A n =>
      F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a))) (F.μ n) := by
  let C : ℝ := SchwartzMap.seminorm ℂ 0 0 g
  have h_meas_g : Measurable
      (fun a : F.A n => g (momentumToEuclidCLMN n (F.p n α a))) :=
    (g.continuous.comp (momentumToEuclidCLMN n).continuous).measurable.comp
      (F.measurable_p n α)
  refine Integrable.mono' ((F.integrable_ρ n α).norm.mul_const C)
    ((F.integrable_ρ n α).aestronglyMeasurable.mul h_meas_g.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun a => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (SchwartzMap.norm_le_seminorm ℂ g (momentumToEuclidCLMN n (F.p n α a)))
    (norm_nonneg (F.ρ n α a))

noncomputable def euclidSchwartzCLM (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun g => ∫ a : F.A n, F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a)) ∂(F.μ n))
    (fun g₁ g₂ => by
      have h_add :
          (fun a : F.A n =>
            F.ρ n α a * (g₁ + g₂) (momentumToEuclidCLMN n (F.p n α a))) =
          fun a : F.A n =>
            F.ρ n α a * g₁ (momentumToEuclidCLMN n (F.p n α a)) +
              F.ρ n α a * g₂ (momentumToEuclidCLMN n (F.p n α a)) := by
        ext a
        simp [mul_add]
      rw [h_add]
      exact integral_add (F.integrable_ρ_mul_schwartz n α g₁)
        (F.integrable_ρ_mul_schwartz n α g₂))
    (fun c g => by
      have h_smul :
          (fun a : F.A n =>
            F.ρ n α a * (c • g) (momentumToEuclidCLMN n (F.p n α a))) =
          fun a : F.A n =>
            c * (F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a))) := by
        ext a
        simp [smul_eq_mul, mul_left_comm]
      rw [h_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul])
    (by
      refine ⟨{(0, 0)}, ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n),
        integral_nonneg (fun _ => norm_nonneg _), fun g => ?_⟩
      let S0 : ℝ := ({(0, 0)} : Finset (ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) g
      have hS0 : SchwartzMap.seminorm ℂ 0 0 g ≤ S0 :=
        Seminorm.le_def.mp
          (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ)
            (Finset.mem_singleton_self (0, 0))) g
      calc ‖∫ a : F.A n, F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a)) ∂(F.μ n)‖
          ≤ ∫ a : F.A n, ‖F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a))‖ ∂(F.μ n) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ a : F.A n, ‖F.ρ n α a‖ * S0 ∂(F.μ n) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
              ((F.integrable_ρ n α).norm.mul_const S0)
              (Filter.Eventually.of_forall (fun a => ?_))
            dsimp only
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              ((SchwartzMap.norm_le_seminorm ℂ g
                (momentumToEuclidCLMN n (F.p n α a))).trans hS0)
              (norm_nonneg (F.ρ n α a))
        _ = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * S0 := integral_mul_const S0 _)

noncomputable def toWightmanFamily (F : ForwardConeSpectralMeasureFamily ι) :
    WightmanFamily ι :=
  fun n α =>
    PointwiseConvergenceCLM.precomp ℂ (minkowskiFourierSchwartzCLM n)
      (ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (F.euclidSchwartzCLM n α))

@[simp]
theorem toWightmanFamily_apply (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    F.toWightmanFamily n α f =
      ∫ a : F.A n, F.ρ n α a * minkowskiFourier f (F.p n α a) ∂(F.μ n) := by
  change ∫ a : F.A n, F.ρ n α a *
    (minkowskiFourierSchwartzCLM n f) (momentumToEuclidCLMN n (F.p n α a)) ∂(F.μ n) = _
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [← minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f (F.p n α a)]

theorem integrable_ρ_mul_minkowskiFourier (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun a : F.A n => F.ρ n α a * minkowskiFourier f (F.p n α a)) (F.μ n) := by
  have h_eq : (fun a : F.A n => F.ρ n α a * minkowskiFourier f (F.p n α a)) =
      fun a : F.A n => F.ρ n α a *
        (minkowskiFourierSchwartzCLM n f) (momentumToEuclidCLMN n (F.p n α a)) := by
    ext a
    rw [minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f (F.p n α a)]
  rw [h_eq]
  exact F.integrable_ρ_mul_schwartz n α (minkowskiFourierSchwartzCLM n f)

noncomputable def H (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  ∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z (F.p n α a) ∂(F.μ n)

theorem aestronglyMeasurable_ρ_mul_kernel (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    AEStronglyMeasurable
      (fun a : F.A n => F.ρ n α a * vladimirov_kernel n z (F.p n α a)) (F.μ n) := by
  have h_meas_k : Measurable (fun a : F.A n => vladimirov_kernel n z (F.p n α a)) :=
    (vladimirov_kernel_contDiff n z).continuous.measurable.comp (F.measurable_p n α)
  exact (F.integrable_ρ n α).aestronglyMeasurable.mul h_meas_k.aestronglyMeasurable

theorem integrable_ρ_mul_kernel_of_closed_forward_tube (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ closed_forward_tube_n n) :
    Integrable (fun a : F.A n => F.ρ n α a * vladimirov_kernel n z (F.p n α a)) (F.μ n) := by
  refine Integrable.mono' (F.integrable_ρ n α).norm (F.aestronglyMeasurable_ρ_mul_kernel n α z)
    (Filter.Eventually.of_forall (fun a => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (F.ρ n α a))
    (vladimirov_kernel_norm_le_one_of_closed_forward_tube_n n (F.mem_forwardCone n α a) hz)

theorem norm_H_le_of_closed_forward_tube (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ closed_forward_tube_n n) :
    ‖F.H n α z‖ ≤ ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n) := by
  unfold H
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (F.integrable_ρ n α).norm (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg (F.ρ n α a))
    (vladimirov_kernel_norm_le_one_of_closed_forward_tube_n n (F.mem_forwardCone n α a) hz)

theorem norm_H_le (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖F.H n α z‖ ≤ ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n) :=
  F.norm_H_le_of_closed_forward_tube n α (forward_tube_n_subset_closed_forward_tube_n n hz)

theorem continuous_vladimirov_kernel_fst (n : ℕ) (p : Fin n → Fin 4 → ℝ) :
    Continuous (fun z : Fin n → Fin 4 → ℂ => vladimirov_kernel n z p) :=
  continuous_iff_continuousAt.mpr (fun z => (vladimirov_kernel_analyticAt n p z).continuousAt)

theorem continuousOn_H_closed_forward_tube (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    ContinuousOn (F.H n α) (closed_forward_tube_n n) := by
  unfold H
  refine MeasureTheory.continuousOn_of_dominated
    (fun z _hz => F.aestronglyMeasurable_ρ_mul_kernel n α z)
    (fun z hz => Filter.Eventually.of_forall (fun a => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg (F.ρ n α a))
        (vladimirov_kernel_norm_le_one_of_closed_forward_tube_n n
          (F.mem_forwardCone n α a) hz)))
    (F.integrable_ρ n α).norm
    (Filter.Eventually.of_forall (fun a =>
      (continuous_const.mul (continuous_vladimirov_kernel_fst n (F.p n α a))).continuousOn))

theorem continuous_H_real (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    Continuous (fun x : Fin n → Fin 4 → ℝ => F.H n α (coeReal n x)) := by
  have h_coe : Continuous (coeReal n) :=
    continuous_pi (fun i => continuous_pi (fun μ =>
      Complex.continuous_ofReal.comp ((continuous_apply μ).comp (continuous_apply i))))
  exact continuousOn_univ.mp
    ((F.continuousOn_H_closed_forward_tube n α).comp h_coe.continuousOn
      (fun x _ => coeReal_mem_closed_forward_tube_n n x))

theorem exists_pos_coneGap_lower_bound {n : ℕ} (hn : 2 ≤ n)
    {z₀ : Fin n → Fin 4 → ℂ} (hz₀ : z₀ ∈ forward_tube_n n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (i : Fin n) (hi : i.val + 1 < n),
      c₀ ≤ coneGap (diff_im n z₀ i hi) := by
  let S_idx : Finset { i : Fin n // i.val + 1 < n } := Finset.univ
  have h_ne : S_idx.Nonempty := ⟨⟨⟨0, by omega⟩, by dsimp; omega⟩, Finset.mem_univ _⟩
  let g : { i : Fin n // i.val + 1 < n } → ℝ := fun u => coneGap (diff_im n z₀ u.1 u.2)
  refine ⟨S_idx.inf' h_ne g, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro u _
    exact coneGap_pos _ (diff_im_mem_forward_cone n z₀ hz₀ u.1 u.2)
  · intro i hi
    exact (Finset.inf'_le_iff h_ne).mpr ⟨⟨i, hi⟩, Finset.mem_univ _, le_rfl⟩

noncomputable def powerBasisCoeff (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z₀ : Fin n → Fin 4 → ℂ)
    (k : ℕ) (j : Fin k → Fin n × Fin 4) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ *
    ∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
      (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))) ∂(F.μ n)

noncomputable def powerSeries (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z₀ : Fin n → Fin 4 → ℂ) :
    FormalMultilinearSeries ℂ (Fin n → Fin 4 → ℂ) ℂ :=
  fun k => ∑ j : Fin k → Fin n × Fin 4,
    F.powerBasisCoeff n α z₀ k j • vladimirov_monomial_multilinear n k j

theorem integrable_powerBasisIntegrand (F : ForwardConeSpectralMeasureFamily ι)
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ι) {z₀ : Fin n → Fin 4 → ℂ}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), c₀ ≤ coneGap (diff_im n z₀ i hi))
    (k : ℕ) (j : Fin k → Fin n × Fin 4) :
    Integrable (fun a : F.A n =>
      F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
        (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))))
      (F.μ n) := by
  let M : ℝ := (Nat.factorial k : ℝ) * (2 / c₀) ^ k
  have h_meas_prod : Measurable (fun a : F.A n =>
      ∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))) := by
    refine Finset.measurable_prod Finset.univ (fun m _ => ?_)
    have h_cont : Continuous (fun q : Fin n → Fin 4 → ℝ =>
        vladimirov_phase_z_CLM n q (vladimirov_basis n (j m))) := by
      have h_eq : (fun q : Fin n → Fin 4 → ℝ =>
          vladimirov_phase_z_CLM n q (vladimirov_basis n (j m))) =
          vladimirov_phase_CLM n (vladimirov_basis n (j m)) := by
        ext q
        exact (vladimirov_phase_clm_eq_phase_z_clm n (vladimirov_basis n (j m)) q).symm
      rw [h_eq]
      exact (vladimirov_phase_CLM n (vladimirov_basis n (j m))).continuous
    exact h_cont.measurable.comp (F.measurable_p n α)
  refine Integrable.mono' ((F.integrable_ρ n α).norm.mul_const M)
    ((F.aestronglyMeasurable_ρ_mul_kernel n α z₀).mul h_meas_prod.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun a => ?_))
  have hp := F.mem_forwardCone n α a
  let S : ℝ := partialSumEnergy n (F.p n α a)
  have hS_nn : 0 ≤ S := partialSumEnergy_nonneg n hp
  have h_pair : c₀ * S ≤ totalConePairing n (F.p n α a) z₀ :=
    totalConePairing_ge_mul_partialSumEnergy n hp hgap
  have h_ker : ‖vladimirov_kernel n z₀ (F.p n α a)‖ ≤ Real.exp (-(c₀ * S)) := by
    rw [vladimirov_kernel_norm, sum_minkowskiInner_im_eq_neg_totalConePairing n _ z₀ hp.1]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_prod :
      ‖∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖ ≤
        (2 * S) ^ k := by
    rw [norm_prod]
    calc ∏ m : Fin k, ‖vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖
        ≤ ∏ _m : Fin k, (2 * S) := Finset.prod_le_prod₀
          (fun _ _ => norm_nonneg _)
          (fun m _ => norm_vladimirov_phase_z_basis_le hn hp (j m))
      _ = (2 * S) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_fac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h_exp_le : (c₀ * S) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c₀ * S) :=
    Real.pow_div_factorial_le_exp (c₀ * S) (mul_nonneg hc₀.le hS_nn) k
  have h_prod_ker :
      ‖vladimirov_kernel n z₀ (F.p n α a)‖ *
        ‖∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖ ≤ M := by
    calc ‖vladimirov_kernel n z₀ (F.p n α a)‖ *
          ‖∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖
        ≤ Real.exp (-(c₀ * S)) * (2 * S) ^ k :=
          mul_le_mul h_ker h_prod (norm_nonneg _) (Real.exp_pos _).le
      _ = M * (Real.exp (-(c₀ * S)) * ((c₀ * S) ^ k / (Nat.factorial k : ℝ))) := by
          dsimp [M]
          have h_pow_c : (2 / c₀) ^ k * (c₀ * S) ^ k = (2 * S) ^ k := by
            rw [← mul_pow]
            congr 1
            field_simp [hc₀.ne']
          have h_fac_ne : (Nat.factorial k : ℝ) ≠ 0 := h_fac_pos.ne'
          calc Real.exp (-(c₀ * S)) * (2 * S) ^ k
              = Real.exp (-(c₀ * S)) * ((2 / c₀) ^ k * (c₀ * S) ^ k) := by rw [h_pow_c]
            _ = (Nat.factorial k : ℝ) * (2 / c₀) ^ k *
                  (Real.exp (-(c₀ * S)) * ((c₀ * S) ^ k / (Nat.factorial k : ℝ))) := by
                field_simp [h_fac_ne]
      _ ≤ M * (Real.exp (-(c₀ * S)) * Real.exp (c₀ * S)) := by
          have hM_nn : 0 ≤ M := by dsimp [M]; positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_exp_le (Real.exp_pos _).le) hM_nn
      _ = M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h_prod_ker (norm_nonneg (F.ρ n α a))

theorem norm_powerBasisCoeff_le (F : ForwardConeSpectralMeasureFamily ι)
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ι) {z₀ : Fin n → Fin 4 → ℂ}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), c₀ ≤ coneGap (diff_im n z₀ i hi))
    (k : ℕ) (j : Fin k → Fin n × Fin 4) :
    ‖F.powerBasisCoeff n α z₀ k j‖ ≤
      (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (2 / c₀) ^ k := by
  dsimp [powerBasisCoeff]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  let M : ℝ := (Nat.factorial k : ℝ) * (2 / c₀) ^ k
  have h_fac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h_int_bound :
      ‖∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
          (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m)))
          ∂(F.μ n)‖ ≤
        (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      ((F.integrable_ρ n α).norm.mul_const M)
      (Filter.Eventually.of_forall (fun a => ?_))
    dsimp only
    have hp := F.mem_forwardCone n α a
    let S : ℝ := partialSumEnergy n (F.p n α a)
    have hS_nn : 0 ≤ S := partialSumEnergy_nonneg n hp
    have h_pair := totalConePairing_ge_mul_partialSumEnergy n hp hgap
    have h_ker : ‖vladimirov_kernel n z₀ (F.p n α a)‖ ≤ Real.exp (-(c₀ * S)) := by
      rw [vladimirov_kernel_norm, sum_minkowskiInner_im_eq_neg_totalConePairing n _ z₀ hp.1]
      exact Real.exp_le_exp.mpr (by linarith)
    have h_prod :
        ‖∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖ ≤
          (2 * S) ^ k := by
      rw [norm_prod]
      calc ∏ m : Fin k, ‖vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖
          ≤ ∏ _m : Fin k, (2 * S) := Finset.prod_le_prod₀
            (fun _ _ => norm_nonneg _)
            (fun m _ => norm_vladimirov_phase_z_basis_le hn hp (j m))
        _ = (2 * S) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_exp_le : (c₀ * S) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c₀ * S) :=
      Real.pow_div_factorial_le_exp (c₀ * S) (mul_nonneg hc₀.le hS_nn) k
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (F.ρ n α a))
    calc ‖vladimirov_kernel n z₀ (F.p n α a)‖ *
          ‖∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))‖
        ≤ Real.exp (-(c₀ * S)) * (2 * S) ^ k :=
          mul_le_mul h_ker h_prod (norm_nonneg _) (Real.exp_pos _).le
      _ = M * (Real.exp (-(c₀ * S)) * ((c₀ * S) ^ k / (Nat.factorial k : ℝ))) := by
          dsimp [M]
          have h_pow_c : (2 / c₀) ^ k * (c₀ * S) ^ k = (2 * S) ^ k := by
            rw [← mul_pow]
            congr 1
            field_simp [hc₀.ne']
          have h_fac_ne : (Nat.factorial k : ℝ) ≠ 0 := h_fac_pos.ne'
          calc Real.exp (-(c₀ * S)) * (2 * S) ^ k
              = Real.exp (-(c₀ * S)) * ((2 / c₀) ^ k * (c₀ * S) ^ k) := by rw [h_pow_c]
            _ = (Nat.factorial k : ℝ) * (2 / c₀) ^ k *
                  (Real.exp (-(c₀ * S)) * ((c₀ * S) ^ k / (Nat.factorial k : ℝ))) := by
                field_simp [h_fac_ne]
      _ ≤ M * (Real.exp (-(c₀ * S)) * Real.exp (c₀ * S)) := by
          have hM_nn : 0 ≤ M := by dsimp [M]; positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_exp_le (Real.exp_pos _).le) hM_nn
      _ = M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc (Nat.factorial k : ℝ)⁻¹ *
        ‖∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
          (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m)))
          ∂(F.μ n)‖
      ≤ (Nat.factorial k : ℝ)⁻¹ * ((∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * M) :=
        mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr h_fac_pos.le)
    _ = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (2 / c₀) ^ k := by
        dsimp [M]
        field_simp [h_fac_pos.ne']

theorem norm_powerSeries_le (F : ForwardConeSpectralMeasureFamily ι)
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ι) {z₀ : Fin n → Fin 4 → ℂ}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), c₀ ≤ coneGap (diff_im n z₀ i hi))
    (k : ℕ) :
    ‖F.powerSeries n α z₀ k‖ ≤
      (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (8 * (n : ℝ) / c₀) ^ k := by
  dsimp [powerSeries]
  refine (norm_sum_le Finset.univ _).trans ?_
  have h_each : ∀ j : Fin k → Fin n × Fin 4,
      ‖F.powerBasisCoeff n α z₀ k j • vladimirov_monomial_multilinear n k j‖ ≤
        (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (2 / c₀) ^ k := by
    intro j
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (vladimirov_monomial_multilinear_norm_le n k j)).trans
      (F.norm_powerBasisCoeff_le hn α hc₀ hgap k j)
  calc ∑ j : Fin k → Fin n × Fin 4,
        ‖F.powerBasisCoeff n α z₀ k j • vladimirov_monomial_multilinear n k j‖
      ≤ ∑ _j : Fin k → Fin n × Fin 4,
          ((∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (2 / c₀) ^ k) :=
        Finset.sum_le_sum (fun j _ => h_each j)
    _ = ((Fintype.card (Fin k → Fin n × Fin 4) : ℕ) : ℝ) *
          ((∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (2 / c₀) ^ k) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (8 * (n : ℝ) / c₀) ^ k := by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin]
        push_cast
        have h_pow : ((n : ℝ) * 4) ^ k * (2 / c₀) ^ k = (8 * (n : ℝ) / c₀) ^ k := by
          rw [← mul_pow]
          congr 1
          ring
        calc (((n : ℝ) * 4) ^ k) * ((∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (2 / c₀) ^ k)
            = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (((n : ℝ) * 4) ^ k * (2 / c₀) ^ k) := by
              ring
          _ = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (8 * (n : ℝ) / c₀) ^ k := by
              rw [h_pow]

theorem powerSeries_apply_diag (F : ForwardConeSpectralMeasureFamily ι)
    {n : ℕ} (hn : 2 ≤ n) (α : Fin n → ι) {z₀ : Fin n → Fin 4 → ℂ}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), c₀ ≤ coneGap (diff_im n z₀ i hi))
    (k : ℕ) (y : Fin n → Fin 4 → ℂ) :
    (F.powerSeries n α z₀ k) (fun _ => y) =
      ∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
        ((vladimirov_phase_z_CLM n (F.p n α a) y) ^ k / (Nat.factorial k : ℂ)) ∂(F.μ n) := by
  dsimp [powerSeries, powerBasisCoeff]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    vladimirov_monomial_multilinear_diag]
  have h_pull :
      (∑ j : Fin k → Fin n × Fin 4,
        ((Nat.factorial k : ℂ)⁻¹ *
          ∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
            (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m)))
            ∂(F.μ n)) *
          ∏ m : Fin k, y (j m).1 (j m).2) =
      ∑ j : Fin k → Fin n × Fin 4,
        ∫ a : F.A n,
          ((Nat.factorial k : ℂ)⁻¹ * (∏ m : Fin k, y (j m).1 (j m).2)) *
            (F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
              (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))))
          ∂(F.μ n) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul]
    ring
  rw [h_pull, ← integral_finsetSum Finset.univ (fun j _ =>
    (F.integrable_powerBasisIntegrand hn α hc₀ hgap k j).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  have h_sum_a :
      (∑ j : Fin k → Fin n × Fin 4,
        ((Nat.factorial k : ℂ)⁻¹ * (∏ m : Fin k, y (j m).1 (j m).2)) *
          (F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
            (∏ m : Fin k, vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m))))) =
      F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
        ((Nat.factorial k : ℂ)⁻¹ *
          ∑ j : Fin k → Fin n × Fin 4,
            (∏ m : Fin k, y (j m).1 (j m).2) *
              (∏ m : Fin k,
                vladimirov_phase_z_CLM n (F.p n α a) (vladimirov_basis n (j m)))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [h_sum_a, ← vladimirov_phase_pow_expansion n (F.p n α a) y k]
  ring

theorem analyticAt_H (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) {z₀ : Fin n → Fin 4 → ℂ} (hz₀ : z₀ ∈ forward_tube_n n) :
    AnalyticAt ℂ (F.H n α) z₀ := by
  by_cases hn : n ≤ 1
  · interval_cases n
    · have h_const : F.H 0 α = fun _ => ∫ a : F.A 0, F.ρ 0 α a ∂(F.μ 0) := by
        ext z
        unfold H
        refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
        simp [vladimirov_kernel]
      rw [h_const]
      exact analyticAt_const
    · have h_const : F.H 1 α = fun _ => ∫ a : F.A 1, F.ρ 1 α a ∂(F.μ 1) := by
        ext z
        unfold H
        refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
        dsimp only
        rw [forwardConeSpectralRegion_one_eq_zero (F.p 1 α a) (F.mem_forwardCone 1 α a),
          vladimirov_kernel_zero_p z, mul_one]
      rw [h_const]
      exact analyticAt_const
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨c₀, hc₀, hgap⟩ := exists_pos_coneGap_lower_bound hn2 hz₀
    let r_real : ℝ := c₀ / (16 * (n : ℝ))
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
    have hr_pos : 0 < r_real := by dsimp [r_real]; positivity
    let r_nn : NNReal := ⟨r_real, hr_pos.le⟩
    let P := F.powerSeries n α z₀
    have hr_le : (r_nn : ENNReal) ≤ P.radius := by
      refine FormalMultilinearSeries.le_radius_of_bound (p := P)
        (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) (r := r_nn) (fun k => ?_)
      have h_norm := F.norm_powerSeries_le hn2 α hc₀ hgap k
      have h_r_eq : (r_nn : ℝ) = c₀ / (16 * (n : ℝ)) := rfl
      have h_prod_r : (8 * (n : ℝ) / c₀) ^ k * (r_nn : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
        rw [h_r_eq, ← mul_pow]
        congr 1
        field_simp [hc₀.ne', hn_pos.ne']
        ring
      have h_half_le : (1 / 2 : ℝ) ^ k ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      calc ‖P k‖ * (r_nn : ℝ) ^ k
          ≤ ((∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (8 * (n : ℝ) / c₀) ^ k) *
              (r_nn : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right h_norm (pow_nonneg hr_pos.le k)
        _ = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * (1 / 2 : ℝ) ^ k := by
            rw [mul_assoc, h_prod_r]
        _ ≤ (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * 1 :=
            mul_le_mul_of_nonneg_left h_half_le (integral_nonneg (fun _ => norm_nonneg _))
        _ = ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n) := mul_one _
    refine ⟨P, r_nn, ?_⟩
    refine ⟨hr_le, ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr_pos), fun {y} hy => ?_⟩
    have hy_norm : ‖y‖ < r_real := by
      change ‖y‖ < (r_nn : ℝ)
      simpa [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] using hy
    have h_fn_eq : (fun k : ℕ => P k (fun _ => y)) =
        fun k : ℕ => ∫ a : F.A n,
          F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a) *
            ((vladimirov_phase_z_CLM n (F.p n α a) y) ^ k / (Nat.factorial k : ℂ)) ∂(F.μ n) := by
      ext k
      exact F.powerSeries_apply_diag hn2 α hc₀ hgap k y
    rw [h_fn_eq]
    unfold H
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k a => ‖F.ρ n α a‖ * (1 / 2 : ℝ) ^ k)
      (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · have h_meas_y : Measurable (fun a : F.A n =>
          (vladimirov_phase_z_CLM n (F.p n α a) y) ^ k / (Nat.factorial k : ℂ)) := by
        have h_cont_base : Continuous
            (fun q : Fin n → Fin 4 → ℝ => vladimirov_phase_z_CLM n q y) := by
          have h_eq : (fun q : Fin n → Fin 4 → ℝ => vladimirov_phase_z_CLM n q y) =
              vladimirov_phase_CLM n y := by
            ext q
            exact (vladimirov_phase_clm_eq_phase_z_clm n y q).symm
          rw [h_eq]
          exact (vladimirov_phase_CLM n y).continuous
        exact ((h_cont_base.pow k).div_const _).measurable.comp (F.measurable_p n α)
      exact (F.aestronglyMeasurable_ρ_mul_kernel n α z₀).mul h_meas_y.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun a => ?_)
      have hp := F.mem_forwardCone n α a
      let S : ℝ := partialSumEnergy n (F.p n α a)
      have hS_nn : 0 ≤ S := partialSumEnergy_nonneg n hp
      have h_pair := totalConePairing_ge_mul_partialSumEnergy n hp hgap
      have h_ker : ‖vladimirov_kernel n z₀ (F.p n α a)‖ ≤ Real.exp (-(c₀ * S)) := by
        rw [vladimirov_kernel_norm, sum_minkowskiInner_im_eq_neg_totalConePairing n _ z₀ hp.1]
        exact Real.exp_le_exp.mpr (by linarith)
      have h_ph : ‖vladimirov_phase_z_CLM n (F.p n α a) y‖ ≤ (c₀ / 2) * S := by
        have h1 := norm_vladimirov_phase_z_le hn2 hp y
        have h2 : (8 * (n : ℝ)) * S * ‖y‖ ≤ (8 * (n : ℝ)) * S * r_real :=
          mul_le_mul_of_nonneg_left hy_norm.le (by positivity)
        have h3 : (8 * (n : ℝ)) * S * r_real = (c₀ / 2) * S := by
          dsimp [r_real]
          field_simp [hn_pos.ne']
          ring
        linarith
      have h_fac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h_pow_div :
          ‖(vladimirov_phase_z_CLM n (F.p n α a) y) ^ k / (Nat.factorial k : ℂ)‖ ≤
            (1 / 2 : ℝ) ^ k * ((c₀ * S) ^ k / (Nat.factorial k : ℝ)) := by
        rw [norm_div, norm_pow, Complex.norm_natCast]
        have h_pow_le :
            ‖vladimirov_phase_z_CLM n (F.p n α a) y‖ ^ k ≤ ((c₀ / 2) * S) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) h_ph k
        calc ‖vladimirov_phase_z_CLM n (F.p n α a) y‖ ^ k / (Nat.factorial k : ℝ)
            ≤ ((c₀ / 2) * S) ^ k / (Nat.factorial k : ℝ) :=
              div_le_div_of_nonneg_right h_pow_le h_fac_pos.le
          _ = (1 / 2 : ℝ) ^ k * ((c₀ * S) ^ k / (Nat.factorial k : ℝ)) := by
              have h_split : ((c₀ / 2) * S) ^ k = (1 / 2 : ℝ) ^ k * (c₀ * S) ^ k := by
                rw [← mul_pow]
                congr 1
                ring
              rw [h_split, mul_div_assoc]
      have h_exp_le : (c₀ * S) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c₀ * S) :=
        Real.pow_div_factorial_le_exp (c₀ * S) (mul_nonneg hc₀.le hS_nn) k
      rw [norm_mul, norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (F.ρ n α a))
      calc ‖vladimirov_kernel n z₀ (F.p n α a)‖ *
            ‖(vladimirov_phase_z_CLM n (F.p n α a) y) ^ k / (Nat.factorial k : ℂ)‖
          ≤ Real.exp (-(c₀ * S)) * ((1 / 2 : ℝ) ^ k * ((c₀ * S) ^ k / (Nat.factorial k : ℝ))) :=
            mul_le_mul h_ker h_pow_div (norm_nonneg _) (Real.exp_pos _).le
        _ = (1 / 2 : ℝ) ^ k * (Real.exp (-(c₀ * S)) * ((c₀ * S) ^ k / (Nat.factorial k : ℝ))) := by
            ring
        _ ≤ (1 / 2 : ℝ) ^ k * (Real.exp (-(c₀ * S)) * Real.exp (c₀ * S)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h_exp_le (Real.exp_pos _).le)
              (pow_nonneg (by norm_num) k)
        _ = (1 / 2 : ℝ) ^ k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · exact Filter.Eventually.of_forall (fun a =>
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ‖F.ρ n α a‖)
    · have h_sum_bound :
          (fun a : F.A n => ∑' k : ℕ, ‖F.ρ n α a‖ * (1 / 2 : ℝ) ^ k) =
          fun a : F.A n => ‖F.ρ n α a‖ * (∑' k : ℕ, (1 / 2 : ℝ) ^ k) := by
        ext a
        exact tsum_mul_left
      rw [h_sum_bound]
      exact (F.integrable_ρ n α).norm.mul_const _
    · refine Filter.Eventually.of_forall (fun a => ?_)
      let w : ℂ := vladimirov_phase_z_CLM n (F.p n α a) y
      have h_exp : HasSum (fun k : ℕ => w ^ k / (Nat.factorial k : ℂ)) (Complex.exp w) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp w
      have h_ker_add :
          vladimirov_kernel n (z₀ + y) (F.p n α a) =
            vladimirov_kernel n z₀ (F.p n α a) * Complex.exp w := by
        change Complex.exp (vladimirov_phase_z_CLM n (F.p n α a) (z₀ + y)) =
          Complex.exp (vladimirov_phase_z_CLM n (F.p n α a) z₀) * Complex.exp w
        rw [vladimirov_phase_z_CLM_add, Complex.exp_add]
      rw [h_ker_add, ← mul_assoc]
      exact h_exp.mul_left (F.ρ n α a * vladimirov_kernel n z₀ (F.p n α a))

theorem analyticOnNhd_H (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOnNhd ℂ (F.H n α) (forward_tube_n n) :=
  fun _ hz => F.analyticAt_H n α hz

theorem analyticOn_H (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (F.H n α) (forward_tube_n n) :=
  (F.analyticOnNhd_H n α).analyticOn

theorem integrable_prod_kernel_line_mul_f (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 ≤ t) :
    Integrable
      (Function.uncurry (fun (a : F.A n) (x : Fin n → Fin 4 → ℝ) =>
        F.ρ n α a * (vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α a) * f x)))
      ((F.μ n).prod volume) := by
  have h_uncurry :
      Function.uncurry (fun (a : F.A n) (x : Fin n → Fin 4 → ℝ) =>
        F.ρ n α a * (vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α a) * f x)) =
      fun ax : F.A n × (Fin n → Fin 4 → ℝ) =>
        F.ρ n α ax.1 *
          (vladimirov_kernel n (tubeBoundaryLine n ax.2 v t) (F.p n α ax.1) * f ax.2) := rfl
  rw [h_uncurry]
  have h_dom : Integrable
      (fun ax : F.A n × (Fin n → Fin 4 → ℝ) => ‖F.ρ n α ax.1‖ * ‖f ax.2‖)
      ((F.μ n).prod volume) :=
    (F.integrable_ρ n α).norm.mul_prod f.integrable.norm
  have h_meas_ker : Measurable
      (fun ax : F.A n × (Fin n → Fin 4 → ℝ) =>
        vladimirov_kernel n (tubeBoundaryLine n ax.2 v t) (F.p n α ax.1)) := by
    have h_phase : Measurable
        (fun ax : F.A n × (Fin n → Fin 4 → ℝ) =>
          -Complex.I * ∑ k : Fin n,
            minkowskiInnerC (fun μ => (F.p n α ax.1 k μ : ℂ))
              (tubeBoundaryLine n ax.2 v t k)) := by
      refine measurable_const.mul (Finset.measurable_sum Finset.univ (fun k _ => ?_))
      have hk1 : Measurable
          (fun ax : F.A n × (Fin n → Fin 4 → ℝ) => F.p n α ax.1 k) :=
        (measurable_pi_apply k).comp ((F.measurable_p n α).comp measurable_fst)
      have hk2 : Measurable
          (fun ax : F.A n × (Fin n → Fin 4 → ℝ) => ax.2 k) :=
        (measurable_pi_apply k).comp measurable_snd
      have hm1 : ∀ μ : Fin 4, Measurable
          (fun ax : F.A n × (Fin n → Fin 4 → ℝ) => (F.p n α ax.1 k μ : ℂ)) :=
        fun μ => Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply μ).comp hk1)
      have hm2 : ∀ μ : Fin 4, Measurable
          (fun ax : F.A n × (Fin n → Fin 4 → ℝ) => tubeBoundaryLine n ax.2 v t k μ) :=
        fun μ => (Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply μ).comp hk2)).add measurable_const
      exact (((hm1 0).mul (hm2 0)).sub ((hm1 1).mul (hm2 1))).sub
        ((hm1 2).mul (hm2 2)) |>.sub ((hm1 3).mul (hm2 3))
    exact Complex.continuous_exp.measurable.comp h_phase
  have h_meas_f : AEStronglyMeasurable
      (fun ax : F.A n × (Fin n → Fin 4 → ℝ) => f ax.2) ((F.μ n).prod volume) :=
    f.integrable.aestronglyMeasurable.comp_snd
  have h_meas : AEStronglyMeasurable
      (fun ax : F.A n × (Fin n → Fin 4 → ℝ) =>
        F.ρ n α ax.1 *
          (vladimirov_kernel n (tubeBoundaryLine n ax.2 v t) (F.p n α ax.1) * f ax.2))
      ((F.μ n).prod volume) :=
    ((F.integrable_ρ n α).aestronglyMeasurable.comp_fst).mul
      (h_meas_ker.aestronglyMeasurable.mul h_meas_f)
  refine Integrable.mono' h_dom h_meas (Filter.Eventually.of_forall (fun ax => ?_))
  rw [norm_mul, norm_mul]
  have hz_cl : tubeBoundaryLine n ax.2 v t ∈ closed_forward_tube_n n :=
    tubeBoundaryLine_mem_closed_forward_tube_n n ax.2 hv ht
  have hk_le : ‖vladimirov_kernel n (tubeBoundaryLine n ax.2 v t) (F.p n α ax.1)‖ ≤ 1 :=
    vladimirov_kernel_norm_le_one_of_closed_forward_tube_n n
      (F.mem_forwardCone n α ax.1) hz_cl
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg (f ax.2)) hk_le)
    (norm_nonneg (F.ρ n α ax.1))

theorem integral_H_line_mul_f (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x : Fin n → Fin 4 → ℝ, F.H n α (tubeBoundaryLine n x v t) * f x) =
      ∫ a : F.A n, F.ρ n α a *
        (∫ x : Fin n → Fin 4 → ℝ,
          vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α a) * f x) ∂(F.μ n) := by
  have h_lhs :
      (fun x : Fin n → Fin 4 → ℝ => F.H n α (tubeBoundaryLine n x v t) * f x) =
      fun x : Fin n → Fin 4 → ℝ =>
        ∫ a : F.A n, F.ρ n α a *
          (vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α a) * f x) ∂(F.μ n) := by
    ext x
    unfold H
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun a => mul_assoc _ _ _))
  have h_rhs :
      (fun a : F.A n => F.ρ n α a *
        (∫ x : Fin n → Fin 4 → ℝ,
          vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α a) * f x)) =
      fun a : F.A n =>
        ∫ x : Fin n → Fin 4 → ℝ,
          F.ρ n α a * (vladimirov_kernel n (tubeBoundaryLine n x v t) (F.p n α a) * f x) := by
    ext a
    exact (integral_const_mul (F.ρ n α a) _).symm
  rw [h_lhs, h_rhs]
  exact (MeasureTheory.integral_integral_swap
    (F.integrable_prod_kernel_line_mul_f n α f hv ht)).symm

theorem tendsto_integral_H_line_mul_f (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        F.H n α (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (F.toWightmanFamily n α f)) := by
  let C_f : ℝ := SchwartzMap.seminorm ℂ 0 0 (minkowskiFourierSchwartzCLM n f)
  let G : ℝ → F.A n → ℂ := fun t a =>
    F.ρ n α a * (Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) *
      minkowskiInner (F.p n α a k) v : ℂ) * minkowskiFourier f (F.p n α a))
  have h_ev :
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, F.H n α (tubeBoundaryLine n x v t) * f x) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => ∫ a : F.A n, G t a ∂(F.μ n)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [F.integral_H_line_mul_f n α f hv ht.le]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
    dsimp [G]
    rw [integral_vladimirov_kernel_line_mul_f n f (F.p n α a) v t]
  rw [tendsto_congr' h_ev, F.toWightmanFamily_apply n α f]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun a => ‖F.ρ n α a‖ * C_f) ?_ ?_
    ((F.integrable_ρ n α).norm.mul_const C_f) ?_
  · refine Filter.Eventually.of_forall (fun t => ?_)
    have h_cont_q : Continuous (fun q : Fin n → Fin 4 → ℝ =>
        Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℂ) *
          minkowskiFourier f q) := by
      have h_lin : Continuous (fun q : Fin n → Fin 4 → ℝ =>
          (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℂ)) := by
        have h_real : Continuous (fun q : Fin n → Fin 4 → ℝ =>
            t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (q k) v) := by
          have h_inner : ∀ k : Fin n,
              Continuous (fun q : Fin n → Fin 4 → ℝ => minkowskiInner (q k) v) := by
            intro k
            have h_eq : (fun q : Fin n → Fin 4 → ℝ => minkowskiInner (q k) v) =
                fun q => q k 0 * v 0 - q k 1 * v 1 - q k 2 * v 2 - q k 3 * v 3 :=
              funext fun q => minkowskiInner_explicit (q k) v
            rw [h_eq]
            have hc : ∀ μ : Fin 4, Continuous (fun q : Fin n → Fin 4 → ℝ => q k μ) :=
              fun μ => (continuous_apply μ).comp (continuous_apply k)
            exact (((hc 0).mul continuous_const).sub ((hc 1).mul continuous_const)).sub
              ((hc 2).mul continuous_const) |>.sub ((hc 3).mul continuous_const)
          have h_sum : Continuous (fun q : Fin n → Fin 4 → ℝ =>
              ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (q k) v) :=
            continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (h_inner k)
          exact continuous_const.mul h_sum
        have h_eq_c : (fun q : Fin n → Fin 4 → ℝ =>
            (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℂ)) =
            fun q => ((t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (q k) v : ℝ) : ℂ) := by
          ext q
          push_cast
          rfl
        rw [h_eq_c]
        exact Complex.continuous_ofReal.comp h_real
      exact (Complex.continuous_exp.comp h_lin).mul (continuous_minkowskiFourier n f)
    exact (F.integrable_ρ n α).aestronglyMeasurable.mul
      (h_cont_q.measurable.comp (F.measurable_p n α)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine Filter.Eventually.of_forall (fun a => ?_)
    dsimp [G]
    rw [norm_mul, norm_mul]
    have h_exp_norm :
        ‖Complex.exp (t * ∑ k : Fin n, ((k : ℕ) : ℝ) *
          minkowskiInner (F.p n α a k) v : ℂ)‖ ≤ 1 := by
      have h_cast :
          (t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (F.p n α a k) v : ℂ) =
          ((t * ∑ k : Fin n, ((k : ℕ) : ℝ) * minkowskiInner (F.p n α a k) v : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [h_cast, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le
        (sum_k_minkowskiInner_le_zero_of_forwardConeSpectralRegion n
          (F.mem_forwardCone n α a) hv))
    have h_four := norm_minkowskiFourier_le_seminorm n f (F.p n α a)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (norm_nonneg _) h_exp_norm).trans h_four)
      (norm_nonneg (F.ρ n α a))
  · refine Filter.Eventually.of_forall (fun a => ?_)
    have h_cont_t : Continuous (fun t : ℝ => G t a) :=
      continuous_const.mul
        ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)
    have h0 : G 0 a = F.ρ n α a * minkowskiFourier f (F.p n α a) := by
      dsimp [G]
      simp
    rw [← h0]
    exact (h_cont_t.tendsto 0).mono_left nhdsWithin_le_nhds

noncomputable def toTubeExtension (F : ForwardConeSpectralMeasureFamily ι) :
    TubeExtension F.toWightmanFamily where
  H := F.H
  analytic n α := F.analyticOn_H n α
  boundary n α f _v hv := F.tendsto_integral_H_line_mul_f n α f hv

@[simp]
theorem toTubeExtension_H (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    F.toTubeExtension.H n α z = F.H n α z := rfl

theorem integrable_H_real_mul_f (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun x : Fin n → Fin 4 → ℝ => F.H n α (coeReal n x) * f x) volume := by
  let M : ℝ := ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)
  refine Integrable.mono' (f.integrable.norm.const_mul M)
    (((F.continuous_H_real n α).mul f.continuous).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun x => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (F.norm_H_le_of_closed_forward_tube n α (coeReal_mem_closed_forward_tube_n n x))
    (norm_nonneg (f x))

theorem toWightmanFamily_eq_integral_H_real (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    F.toWightmanFamily n α f =
      ∫ x : Fin n → Fin 4 → ℝ, F.H n α (coeReal n x) * f x := by
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  have h_line0 : ∀ x : Fin n → Fin 4 → ℝ,
      tubeBoundaryLine n x (euclidTimeVec 1) 0 = coeReal n x := by
    intro x
    ext i k
    simp [tubeBoundaryLine, coeReal]
  have h_rhs :
      (∫ x : Fin n → Fin 4 → ℝ, F.H n α (coeReal n x) * f x) =
      ∫ x : Fin n → Fin 4 → ℝ,
        F.H n α (tubeBoundaryLine n x (euclidTimeVec 1) 0) * f x := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [h_line0 x]
  rw [h_rhs, F.integral_H_line_mul_f n α f hv le_rfl, F.toWightmanFamily_apply n α f]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [integral_vladimirov_kernel_line_mul_f n f (F.p n α a) (euclidTimeVec 1) 0]
  simp

theorem forwardConeSpectrumCondition (F : ForwardConeSpectralMeasureFamily ι) :
    ForwardConeSpectrumCondition F.toWightmanFamily := by
  intro n α f ⟨U, _hU_open, hU_sub, hU_zero⟩
  rw [F.toWightmanFamily_apply]
  have h0 : (fun a : F.A n => F.ρ n α a * minkowskiFourier f (F.p n α a)) = fun _ => 0 := by
    ext a
    rw [hU_zero (F.p n α a) (hU_sub (F.mem_forwardCone n α a)), mul_zero]
  rw [h0, integral_zero]

theorem H_add_const (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    F.H n α (fun i => z i + a) = F.H n α z := by
  unfold H
  refine integral_congr_ae (Filter.Eventually.of_forall (fun b => ?_))
  dsimp only
  rw [vladimirov_kernel_add_const_of_forwardConeSpectralRegion n
    (F.mem_forwardCone n α b) z a]

theorem tubeTranslationInvariant (F : ForwardConeSpectralMeasureFamily ι) :
    TubeTranslationInvariant F.toTubeExtension := by
  intro n α z a _hz
  exact F.H_add_const n α z a

theorem wightman_translationInvariant (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    F.toWightmanFamily n α f' = F.toWightmanFamily n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant F.toTubeExtension
    F.tubeTranslationInvariant n α a f f' hf'

noncomputable def toSchwingerFamily (F : ForwardConeSpectralMeasureFamily ι) :
    SchwingerFamily ι :=
  schwingerFromTube F.toTubeExtension

@[simp]
theorem toSchwingerFamily_apply (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    F.toSchwingerFamily n α x = F.H n α (wickEmbedN n x) := rfl

theorem H_eq_of_schwinger_eq (F₁ F₂ : ForwardConeSpectralMeasureFamily ι)
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → F₁.toSchwingerFamily n α x = F₂.toSchwingerFamily n α x)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    F₁.H n α z = F₂.H n α z :=
  tubeExtension_eq_of_posOrdered_schwingerFromTube_eq F₁.toTubeExtension F₂.toTubeExtension
    h_eq n α z hz

theorem wightman_eq_of_schwinger_eq (F₁ F₂ : ForwardConeSpectralMeasureFamily ι)
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → F₁.toSchwingerFamily n α x = F₂.toSchwingerFamily n α x) :
    F₁.toWightmanFamily = F₂.toWightmanFamily :=
  wightman_eq_of_posOrdered_schwingerFromTube_eq F₁.toTubeExtension F₂.toTubeExtension h_eq

theorem analyticOn_H_spinorPhi (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (A : SL2C) (α : Fin n → ι) :
    AnalyticOn ℂ
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w))
      (forward_tube_n n) := by
  refine AnalyticOnNhd.analyticOn (fun w hw => ?_)
  have hw_lor : spinorPhi (A, sl2c_conj A) • w ∈ forward_tube_n n :=
    spinorPhi_real_preserves_forward_tube_n n A hw
  exact (F.analyticAt_H n α hw_lor).comp
    ((ForwardConeSpectralFamily.spinorPhiRealCLM n A).analyticAt w)

theorem tubeWeakLocality_of_posOrderedEuclidN (F : ForwardConeSpectralMeasureFamily ι) {η : ℂ}
    (h_euclid : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (wickEmbedN n (-(x ∘ Fin.rev))) =
        η ^ (n * (n - 1) / 2) * F.toSchwingerFamily n (α ∘ Fin.rev) x) :
    TubeWeakLocality η F.toTubeExtension := by
  intro n α z hz
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (analyticOn_tube_neg_rev F.toTubeExtension n α)
    (analyticOn_const.mul (F.analyticOn_H n (α ∘ Fin.rev)))
    (fun x hx => ?_) hz
  change F.H n α (-(wickEmbedN n x ∘ Fin.rev)) =
    η ^ (n * (n - 1) / 2) * F.toSchwingerFamily n (α ∘ Fin.rev) x
  rw [← ForwardConeSpectralFamily.wickEmbedN_neg_comp_rev n x]
  exact h_euclid n α x hx

theorem tubeCovariant_of_posOrderedEuclidN [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι)
    (R : HolomorphicLorentzRep ι)
    (h_euclid : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.toSchwingerFamily n β x) :
    TubeCovariant R F.toTubeExtension := by
  intro n A z hz _hAz α
  have h_rhs_analytic :
      AnalyticOn ℂ
        (fun w : Fin n → Fin 4 → ℂ =>
          ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β w)
        (forward_tube_n n) := by
    refine AnalyticOnNhd.analyticOn (fun w hw => ?_)
    refine analyticAt_finset_sum_normed Finset.univ (fun β _ => ?_)
    exact analyticAt_const.mul (F.analyticAt_H n β hw)
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (F.analyticOn_H_spinorPhi n A α)
    h_rhs_analytic
    (fun x hx => h_euclid n A α x hx) hz

theorem poincareCovariant_of_tubeCovariant [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι)
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    PoincareCovariant R F.toWightmanFamily :=
  poincareCovariant_of_tubeCovariant_general R F.toWightmanFamily F.toTubeExtension
    h_tcov F.tubeTranslationInvariant

theorem tubeCovariant_of_poincareCovariant [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι)
    (h_poinc : PoincareCovariant R F.toWightmanFamily) :
    TubeCovariant R F.toTubeExtension := by
  intro n A z₀ hz₀ _hAz₀ α
  have h_int_eq : ∀ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      (∫ x : Fin n → Fin 4 → ℝ,
        (F.H n α (coeReal n (lorentzEquiv n A x)) -
          ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x) = 0 := by
    intro f
    have h_lhs :
        (∫ x : Fin n → Fin 4 → ℝ,
          F.H n α (coeReal n (lorentzEquiv n A x)) * f x) =
        F.toWightmanFamily n α (schwartzLorentzCLM n A⁻¹ f) := by
      rw [F.toWightmanFamily_eq_integral_H_real]
      have h_mp := measurePreserving_lorentzEquiv_n n A
      have h_emb := (lorentzEquiv n A).toHomeomorph.measurableEmbedding
      rw [← h_mp.integral_comp h_emb
        (fun y : Fin n → Fin 4 → ℝ =>
          F.H n α (coeReal n y) * schwartzLorentzCLM n A⁻¹ f y)]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      congr 1
      exact (schwartzLorentz_rel n A f x).symm
    have h_rhs :
        (∫ x : Fin n → Fin 4 → ℝ,
          (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.toWightmanFamily n β f := by
      simp_rw [F.toWightmanFamily_eq_integral_H_real n _ f, ← integral_const_mul]
      rw [← integral_finsetSum Finset.univ (fun β _ =>
        (F.integrable_H_real_mul_f n β f).const_mul (∏ i, R.rep A (α i) (β i)))]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
    have h_int_lhs : Integrable
        (fun x : Fin n → Fin 4 → ℝ =>
          F.H n α (coeReal n (lorentzEquiv n A x)) * f x) volume := by
      let M : ℝ := ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)
      refine Integrable.mono' (f.integrable.norm.const_mul M)
        ((((F.continuous_H_real n α).comp (lorentzEquiv n A).continuous).mul
          f.continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun x => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (F.norm_H_le_of_closed_forward_tube n α
          (coeReal_mem_closed_forward_tube_n n (lorentzEquiv n A x)))
        (norm_nonneg (f x))
    have h_int_rhs : Integrable
        (fun x : Fin n → Fin 4 → ℝ =>
          (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x) volume := by
      have h_eq :
          (fun x : Fin n → Fin 4 → ℝ =>
            (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x) =
          fun x : Fin n → Fin 4 → ℝ =>
            ∑ β : Fin n → ι,
              (∏ i, R.rep A (α i) (β i)) * (F.H n β (coeReal n x) * f x) := by
        ext x
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun β _ => mul_assoc _ _ _)
      rw [h_eq]
      exact integrable_finsetSum Finset.univ (fun β _ =>
        (F.integrable_H_real_mul_f n β f).const_mul (∏ i, R.rep A (α i) (β i)))
    have h_sub :
        (fun x : Fin n → Fin 4 → ℝ =>
          (F.H n α (coeReal n (lorentzEquiv n A x)) -
            ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x) =
        fun x : Fin n → Fin 4 → ℝ =>
          F.H n α (coeReal n (lorentzEquiv n A x)) * f x -
            (∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x)) * f x := by
      ext x
      exact sub_mul _ _ _
    rw [h_sub, integral_sub h_int_lhs h_int_rhs, h_lhs, h_rhs,
      wightman_lorentz_cov R F.toWightmanFamily h_poinc n A f α, sub_self]
  have h_real_zero : ∀ x : Fin n → Fin 4 → ℝ,
      F.H n α (coeReal n (lorentzEquiv n A x)) -
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (coeReal n x) = 0 := by
    refine eq_zero_of_continuous_of_schwartz_integral_eq_zero n ?_ h_int_eq
    exact ((F.continuous_H_real n α).comp (lorentzEquiv n A).continuous).sub
      (continuous_finsetSum Finset.univ (fun β _ =>
        continuous_const.mul (F.continuous_H_real n β)))
  let x₀ : Fin n → Fin 4 → ℝ := fun i μ => (z₀ i μ).re
  let y₀ : Fin n → Fin 4 → ℝ := fun i μ => (z₀ i μ).im
  let γ : ℂ → (Fin n → Fin 4 → ℂ) :=
    fun w i μ => (x₀ i μ : ℂ) + w * (y₀ i μ : ℂ)
  have hγ_I : γ Complex.I = z₀ := by
    ext i μ
    dsimp [γ, x₀, y₀]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (z₀ i μ)
  have hγ_diff_im : ∀ (w : ℂ) (i : Fin n) (hi : i.val + 1 < n),
      diff_im n (γ w) i hi = w.im • diff_im n z₀ i hi := by
    intro w i hi
    ext μ
    simp [diff_im, diff_z, γ, x₀, y₀, Complex.add_im, Complex.mul_im, sub_eq_add_neg, mul_add]
  have hγ_uhp : ∀ w ∈ Analysis.upperHalfPlane, γ w ∈ forward_tube_n n := by
    intro w hw i hi
    have hw_pos : 0 < w.im := hw
    have hv := diff_im_mem_forward_cone n z₀ hz₀ i hi
    change diff_im n (γ w) i hi ∈ forward_light_cone
    rw [hγ_diff_im w i hi]
    dsimp [forward_light_cone] at hv ⊢
    rw [minkowskiInner_explicit] at hv ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    refine ⟨mul_pos hw_pos hv.1, ?_⟩
    have h_sq :
        w.im * diff_im n z₀ i hi 0 * (w.im * diff_im n z₀ i hi 0) -
          w.im * diff_im n z₀ i hi 1 * (w.im * diff_im n z₀ i hi 1) -
          w.im * diff_im n z₀ i hi 2 * (w.im * diff_im n z₀ i hi 2) -
          w.im * diff_im n z₀ i hi 3 * (w.im * diff_im n z₀ i hi 3) =
        w.im ^ 2 *
          (diff_im n z₀ i hi 0 * diff_im n z₀ i hi 0 -
            diff_im n z₀ i hi 1 * diff_im n z₀ i hi 1 -
            diff_im n z₀ i hi 2 * diff_im n z₀ i hi 2 -
            diff_im n z₀ i hi 3 * diff_im n z₀ i hi 3) := by ring
    rw [h_sq]
    exact mul_pos (sq_pos_of_pos hw_pos) hv.2
  have hγ_closed : ∀ w : ℂ, 0 ≤ w.im → γ w ∈ closed_forward_tube_n n := by
    intro w hw i hi
    rw [hγ_diff_im w i hi]
    exact smul_mem_closure_forward_light_cone
      (subset_closure (diff_im_mem_forward_cone n z₀ hz₀ i hi)) hw
  have hγ_lor_closed : ∀ w : ℂ, 0 ≤ w.im →
      spinorPhi (A, sl2c_conj A) • γ w ∈ closed_forward_tube_n n := by
    intro w hw
    rcases eq_or_lt_of_le hw with hw0 | hw_pos
    · have hw_re : γ w = coeReal n (fun i μ => x₀ i μ + w.re * y₀ i μ) := by
        ext i μ
        dsimp [γ, coeReal]
        apply Complex.ext <;> simp [← hw0]
      have h_coe_lor :
          spinorPhi (A, sl2c_conj A) • coeReal n (fun i μ => x₀ i μ + w.re * y₀ i μ) =
            coeReal n (lorentzEquiv n A (fun i μ => x₀ i μ + w.re * y₀ i μ)) := by
        ext i μ
        exact (congrFun (lorentzOfSL2C_mulVec_coe A _) μ).symm
      rw [hw_re, h_coe_lor]
      exact coeReal_mem_closed_forward_tube_n n _
    · exact forward_tube_n_subset_closed_forward_tube_n n
        (spinorPhi_real_preserves_forward_tube_n n A (hγ_uhp w hw_pos))
  have hγ_diff : Differentiable ℂ γ := by
    refine differentiable_pi.mpr (fun i => differentiable_pi.mpr (fun μ => ?_))
    exact (differentiable_const (x₀ i μ : ℂ)).add
      (differentiable_id.mul (differentiable_const (y₀ i μ : ℂ)))
  let g : ℂ → ℂ := fun w =>
    F.H n α (spinorPhi (A, sl2c_conj A) • γ w) -
      ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (γ w)
  have hg_cont : ContinuousOn g {w : ℂ | 0 ≤ w.im} := by
    have h1 : ContinuousOn (fun w : ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • γ w))
        {w : ℂ | 0 ≤ w.im} :=
      (F.continuousOn_H_closed_forward_tube n α).comp
        (((ForwardConeSpectralFamily.spinorPhiRealCLM n A).continuous.comp
          hγ_diff.continuous).continuousOn)
        hγ_lor_closed
    have h2 : ContinuousOn
        (fun w : ℂ => ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (γ w))
        {w : ℂ | 0 ≤ w.im} :=
      continuousOn_finsetSum Finset.univ (fun β _ =>
        continuousOn_const.mul
          ((F.continuousOn_H_closed_forward_tube n β).comp hγ_diff.continuous.continuousOn
            hγ_closed))
    exact h1.sub h2
  have hg_ana : AnalyticOn ℂ g Analysis.upperHalfPlane := by
    have h_open_uhp : IsOpen Analysis.upperHalfPlane :=
      isOpen_lt continuous_const Complex.continuous_im
    refine DifferentiableOn.analyticOn ?_ h_open_uhp
    have h1 : DifferentiableOn ℂ
        (fun w : ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • γ w))
        Analysis.upperHalfPlane :=
      (F.analyticOn_H_spinorPhi n A α).differentiableOn.comp
        hγ_diff.differentiableOn hγ_uhp
    have h2 : DifferentiableOn ℂ
        (fun w : ℂ => ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β (γ w))
        Analysis.upperHalfPlane := by
      refine DifferentiableOn.fun_sum (fun β _ => ?_)
      exact ((F.analyticOn_H n β).differentiableOn.comp
        hγ_diff.differentiableOn hγ_uhp).const_mul (∏ i, R.rep A (α i) (β i))
    exact h1.sub h2
  have hg_real : ∀ t : ℝ, g (t : ℂ) = 0 := by
    intro t
    dsimp [g]
    have hγ_t : γ (t : ℂ) = coeReal n (fun i μ => x₀ i μ + t * y₀ i μ) := by
      ext i μ
      dsimp [γ, coeReal]
      push_cast
      rfl
    have h_coe_lor :
        spinorPhi (A, sl2c_conj A) • coeReal n (fun i μ => x₀ i μ + t * y₀ i μ) =
          coeReal n (lorentzEquiv n A (fun i μ => x₀ i μ + t * y₀ i μ)) := by
      ext i μ
      exact (congrFun (lorentzOfSL2C_mulVec_coe A _) μ).symm
    rw [hγ_t, h_coe_lor]
    exact h_real_zero (fun i μ => x₀ i μ + t * y₀ i μ)
  have hg_I : g Complex.I = 0 :=
    eq_zero_on_upperHalfPlane_of_real_zero hg_cont hg_ana hg_real Complex.I (by simp)
  dsimp [g] at hg_I
  rw [hγ_I] at hg_I
  exact sub_eq_zero.mp hg_I

theorem tubeCovariant_iff_poincareCovariant [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι) :
    TubeCovariant R F.toTubeExtension ↔ PoincareCovariant R F.toWightmanFamily :=
  ⟨F.poincareCovariant_of_tubeCovariant R, F.tubeCovariant_of_poincareCovariant R⟩

theorem H_real_eq_spinor_H_ext_of_mem_extended_tube [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ}
    (hx : coeReal n x ∈ extended_tube_n n) :
    F.H n α (coeReal n x) =
      spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (coeReal n x) := by
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  let line : ℝ → (Fin n → Fin 4 → ℂ) := fun t => tubeBoundaryLine n x (euclidTimeVec 1) t
  have hline_cont : Continuous line := by
    refine continuous_pi (fun i => continuous_pi (fun k => ?_))
    dsimp [line, tubeBoundaryLine]
    fun_prop
  have hline0 : line 0 = coeReal n x := by
    ext i k
    simp [line, tubeBoundaryLine, coeReal]
  have h_lim_H : Tendsto (fun t : ℝ => F.H n α (line t))
      (𝓝[>] (0 : ℝ)) (𝓝 (F.H n α (coeReal n x))) := by
    have h_within : ContinuousWithinAt (fun t : ℝ => F.H n α (line t))
        (Set.Ici (0 : ℝ)) 0 :=
      ((F.continuousOn_H_closed_forward_tube n α).comp hline_cont.continuousOn
        (fun t ht => tubeBoundaryLine_mem_closed_forward_tube_n n x hv ht)) 0
        Set.self_mem_Ici
    rw [← hline0]
    exact h_within.tendsto.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have h_lim_ext : Tendsto
      (fun t : ℝ => spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (line t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (coeReal n x))) := by
    have h_ana := spinor_H_ext_analyticOnNhd R F.toWightmanFamily F.toTubeExtension h_tcov n α
    have h_at : ContinuousAt
        (spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α) (line 0) := by
      rw [hline0]
      exact h_ana.continuousOn.continuousAt ((extended_tube_is_open n).mem_nhds hx)
    have h_comp : ContinuousAt
        (fun t : ℝ => spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (line t)) 0 :=
      ContinuousAt.comp h_at hline_cont.continuousAt
    have h_tend : Tendsto
        (fun t : ℝ => spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (line t))
        (𝓝[>] (0 : ℝ))
        (𝓝 (spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (line 0))) :=
      h_comp.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hline0] at h_tend
  have h_ev :
      (fun t : ℝ => F.H n α (line t)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (line t)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (spinor_H_ext_eq_on_forward_tube R F.toWightmanFamily F.toTubeExtension h_tcov n α
      (tubeBoundaryLine_mem_forward_tube n x (euclidTimeVec 1) hv ht)).symm
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_lim_H (h_lim_ext.congr' h_ev.symm)

theorem H_real_eq_spinor_H_ext_of_mem_jost [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (n : ℕ) (α : Fin n → ι) {x : Fin n → Fin 4 → ℝ} (hx : x ∈ jost_points_n n) :
    F.H n α (coeReal n x) =
      spinor_H_ext R F.toWightmanFamily F.toTubeExtension n α (coeReal n x) :=
  F.H_real_eq_spinor_H_ext_of_mem_extended_tube R h_tcov n α
    (coeReal_mem_extended_tube_of_mem_jost_points n hx)

theorem weakLocality_of_tubePCT [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (hpct : TubePCT η R F.toTubeExtension) :
    WeakLocality η F.toWightmanFamily := by
  have hexloc : ExtendedTubeWeakLocality η
      (spinor_H_ext R F.toWightmanFamily F.toTubeExtension) :=
    (tubePCT_iff_extendedTubeWeakLocality R F.toWightmanFamily F.toTubeExtension h_tcov).mp hpct
  intro n α f f' hf_jost hf'
  rw [F.toWightmanFamily_eq_integral_H_real n α f,
    F.toWightmanFamily_eq_integral_H_real n (α ∘ Fin.rev) f',
    ← integral_const_mul,
    ← integral_comp_rev n (fun y : Fin n → Fin 4 → ℝ =>
      η ^ (n * (n - 1) / 2) * (F.H n (α ∘ Fin.rev) (coeReal n y) * f' y))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  dsimp only
  by_cases hfx : f x = 0
  · rw [hf' x, hfx, mul_zero, mul_zero, mul_zero]
  · have hx_ext : coeReal n x ∈ extended_tube_n n :=
      coeReal_mem_extended_tube_of_mem_jost_points n
        (hf_jost (subset_tsupport _ (Function.mem_support.mpr hfx)))
    have h_coe_rev : coeReal n (fun i => x (Fin.rev i)) = coeReal n x ∘ Fin.rev := rfl
    have hx_rev_ext : coeReal n (fun i => x (Fin.rev i)) ∈ extended_tube_n n := by
      rw [h_coe_rev]
      exact rev_mem_extended_tube_n_of_mem n hx_ext
    rw [F.H_real_eq_spinor_H_ext_of_mem_extended_tube R h_tcov n α hx_ext,
      F.H_real_eq_spinor_H_ext_of_mem_extended_tube R h_tcov n (α ∘ Fin.rev) hx_rev_ext,
      h_coe_rev, hexloc n α (coeReal n x) hx_ext, hf' x, mul_assoc]

theorem tubePCT_of_weakLocality_self [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (hloc : WeakLocality η F.toWightmanFamily) :
    TubePCT η R F.toTubeExtension :=
  tubePCT_of_weakLocality R F.toWightmanFamily F.toTubeExtension h_tcov hloc

theorem tubePCT_iff_weakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    TubePCT η R F.toTubeExtension ↔ WeakLocality η F.toWightmanFamily :=
  ⟨F.weakLocality_of_tubePCT R h_tcov, F.tubePCT_of_weakLocality_self R h_tcov⟩

theorem wightman_pct_iff_weakLocality [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι) {η : ℂ}
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    WightmanPCT η R F.toWightmanFamily ↔ WeakLocality η F.toWightmanFamily :=
  (tubePCT_iff_wightmanPCT_general R F.toWightmanFamily F.toTubeExtension h_tcov
    (fun n α z a _hz => F.H_add_const n α z a)).symm.trans
    (F.tubePCT_iff_weakLocality R h_tcov)

theorem toWightmanFamily_borchersProduct_apply (F : ForwardConeSpectralMeasureFamily ι)
    (j k : ℕ) (γ : Fin (j + k) → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      G x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i))) :
    F.toWightmanFamily (j + k) γ G =
      ∫ a : F.A (j + k),
        F.ρ (j + k) γ a *
          (star (minkowskiFourier f
            (fun i => -F.p (j + k) γ a (Fin.castAdd k (Fin.rev i)))) *
            minkowskiFourier g
              (fun i => F.p (j + k) γ a (Fin.natAdd j i))) ∂(F.μ (j + k)) := by
  rw [F.toWightmanFamily_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [minkowskiFourier_borchersProduct_eq j k f g G hG (F.p (j + k) γ a)]

theorem positivity_of_hilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → H)
    (h_inner : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ),
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        (∫ a : F.A (j + k),
          F.ρ (j + k) (Fin.append (β ∘ Fin.rev) α') a *
            (star (minkowskiFourier f
              (fun i => -F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                (Fin.castAdd k (Fin.rev i)))) *
              minkowskiFourier g
                (fun i => F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                  (Fin.natAdd j i))) ∂(F.μ (j + k)))) =
        ⟪Φ j α f, Φ k α' g⟫_ℂ) :
    Positivity S F.toWightmanFamily := by
  intro N F_test G hG
  have h_sum_eq :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            F.toWightmanFamily (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
        (‖∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)‖ ^ 2 : ℂ) := by
    have h_ip :
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
            (∏ i : Fin j, S.C (α i) (β i)) *
              F.toWightmanFamily (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
          ⟪∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α),
            ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι, Φ k α' (F_test k α')⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun α' _ => ?_)
      rw [← h_inner j k α α' (F_test j α) (F_test k α')]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [F.toWightmanFamily_borchersProduct_apply j k (Fin.append (β ∘ Fin.rev) α')
        (F_test j α) (F_test k α') (G j k α α') (hG j k α α')]
    exact h_ip.trans
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)))
  rw [h_sum_eq]
  have h_nonneg :
      0 ≤ ‖∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)‖ ^ 2 :=
    sq_nonneg _
  exact_mod_cast h_nonneg

theorem positivity_of_osHilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι)
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → OSHilbert D)
    (h_inner : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ),
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        (∫ a : F.A (j + k),
          F.ρ (j + k) (Fin.append (β ∘ Fin.rev) α') a *
            (star (minkowskiFourier f
              (fun i => -F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                (Fin.castAdd k (Fin.rev i)))) *
              minkowskiFourier g
                (fun i => F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                  (Fin.natAdd j i))) ∂(F.μ (j + k)))) =
        ⟪Φ j α f, Φ k α' g⟫_ℂ) :
    Positivity S F.toWightmanFamily :=
  F.positivity_of_hilbertWavepacket S Φ h_inner

def toForwardConeOSEuclideanTubeBridge [Fintype ι] [DecidableEq ι]
    (F : ForwardConeSpectralMeasureFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 where
  W := F.toWightmanFamily
  E := F.toTubeExtension
  schwinger_eq := h_schw
  tube_covariant := h_tcov
  tube_pct := h_tpct
  spectrum := F.forwardConeSpectrumCondition
  poincare := h_poinc
  weakLocality := h_loc
  positivity := h_pos

end ForwardConeSpectralMeasureFamily

namespace ForwardConeSpectralFamily

variable {ι : Type*}

noncomputable def toForwardConeSpectralMeasureFamily
    (F : ForwardConeSpectralFamily ι) :
    ForwardConeSpectralMeasureFamily ι where
  A n := Fin (F.m n)
  instMeas _ := inferInstance
  μ _ := Measure.count
  instSFinite _ := inferInstance
  ρ := F.c
  integrable_ρ _ _ := Integrable.of_finite
  p := F.p
  measurable_p _ _ := measurable_of_finite _
  mem_forwardCone := F.mem_forwardCone

@[simp]
theorem toForwardConeSpectralMeasureFamily_H (F : ForwardConeSpectralFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    F.toForwardConeSpectralMeasureFamily.H n α z = F.H n α z :=
  integral_fintype_count (fun k : Fin (F.m n) => F.c n α k * vladimirov_kernel n z (F.p n α k))

@[simp]
theorem toForwardConeSpectralMeasureFamily_toWightmanFamily
    (F : ForwardConeSpectralFamily ι) :
    F.toForwardConeSpectralMeasureFamily.toWightmanFamily = F.toWightmanFamily := by
  ext n α f
  rw [F.toForwardConeSpectralMeasureFamily.toWightmanFamily_apply, F.toWightmanFamily_apply]
  exact integral_fintype_count
    (fun k : Fin (F.m n) => F.c n α k * minkowskiFourier f (F.p n α k))

end ForwardConeSpectralFamily

structure OSContinuousSpectralData {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  E : Ω → ℝ
  measurable_E : Measurable E
  energy_nonneg : ∀ a : Ω, 0 ≤ E a
  ℰ : OSHolomorphicSemigroup D hcontr
  wave : OSHilbert D → Ω → ℂ
  aestronglyMeasurable_wave : ∀ x : OSHilbert D, AEStronglyMeasurable (wave x) μ
  integrable_norm_sq : ∀ x : OSHilbert D, Integrable (fun a : Ω => ‖wave x a‖ ^ 2) μ
  norm_sq_eq_integral : ∀ x : OSHilbert D, ‖x‖ ^ 2 = ∫ a : Ω, ‖wave x a‖ ^ 2 ∂μ
  semigroup_inner_eq : ∀ (z : ℂ) (hz : z ∈ rightHalfPlane) (x y : OSHilbert D),
    ⟪x, ℰ.Z z hz y⟫_ℂ =
      ∫ a : Ω, laplaceExp (E a) z * (star (wave x a) * wave y a) ∂μ

namespace OSContinuousSpectralData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
  {Ω : Type*} [MeasurableSpace Ω]

theorem norm_star_wave_mul_le_half_add_norm_sq
    (M : OSContinuousSpectralData D hcontr Ω) (a : Ω) (x y : OSHilbert D) :
    ‖star (M.wave x a) * M.wave y a‖ ≤ (‖M.wave x a‖ ^ 2 + ‖M.wave y a‖ ^ 2) / 2 := by
  rw [norm_mul, norm_star]
  have hsq : 0 ≤ (‖M.wave x a‖ - ‖M.wave y a‖) ^ 2 := sq_nonneg _
  linarith

theorem integrable_half_add_norm_sq
    (M : OSContinuousSpectralData D hcontr Ω) (x y : OSHilbert D) :
    Integrable (fun a : Ω => (‖M.wave x a‖ ^ 2 + ‖M.wave y a‖ ^ 2) / 2) M.μ :=
  ((M.integrable_norm_sq x).add (M.integrable_norm_sq y)).div_const 2

theorem aestronglyMeasurable_star_wave_mul
    (M : OSContinuousSpectralData D hcontr Ω) (x y : OSHilbert D) :
    AEStronglyMeasurable (fun a : Ω => star (M.wave x a) * M.wave y a) M.μ :=
  (M.aestronglyMeasurable_wave x).star.mul (M.aestronglyMeasurable_wave y)

theorem integrable_star_wave_mul
    (M : OSContinuousSpectralData D hcontr Ω) (x y : OSHilbert D) :
    Integrable (fun a : Ω => star (M.wave x a) * M.wave y a) M.μ :=
  (M.integrable_half_add_norm_sq x y).mono' (M.aestronglyMeasurable_star_wave_mul x y)
    (Filter.Eventually.of_forall (fun a => M.norm_star_wave_mul_le_half_add_norm_sq a x y))

theorem norm_laplaceExp_mul_wave_le_half_add_norm_sq
    (M : OSContinuousSpectralData D hcontr Ω)
    {z : ℂ} (hz : z ∈ rightHalfPlane) (a : Ω) (x y : OSHilbert D) :
    ‖laplaceExp (M.E a) z * (star (M.wave x a) * M.wave y a)‖ ≤
      (‖M.wave x a‖ ^ 2 + ‖M.wave y a‖ ^ 2) / 2 := by
  rw [norm_mul]
  have h_exp : ‖laplaceExp (M.E a) z‖ ≤ 1 :=
    norm_laplaceExp_le_one (M.energy_nonneg a) hz
  have h_in := M.norm_star_wave_mul_le_half_add_norm_sq a x y
  have h_le : ‖laplaceExp (M.E a) z‖ * ‖star (M.wave x a) * M.wave y a‖ ≤
      1 * ‖star (M.wave x a) * M.wave y a‖ :=
    mul_le_mul_of_nonneg_right h_exp (norm_nonneg _)
  linarith

end OSContinuousSpectralData

structure TemperedForwardConeSpectralMeasureFamily (ι : Type*) where
  A : ℕ → Type
  instMeas : ∀ n : ℕ, MeasurableSpace (A n)
  μ : ∀ n : ℕ, @MeasureTheory.Measure (A n) (instMeas n)
  instSFinite : ∀ n : ℕ, @MeasureTheory.SFinite (A n) (instMeas n) (μ n)
  ρ : ∀ n : ℕ, (Fin n → ι) → A n → ℂ
  p : ∀ n : ℕ, (Fin n → ι) → A n → Fin n → Fin 4 → ℝ
  measurable_p : ∀ (n : ℕ) (α : Fin n → ι),
    @Measurable (A n) (Fin n → Fin 4 → ℝ) (instMeas n) _ (p n α)
  mem_forwardCone : ∀ (n : ℕ) (α : Fin n → ι) (a : A n),
    p n α a ∈ forwardConeSpectralRegion n
  integrable_ρ_mul_schwartz : ∀ (n : ℕ) (α : Fin n → ι)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ),
    @MeasureTheory.Integrable _ _ _ _ (instMeas n)
      (fun a : A n => ρ n α a * g (momentumToEuclidCLMN n (p n α a))) (μ n)
  schwartz_seminorm_bound : ∀ (n : ℕ) (α : Fin n → ι),
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ g : SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ,
        ‖∫ a : A n, ρ n α a * g (momentumToEuclidCLMN n (p n α a)) ∂(μ n)‖ ≤
          C * (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) g)
  analyticOn_H_raw : ∀ (n : ℕ) (α : Fin n → ι),
    AnalyticOn ℂ
      (fun z : Fin n → Fin 4 → ℂ =>
        ∫ a : A n, ρ n α a * vladimirov_kernel n z (p n α a) ∂(μ n))
      (forward_tube_n n)
  tendsto_boundary : ∀ (n : ℕ) (α : Fin n → ι)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) {v : Fin 4 → ℝ},
    v ∈ forward_light_cone →
    Tendsto
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        (∫ a : A n, ρ n α a * vladimirov_kernel n (tubeBoundaryLine n x v t) (p n α a) ∂(μ n)) *
          f x)
      (𝓝[>] 0)
      (𝓝 (∫ a : A n, ρ n α a * minkowskiFourier f (p n α a) ∂(μ n)))

attribute [instance] TemperedForwardConeSpectralMeasureFamily.instMeas
attribute [instance] TemperedForwardConeSpectralMeasureFamily.instSFinite

namespace TemperedForwardConeSpectralMeasureFamily

variable {ι : Type*}

noncomputable def euclidSchwartzCLM (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace
    (fun g => ∫ a : F.A n, F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a)) ∂(F.μ n))
    (fun g₁ g₂ => by
      have h_add :
          (fun a : F.A n =>
            F.ρ n α a * (g₁ + g₂) (momentumToEuclidCLMN n (F.p n α a))) =
          fun a : F.A n =>
            F.ρ n α a * g₁ (momentumToEuclidCLMN n (F.p n α a)) +
              F.ρ n α a * g₂ (momentumToEuclidCLMN n (F.p n α a)) := by
        ext a
        simp [mul_add]
      rw [h_add]
      exact integral_add (F.integrable_ρ_mul_schwartz n α g₁)
        (F.integrable_ρ_mul_schwartz n α g₂))
    (fun c g => by
      have h_smul :
          (fun a : F.A n =>
            F.ρ n α a * (c • g) (momentumToEuclidCLMN n (F.p n α a))) =
          fun a : F.A n =>
            c * (F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a))) := by
        ext a
        simp [smul_eq_mul, mul_left_comm]
      rw [h_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul])
    (F.schwartz_seminorm_bound n α)

noncomputable def toWightmanFamily (F : TemperedForwardConeSpectralMeasureFamily ι) :
    WightmanFamily ι :=
  fun n α =>
    PointwiseConvergenceCLM.precomp ℂ (minkowskiFourierSchwartzCLM n)
      (ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (F.euclidSchwartzCLM n α))

@[simp]
theorem toWightmanFamily_apply (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    F.toWightmanFamily n α f =
      ∫ a : F.A n, F.ρ n α a * minkowskiFourier f (F.p n α a) ∂(F.μ n) := by
  change ∫ a : F.A n, F.ρ n α a *
    (minkowskiFourierSchwartzCLM n f) (momentumToEuclidCLMN n (F.p n α a)) ∂(F.μ n) = _
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [← minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f (F.p n α a)]

theorem integrable_ρ_mul_minkowskiFourier (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ) :
    Integrable (fun a : F.A n => F.ρ n α a * minkowskiFourier f (F.p n α a)) (F.μ n) := by
  have h_eq : (fun a : F.A n => F.ρ n α a * minkowskiFourier f (F.p n α a)) =
      fun a : F.A n => F.ρ n α a *
        (minkowskiFourierSchwartzCLM n f) (momentumToEuclidCLMN n (F.p n α a)) := by
    ext a
    rw [minkowskiFourier_eq_minkowskiFourierSchwartzCLM n f (F.p n α a)]
  rw [h_eq]
  exact F.integrable_ρ_mul_schwartz n α (minkowskiFourierSchwartzCLM n f)

noncomputable def H (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  ∫ a : F.A n, F.ρ n α a * vladimirov_kernel n z (F.p n α a) ∂(F.μ n)

theorem analyticOn_H (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOn ℂ (F.H n α) (forward_tube_n n) :=
  F.analyticOn_H_raw n α

theorem analyticAt_H (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) {z₀ : Fin n → Fin 4 → ℂ} (hz₀ : z₀ ∈ forward_tube_n n) :
    AnalyticAt ℂ (F.H n α) z₀ :=
  (F.analyticOn_H n α).analyticAt ((forward_tube_n_isOpen n).mem_nhds hz₀)

theorem tendsto_integral_H_line_mul_f (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) :
    Tendsto (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        F.H n α (tubeBoundaryLine n x v t) * f x)
      (𝓝[>] 0)
      (𝓝 (F.toWightmanFamily n α f)) := by
  rw [F.toWightmanFamily_apply]
  exact F.tendsto_boundary n α f hv

noncomputable def toTubeExtension (F : TemperedForwardConeSpectralMeasureFamily ι) :
    TubeExtension F.toWightmanFamily where
  H := F.H
  analytic n α := F.analyticOn_H n α
  boundary n α f _v hv := F.tendsto_integral_H_line_mul_f n α f hv

@[simp]
theorem toTubeExtension_H (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    F.toTubeExtension.H n α z = F.H n α z := rfl

theorem forwardConeSpectrumCondition (F : TemperedForwardConeSpectralMeasureFamily ι) :
    ForwardConeSpectrumCondition F.toWightmanFamily := by
  intro n α f ⟨U, _hU_open, hU_sub, hU_zero⟩
  rw [F.toWightmanFamily_apply]
  have h0 : (fun a : F.A n => F.ρ n α a * minkowskiFourier f (F.p n α a)) = fun _ => 0 := by
    ext a
    rw [hU_zero (F.p n α a) (hU_sub (F.mem_forwardCone n α a)), mul_zero]
  rw [h0, integral_zero]

theorem H_add_const (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    F.H n α (fun i => z i + a) = F.H n α z := by
  unfold H
  refine integral_congr_ae (Filter.Eventually.of_forall (fun b => ?_))
  dsimp only
  rw [vladimirov_kernel_add_const_of_forwardConeSpectralRegion n
    (F.mem_forwardCone n α b) z a]

theorem tubeTranslationInvariant (F : TemperedForwardConeSpectralMeasureFamily ι) :
    TubeTranslationInvariant F.toTubeExtension := by
  intro n α z a _hz
  exact F.H_add_const n α z a

theorem wightman_translationInvariant (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    F.toWightmanFamily n α f' = F.toWightmanFamily n α f :=
  wightman_translationInvariant_of_tubeTranslationInvariant F.toTubeExtension
    F.tubeTranslationInvariant n α a f f' hf'

noncomputable def toSchwingerFamily (F : TemperedForwardConeSpectralMeasureFamily ι) :
    SchwingerFamily ι :=
  schwingerFromTube F.toTubeExtension

@[simp]
theorem toSchwingerFamily_apply (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    F.toSchwingerFamily n α x = F.H n α (wickEmbedN n x) := rfl

theorem H_eq_of_schwinger_eq (F₁ F₂ : TemperedForwardConeSpectralMeasureFamily ι)
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → F₁.toSchwingerFamily n α x = F₂.toSchwingerFamily n α x)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    F₁.H n α z = F₂.H n α z :=
  tubeExtension_eq_of_posOrdered_schwingerFromTube_eq F₁.toTubeExtension F₂.toTubeExtension
    h_eq n α z hz

theorem wightman_eq_of_schwinger_eq (F₁ F₂ : TemperedForwardConeSpectralMeasureFamily ι)
    (h_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n → F₁.toSchwingerFamily n α x = F₂.toSchwingerFamily n α x) :
    F₁.toWightmanFamily = F₂.toWightmanFamily :=
  wightman_eq_of_posOrdered_schwingerFromTube_eq F₁.toTubeExtension F₂.toTubeExtension h_eq

theorem analyticOn_H_spinorPhi (F : TemperedForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (A : SL2C) (α : Fin n → ι) :
    AnalyticOn ℂ
      (fun w : Fin n → Fin 4 → ℂ => F.H n α (spinorPhi (A, sl2c_conj A) • w))
      (forward_tube_n n) := by
  refine AnalyticOnNhd.analyticOn (fun w hw => ?_)
  have hw_lor : spinorPhi (A, sl2c_conj A) • w ∈ forward_tube_n n :=
    spinorPhi_real_preserves_forward_tube_n n A hw
  exact (F.analyticAt_H n α hw_lor).comp
    ((ForwardConeSpectralFamily.spinorPhiRealCLM n A).analyticAt w)

theorem tubeCovariant_of_posOrderedEuclidN [Fintype ι] [DecidableEq ι]
    (F : TemperedForwardConeSpectralMeasureFamily ι)
    (R : HolomorphicLorentzRep ι)
    (h_euclid : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.toSchwingerFamily n β x) :
    TubeCovariant R F.toTubeExtension := by
  intro n A z hz _hAz α
  have h_rhs_analytic :
      AnalyticOn ℂ
        (fun w : Fin n → Fin 4 → ℂ =>
          ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F.H n β w)
        (forward_tube_n n) := by
    refine AnalyticOnNhd.analyticOn (fun w hw => ?_)
    refine analyticAt_finset_sum_normed Finset.univ (fun β _ => ?_)
    exact analyticAt_const.mul (F.analyticAt_H n β hw)
  refine analyticOn_forward_tube_eq_of_posOrderedEuclidN_eq n
    (F.analyticOn_H_spinorPhi n A α)
    h_rhs_analytic
    (fun x hx => h_euclid n A α x hx) hz

theorem poincareCovariant_of_tubeCovariant [Fintype ι] [DecidableEq ι]
    (F : TemperedForwardConeSpectralMeasureFamily ι) (R : HolomorphicLorentzRep ι)
    (h_tcov : TubeCovariant R F.toTubeExtension) :
    PoincareCovariant R F.toWightmanFamily :=
  poincareCovariant_of_tubeCovariant_general R F.toWightmanFamily F.toTubeExtension
    h_tcov F.tubeTranslationInvariant

theorem toWightmanFamily_borchersProduct_apply (F : TemperedForwardConeSpectralMeasureFamily ι)
    (j k : ℕ) (γ : Fin (j + k) → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      G x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun i => x (Fin.natAdd j i))) :
    F.toWightmanFamily (j + k) γ G =
      ∫ a : F.A (j + k),
        F.ρ (j + k) γ a *
          (star (minkowskiFourier f
            (fun i => -F.p (j + k) γ a (Fin.castAdd k (Fin.rev i)))) *
            minkowskiFourier g
              (fun i => F.p (j + k) γ a (Fin.natAdd j i))) ∂(F.μ (j + k)) := by
  rw [F.toWightmanFamily_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp only
  rw [minkowskiFourier_borchersProduct_eq j k f g G hG (F.p (j + k) γ a)]

theorem positivity_of_hilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : TemperedForwardConeSpectralMeasureFamily ι)
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {H_sp : Type*} [NormedAddCommGroup H_sp] [InnerProductSpace ℂ H_sp]
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → H_sp)
    (h_inner : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ),
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        (∫ a : F.A (j + k),
          F.ρ (j + k) (Fin.append (β ∘ Fin.rev) α') a *
            (star (minkowskiFourier f
              (fun i => -F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                (Fin.castAdd k (Fin.rev i)))) *
              minkowskiFourier g
                (fun i => F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                  (Fin.natAdd j i))) ∂(F.μ (j + k)))) =
        ⟪Φ j α f, Φ k α' g⟫_ℂ) :
    Positivity S F.toWightmanFamily := by
  intro N F_test G hG
  have h_sum_eq :
      (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
          (∏ i : Fin j, S.C (α i) (β i)) *
            F.toWightmanFamily (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
        (‖∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)‖ ^ 2 : ℂ) := by
    have h_ip :
        (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
            (∏ i : Fin j, S.C (α i) (β i)) *
              F.toWightmanFamily (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
          ⟪∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α),
            ∑ k ∈ Finset.range (N + 1), ∑ α' : Fin k → ι, Φ k α' (F_test k α')⟫_ℂ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [sum_inner]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [inner_sum]
      refine Finset.sum_congr rfl (fun α' _ => ?_)
      rw [← h_inner j k α α' (F_test j α) (F_test k α')]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [F.toWightmanFamily_borchersProduct_apply j k (Fin.append (β ∘ Fin.rev) α')
        (F_test j α) (F_test k α') (G j k α α') (hG j k α α')]
    exact h_ip.trans
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)))
  rw [h_sum_eq]
  have h_nonneg :
      0 ≤ ‖∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι, Φ j α (F_test j α)‖ ^ 2 :=
    sq_nonneg _
  exact_mod_cast h_nonneg

theorem positivity_of_osHilbertWavepacket [Fintype ι] [DecidableEq ι]
    (F : TemperedForwardConeSpectralMeasureFamily ι)
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    (Φ : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ → OSHilbert D)
    (h_inner : ∀ (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
      (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ),
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        (∫ a : F.A (j + k),
          F.ρ (j + k) (Fin.append (β ∘ Fin.rev) α') a *
            (star (minkowskiFourier f
              (fun i => -F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                (Fin.castAdd k (Fin.rev i)))) *
              minkowskiFourier g
                (fun i => F.p (j + k) (Fin.append (β ∘ Fin.rev) α') a
                  (Fin.natAdd j i))) ∂(F.μ (j + k)))) =
        ⟪Φ j α f, Φ k α' g⟫_ℂ) :
    Positivity S F.toWightmanFamily :=
  F.positivity_of_hilbertWavepacket S Φ h_inner

def toForwardConeOSEuclideanTubeBridge [Fintype ι] [DecidableEq ι]
    (F : TemperedForwardConeSpectralMeasureFamily ι)
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_tcov : TubeCovariant R F.toTubeExtension)
    (h_tpct : TubePCT η R F.toTubeExtension)
    (h_poinc : PoincareCovariant R F.toWightmanFamily)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 where
  W := F.toWightmanFamily
  E := F.toTubeExtension
  schwinger_eq := h_schw
  tube_covariant := h_tcov
  tube_pct := h_tpct
  spectrum := F.forwardConeSpectrumCondition
  poincare := h_poinc
  weakLocality := h_loc
  positivity := h_pos

end TemperedForwardConeSpectralMeasureFamily

namespace ForwardConeSpectralMeasureFamily

variable {ι : Type*}

noncomputable def toTempered (F : ForwardConeSpectralMeasureFamily ι) :
    TemperedForwardConeSpectralMeasureFamily ι where
  A := F.A
  instMeas := F.instMeas
  μ := F.μ
  instSFinite := F.instSFinite
  ρ := F.ρ
  p := F.p
  measurable_p := F.measurable_p
  mem_forwardCone := F.mem_forwardCone
  integrable_ρ_mul_schwartz := F.integrable_ρ_mul_schwartz
  schwartz_seminorm_bound n α := by
    refine ⟨{(0, 0)}, ∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n),
      integral_nonneg (fun _ => norm_nonneg _), fun g => ?_⟩
    let S0 : ℝ := ({(0, 0)} : Finset (ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) g
    have hS0 : SchwartzMap.seminorm ℂ 0 0 g ≤ S0 :=
      Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ)
          (Finset.mem_singleton_self (0, 0))) g
    calc ‖∫ a : F.A n, F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a)) ∂(F.μ n)‖
        ≤ ∫ a : F.A n, ‖F.ρ n α a * g (momentumToEuclidCLMN n (F.p n α a))‖ ∂(F.μ n) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ a : F.A n, ‖F.ρ n α a‖ * S0 ∂(F.μ n) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
            ((F.integrable_ρ n α).norm.mul_const S0)
            (Filter.Eventually.of_forall (fun a => ?_))
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            ((SchwartzMap.norm_le_seminorm ℂ g
              (momentumToEuclidCLMN n (F.p n α a))).trans hS0)
            (norm_nonneg (F.ρ n α a))
      _ = (∫ a : F.A n, ‖F.ρ n α a‖ ∂(F.μ n)) * S0 := integral_mul_const S0 _
  analyticOn_H_raw := F.analyticOn_H
  tendsto_boundary n α f _v hv := by
    rw [← F.toWightmanFamily_apply n α f]
    exact F.tendsto_integral_H_line_mul_f n α f hv

@[simp]
theorem toTempered_H (F : ForwardConeSpectralMeasureFamily ι)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) :
    F.toTempered.H n α z = F.H n α z := rfl

@[simp]
theorem toTempered_toWightmanFamily (F : ForwardConeSpectralMeasureFamily ι) :
    F.toTempered.toWightmanFamily = F.toWightmanFamily := by
  ext n α f
  rw [F.toTempered.toWightmanFamily_apply, F.toWightmanFamily_apply]
  rfl

end ForwardConeSpectralMeasureFamily

structure OSMeasureReconstructionData {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) where
  Ω_spec : Type
  instMeasSpec : MeasurableSpace Ω_spec
  spec : @OSContinuousSpectralData ι _ _ R S hOS.toReflectionPositiveData
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
      hOS.os1_translation hcluster)
    Ω_spec instMeasSpec
  F : TemperedForwardConeSpectralMeasureFamily ι
  schwinger_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x
  tube_covariant : TubeCovariant R F.toTubeExtension
  tube_pct : TubePCT η R F.toTubeExtension
  poincare : PoincareCovariant R F.toWightmanFamily
  weakLocality : WeakLocality η F.toWightmanFamily
  positivity : Positivity S F.toWightmanFamily

attribute [instance] OSMeasureReconstructionData.instMeasSpec

namespace OSMeasureReconstructionData

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {η : ℂ} {𝒮 : SchwingerFamily ι}
  {hOS : OSAxioms R S η 𝒮}
  {hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData}

noncomputable def toOSHolomorphicSemigroup
    (G : OSMeasureReconstructionData hOS hcluster) :
    OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster) :=
  G.spec.ℰ

noncomputable def toForwardConeOSEuclideanTubeBridge
    (G : OSMeasureReconstructionData hOS hcluster) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 :=
  G.F.toForwardConeOSEuclideanTubeBridge R S η 𝒮
    G.schwinger_eq G.tube_covariant G.tube_pct
    G.poincare G.weakLocality G.positivity

noncomputable def toForwardConeOSReconstructedWightman
    (G : OSMeasureReconstructionData hOS hcluster) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfTimeCluster R S η 𝒮
    hOS hcluster G.toOSHolomorphicSemigroup G.toForwardConeOSEuclideanTubeBridge

@[simp]
theorem toForwardConeOSReconstructedWightman_W
    (G : OSMeasureReconstructionData hOS hcluster) :
    G.toForwardConeOSReconstructedWightman.W = G.F.toWightmanFamily := rfl

@[simp]
theorem toForwardConeOSReconstructedWightman_E
    (G : OSMeasureReconstructionData hOS hcluster) :
    G.toForwardConeOSReconstructedWightman.E = G.F.toTubeExtension := rfl

def ofEuclideanPosOrdered
    (Ω_spec : Type) [instMeas : MeasurableSpace Ω_spec]
    (spec : OSContinuousSpectralData hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster)
      Ω_spec)
    (F : TemperedForwardConeSpectralMeasureFamily ι)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = F.toSchwingerFamily n α x)
    (h_euclid_cov : ∀ (n : ℕ) (A : SL2C) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ posOrderedEuclidN n →
      F.H n α (spinorPhi (A, sl2c_conj A) • wickEmbedN n x) =
        ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * 𝒮 n β x)
    (h_loc : WeakLocality η F.toWightmanFamily)
    (h_pos : Positivity S F.toWightmanFamily) :
    OSMeasureReconstructionData hOS hcluster :=
  let h_tcov : TubeCovariant R F.toTubeExtension :=
    F.tubeCovariant_of_posOrderedEuclidN R (fun n A α x hx => by
      have hx' := posOrderedEuclidN_subset_orderedEuclidN n hx
      rw [h_euclid_cov n A α x hx]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [h_schw n β x hx'])
  let h_tpct : TubePCT η R F.toTubeExtension :=
    tubePCT_of_schwinger_eq_and_osPCTSymmetry R F.toTubeExtension 𝒮
      h_schw hOS.os3_symmetry
  { Ω_spec := Ω_spec
    instMeasSpec := instMeas
    spec := spec
    F := F
    schwinger_eq := h_schw
    tube_covariant := h_tcov
    tube_pct := h_tpct
    poincare := F.poincareCovariant_of_tubeCovariant R h_tcov
    weakLocality := h_loc
    positivity := h_pos }

end OSMeasureReconstructionData

theorem osterwalder_schrader_measure_reconstruction_of_data
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdata : OSMeasureReconstructionData hOS hcluster) :
    let P := hdata.toForwardConeOSReconstructedWightman
    (∀ a b : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (a + b) =
        (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a).comp
          (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation b)) ∧
    (∀ a : Fin 4 → ℝ,
      P.semigroup.spacetimeTranslate P.osAxioms.os1_translation a P.vacuum = P.vacuum) ∧
    (∀ Ψ : P.Hilbert,
      (∀ (τ : ℝ) (hτ : 0 ≤ τ), P.timeContraction τ hτ Ψ = Ψ) →
      Ψ = ⟪P.vacuum, Ψ⟫_ℂ • P.vacuum) ∧
    TubeTranslationInvariant P.E ∧
    ComplexCovariant R P.E ∧
    ExtendedTubeWeakLocality η P.H_ext ∧
    WightmanPCT η R P.W ∧
    (∀ P' : ForwardConeOSReconstructedWightman R S η 𝒮,
      P'.W = P.W ∧
      ∀ (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
        z ∈ forward_tube_n n → P'.E.H n α z = P.E.H n α z) := by
  intro P
  exact ⟨P.semigroup.spacetimeTranslate_add P.osAxioms.os1_translation,
    P.semigroup.spacetimeTranslate_vacuum P.osAxioms.os1_translation,
    fun _ hfixed => P.vacuum_unique_of_timeCluster hcluster hfixed,
    P.tube_translationInvariant,
    P.complexCovariant,
    P.extendedTubeWeakLocality,
    P.wightman_pct,
    fun P' => ⟨P'.wightman_unique_unconditional P, P'.tube_H_unique P⟩⟩

lemma euclidSpatialVec_spatialPart_of_time_zero {v : Fin 4 → ℝ} (hv : v 0 = 0) :
    euclidSpatialVec (spatialPart v) = v := by
  ext μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [euclidSpatialVec, hv]
  · simp [euclidSpatialVec, spatialPart]

def euclidSpatialRot (U : SU2) (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  spatialPart (euclidRotApply U (su2Conj U) (euclidSpatialVec a))

lemma euclidRotApply_su2Conj_euclidSpatialVec (U : SU2) (a : Fin 3 → ℝ) :
    euclidRotApply U (su2Conj U) (euclidSpatialVec a) =
      euclidSpatialVec (euclidSpatialRot U a) :=
  (euclidSpatialVec_spatialPart_of_time_zero (by
    rw [euclidRotApply_su2Conj_time, euclidSpatialVec_zero_apply])).symm

@[simp]
lemma euclidSpatialRot_one (a : Fin 3 → ℝ) :
    euclidSpatialRot 1 a = a := by
  unfold euclidSpatialRot
  have h1 : euclidRotApply 1 (su2Conj 1) (euclidSpatialVec a) = euclidSpatialVec a := by
    rw [su2Conj_one, ← euclidRotOfSU2_mulVec, euclidRotOfSU2_one, Matrix.one_mulVec]
  rw [h1, spatialPart_euclidSpatialVec]

lemma euclidSpatialRot_mul (U₁ U₂ : SU2) (a : Fin 3 → ℝ) :
    euclidSpatialRot (U₁ * U₂) a = euclidSpatialRot U₁ (euclidSpatialRot U₂ a) := by
  have h_eq : euclidSpatialVec (euclidSpatialRot (U₁ * U₂) a) =
      euclidSpatialVec (euclidSpatialRot U₁ (euclidSpatialRot U₂ a)) := by
    rw [← euclidRotApply_su2Conj_euclidSpatialVec, ← euclidRotApply_su2Conj_euclidSpatialVec,
        ← euclidRotApply_su2Conj_euclidSpatialVec, su2Conj_mul,
        ← euclidRotOfSU2_mulVec, ← euclidRotOfSU2_mulVec, ← euclidRotOfSU2_mulVec,
        euclidRotOfSU2_mul, Matrix.mulVec_mulVec]
  simpa only [spatialPart_euclidSpatialVec] using congrArg spatialPart h_eq

@[simp]
lemma euclidSpatialRot_inv_apply (U : SU2) (a : Fin 3 → ℝ) :
    euclidSpatialRot U⁻¹ (euclidSpatialRot U a) = a := by
  rw [← euclidSpatialRot_mul, inv_mul_cancel, euclidSpatialRot_one]

@[simp]
lemma euclidSpatialRot_apply_inv (U : SU2) (a : Fin 3 → ℝ) :
    euclidSpatialRot U (euclidSpatialRot U⁻¹ a) = a := by
  rw [← euclidSpatialRot_mul, mul_inv_cancel, euclidSpatialRot_one]

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_euclidSpatialVec : Continuous euclidSpatialVec := by
  refine continuous_pi (fun μ => ?_)
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact continuous_const
  · simpa [euclidSpatialVec] using continuous_apply i

omit [Fintype ι] [DecidableEq ι] in
lemma continuous_osConcatPoint_spatialShift_right (j k : ℕ)
    (x : Fin j → Fin 4 → ℝ) (y : Fin k → Fin 4 → ℝ) :
    Continuous (fun a : Fin 3 → ℝ => osConcatPoint j k x (fun i => y i + euclidSpatialVec a)) := by
  refine continuous_pi (fun m => continuous_pi (fun μ => ?_))
  by_cases hm : m.val < j
  · have h_eq : m = Fin.castAdd k ⟨m.val, hm⟩ := by ext; rfl
    have h_fn : (fun a : Fin 3 → ℝ =>
        osConcatPoint j k x (fun i => y i + euclidSpatialVec a) m μ) =
        fun _ : Fin 3 → ℝ => euclidTimeReflect (x (Fin.rev ⟨m.val, hm⟩)) μ := by
      ext a
      conv_lhs => rw [h_eq]
      rw [osConcatPoint_castAdd]
    rw [h_fn]
    exact continuous_const
  · have h_ge : j ≤ m.val := by omega
    have h_eq : m = Fin.natAdd j ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ := by
      ext; dsimp; omega
    have h_fn : (fun a : Fin 3 → ℝ =>
        osConcatPoint j k x (fun i => y i + euclidSpatialVec a) m μ) =
        fun a : Fin 3 → ℝ => y ⟨m.val - j, Nat.sub_lt_left_of_lt_add h_ge m.isLt⟩ μ +
          euclidSpatialVec a μ := by
      ext a
      conv_lhs => rw [h_eq]
      rw [osConcatPoint_natAdd, Pi.add_apply]
    rw [h_fn]
    exact continuous_const.add ((continuous_apply μ).comp continuous_euclidSpatialVec)

lemma continuousAt_osKernel_spatialShift_zero {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (𝒮 : SchwingerFamily ι)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (𝒮 n α) (orderedEuclidN n))
    (A B : OSConfig ι) :
    ContinuousAt (fun a : Fin 3 → ℝ => osKernel S 𝒮 A (osConfigSpatialShift a B)) 0 := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  rw [ContinuousAt]
  dsimp [osKernel, osConfigSpatialShift]
  refine tendsto_finsetSum _ (fun β _ => ?_)
  refine Tendsto.mul tendsto_const_nhds ?_
  let φ : (Fin 3 → ℝ) → (Fin (j + k) → Fin 4 → ℝ) :=
    fun a => osConcatPoint j k x (fun i => y i + euclidSpatialVec a)
  have hφ_cont : Continuous φ := continuous_osConcatPoint_spatialShift_right j k x y
  have hφ0 : φ 0 = osConcatPoint j k x y := by
    dsimp [φ]
    congr 1
    ext i μ
    simp [euclidSpatialVec_zero]
  have h_mem : φ 0 ∈ orderedEuclidN (j + k) := by
    rw [hφ0]
    exact osConcatPoint_mem_orderedEuclidN j k hx hy
  have h_schw_at : ContinuousAt (𝒮 (j + k) (osConcatIdx j k β α')) (φ 0) :=
    (hcont (j + k) (osConcatIdx j k β α')).continuousAt
      ((isOpen_orderedEuclidN (j + k)).mem_nhds h_mem)
  exact (ContinuousAt.comp (g := 𝒮 (j + k) (osConcatIdx j k β α')) (f := φ)
    h_schw_at hφ_cont.continuousAt).tendsto

lemma tendsto_osSpatialTranslate_osBasis_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (A : OSConfig ι) :
    Tendsto (fun a : Fin 3 → ℝ => osSpatialTranslate D htrans a (osBasis D A))
      (𝓝 0) (𝓝 (osBasis D A)) := by
  have h_basis_shift : ∀ a : Fin 3 → ℝ,
      osSpatialTranslate D htrans a (osBasis D A) = osBasis D (osConfigSpatialShift a A) := by
    intro a
    dsimp [osBasis]
    rw [osSpatialTranslate_toOSHilbert]
    dsimp [osSpatialTranslateLM]
    rw [osLiftConfigMap_osBasisPre]
  have h_z0 : osConfigSpatialShift 0 A = A :=
    congrFun osConfigSpatialShift_zero A
  have h_k : Tendsto
      (fun a : Fin 3 → ℝ => RCLike.re (osKernel S D.𝒮 A (osConfigSpatialShift a A)))
      (𝓝 0) (𝓝 (RCLike.re (osKernel S D.𝒮 A A))) := by
    have h0 := (continuousAt_osKernel_spatialShift_zero S D.𝒮 hcont A A).tendsto
    rw [h_z0] at h0
    exact ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp h0
  have h_sq : Tendsto
      (fun a : Fin 3 → ℝ => ‖osSpatialTranslate D htrans a (osBasis D A) - osBasis D A‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
    have h_eq : (fun a : Fin 3 → ℝ =>
        ‖osSpatialTranslate D htrans a (osBasis D A) - osBasis D A‖ ^ 2) =
        fun a : Fin 3 → ℝ =>
          2 * RCLike.re (osKernel S D.𝒮 A A) -
            2 * RCLike.re (osKernel S D.𝒮 A (osConfigSpatialShift a A)) := by
      ext a
      rw [norm_sub_rev, h_basis_shift a, norm_sub_sq (𝕜 := ℂ)]
      have h_n1 : ‖osBasis D A‖ ^ 2 = RCLike.re (osKernel S D.𝒮 A A) := by
        rw [@norm_sq_eq_re_inner ℂ (OSHilbert D) _ _ _ (osBasis D A), inner_osBasis]
      have h_n2 : ‖osBasis D (osConfigSpatialShift a A)‖ ^ 2 =
          RCLike.re (osKernel S D.𝒮 A A) := by
        rw [@norm_sq_eq_re_inner ℂ (OSHilbert D) _ _ _ (osBasis D (osConfigSpatialShift a A)),
            inner_osBasis, osKernel_spatialShift_invariant S D.𝒮 htrans a A A]
      rw [h_n1, h_n2, inner_osBasis]
      ring
    rw [h_eq]
    have h_z : 2 * RCLike.re (osKernel S D.𝒮 A A) - 2 * RCLike.re (osKernel S D.𝒮 A A) = 0 := by
      ring
    have h_lim := (tendsto_const_nhds (x := 2 * RCLike.re (osKernel S D.𝒮 A A))).sub
      (h_k.const_mul 2)
    rwa [h_z] at h_lim
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.tendsto_nhds_nhds.mp h_sq (ε ^ 2) (by positivity) with ⟨δ, hδ, h_δ⟩
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm]
  have h_lt_sq : ‖osSpatialTranslate D htrans a (osBasis D A) - osBasis D A‖ ^ 2 < ε ^ 2 := by
    have hd := h_δ ha
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h_lt_sq

lemma tendsto_osSpatialTranslate_toOSHilbert_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (Ψ : OSPreHilbertSpace D) :
    Tendsto (fun a : Fin 3 → ℝ => osSpatialTranslate D htrans a (toOSHilbert D Ψ))
      (𝓝 0) (𝓝 (toOSHilbert D Ψ)) := by
  have h_exp : toOSHilbert D Ψ =
      ∑ A ∈ Ψ.toFinsupp.support, Ψ.toFinsupp A • osBasis D A := by
    conv_lhs => rw [osPreHilbert_eq_sum_osBasisPre D Ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun A _ => map_smul (toOSHilbert D) _ _)
  have h_fn : (fun a : Fin 3 → ℝ => osSpatialTranslate D htrans a (toOSHilbert D Ψ)) =
      fun a : Fin 3 → ℝ => ∑ A ∈ Ψ.toFinsupp.support,
        Ψ.toFinsupp A • osSpatialTranslate D htrans a (osBasis D A) := by
    ext a
    rw [h_exp, map_sum]
    refine Finset.sum_congr rfl (fun A _ => map_smul _ _ _)
  rw [h_fn, h_exp]
  exact tendsto_finsetSum _ (fun A _ =>
    (tendsto_osSpatialTranslate_osBasis_zero D htrans hcont A).const_smul _)

lemma tendsto_osSpatialTranslate_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (x : OSHilbert D) :
    Tendsto (fun a : Fin 3 → ℝ => osSpatialTranslate D htrans a x) (𝓝 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.denseRange_iff.mp
      (UniformSpace.Completion.denseRange_coe (α := OSPreHilbertSpace D))
      x (ε / 3) (by positivity) with ⟨Ψ, hΨ_dist⟩
  let y : OSHilbert D := toOSHilbert D Ψ
  have hy_lt : ‖y - x‖ < ε / 3 := by
    rwa [dist_comm, dist_eq_norm] at hΨ_dist
  rcases Metric.tendsto_nhds_nhds.mp
      (tendsto_osSpatialTranslate_toOSHilbert_zero D htrans hcont Ψ)
      (ε / 3) (by positivity) with ⟨δ, hδ, h_δ⟩
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_eq_norm]
  let Ua := osSpatialTranslate D htrans a
  have h_split : Ua x - x = Ua (x - y) + (Ua y - y) + (y - x) := by
    rw [map_sub]
    abel
  rw [h_split]
  have h1 : ‖Ua (x - y)‖ = ‖y - x‖ := by
    dsimp [Ua]
    rw [norm_osSpatialTranslate, norm_sub_rev]
  have h2 : ‖Ua y - y‖ < ε / 3 := by
    simpa [Ua, y, dist_eq_norm] using h_δ ha
  calc ‖Ua (x - y) + (Ua y - y) + (y - x)‖
      ≤ ‖Ua (x - y)‖ + ‖Ua y - y‖ + ‖y - x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

theorem continuous_osSpatialTranslate_of_continuousOn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (x : OSHilbert D) :
    Continuous (fun a : Fin 3 → ℝ => osSpatialTranslate D htrans a x) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.tendsto_nhds_nhds.mp (tendsto_osSpatialTranslate_zero D htrans hcont x) ε hε with
    ⟨δ, hδ, h_δ⟩
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have h_sub_dist : dist (a - a₀) 0 < δ := by
    simpa [dist_eq_norm] using ha
  have h_step := h_δ h_sub_dist
  rw [dist_eq_norm] at h_step ⊢
  have h_eq : osSpatialTranslate D htrans a x - osSpatialTranslate D htrans a₀ x =
      osSpatialTranslate D htrans a₀ (osSpatialTranslate D htrans (a - a₀) x - x) := by
    rw [map_sub, ← ContinuousLinearMap.comp_apply, ← osSpatialTranslate_add, add_sub_cancel]
  rw [h_eq, norm_osSpatialTranslate]
  exact h_step

theorem continuous_osSpatialTranslate_uncurry_of_continuousOn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n)) :
    Continuous (fun p : (Fin 3 → ℝ) × OSHilbert D => osSpatialTranslate D htrans p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨a₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro ε hε
  rcases Metric.tendsto_nhds_nhds.mp
      ((continuous_osSpatialTranslate_of_continuousOn D htrans hcont x₀).continuousAt (x := a₀))
      (ε / 2) (half_pos hε) with ⟨δ, hδ, h_δ⟩
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨a, x⟩ hp => ?_⟩
  have ha' : dist a a₀ < δ := by
    have h1 : dist a a₀ ≤ dist (a, x) (a₀, x₀) := le_max_left _ _
    exact h1.trans_lt (lt_of_lt_of_le hp (min_le_left _ _))
  have hx' : dist x x₀ < ε / 2 := by
    have h1 : dist x x₀ ≤ dist (a, x) (a₀, x₀) := le_max_right _ _
    exact h1.trans_lt (lt_of_lt_of_le hp (min_le_right _ _))
  rw [dist_eq_norm] at hx' ⊢
  have h_split : osSpatialTranslate D htrans a x - osSpatialTranslate D htrans a₀ x₀ =
      osSpatialTranslate D htrans a (x - x₀) +
        (osSpatialTranslate D htrans a x₀ - osSpatialTranslate D htrans a₀ x₀) := by
    rw [map_sub]
    abel
  rw [h_split]
  have h1 : ‖osSpatialTranslate D htrans a (x - x₀)‖ < ε / 2 := by
    rwa [norm_osSpatialTranslate]
  have h2 : ‖osSpatialTranslate D htrans a x₀ - osSpatialTranslate D htrans a₀ x₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using h_δ ha'
  calc ‖osSpatialTranslate D htrans a (x - x₀) +
        (osSpatialTranslate D htrans a x₀ - osSpatialTranslate D htrans a₀ x₀)‖
      ≤ ‖osSpatialTranslate D htrans a (x - x₀)‖ +
        ‖osSpatialTranslate D htrans a x₀ - osSpatialTranslate D htrans a₀ x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

theorem canonicalOSHolomorphicSemigroupTotal_eq_zero_of_notMem
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    {z : ℂ} (hz : z ∉ rightHalfPlane) :
    canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z = 0 := by
  have hz' : ¬ 0 ≤ z.re := hz
  unfold canonicalOSHolomorphicSemigroupTotal semigroupRightHalfPlaneTotal
  exact dite_eq_right hz'

theorem norm_canonicalOSHolomorphicSemigroupTotal_apply_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (z : ℂ) (x : OSHilbert D) :
    ‖canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z x‖ ≤ ‖x‖ := by
  by_cases hz : z ∈ rightHalfPlane
  · rw [canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth hz]
    exact (canonicalOSHolomorphicSemigroup D htrans hcontr hsmooth).contraction z hz x
  · rw [canonicalOSHolomorphicSemigroupTotal_eq_zero_of_notMem D htrans hcontr hsmooth hz,
        _root_.zero_apply, norm_zero]
    exact norm_nonneg x

theorem opNorm_canonicalOSHolomorphicSemigroupTotal_le_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (z : ℂ) :
    ‖canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    simpa using norm_canonicalOSHolomorphicSemigroupTotal_apply_le D htrans hcontr hsmooth z x)

theorem continuousOn_canonicalOSHolomorphicSemigroupTotal_uncurry
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n)) :
    ContinuousOn
      (fun p : ℂ × OSHilbert D =>
        canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth p.1 p.2)
      (rightHalfPlane ×ˢ Set.univ) := by
  intro ⟨z₀, x₀⟩ hp₀
  have hz₀ : z₀ ∈ rightHalfPlane := hp₀.1
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h_at := continuousOn_canonicalOSHolomorphicSemigroupTotal_apply
    D htrans hcontr hsmooth x₀ z₀ hz₀
  rcases Metric.tendsto_nhdsWithin_nhds.mp h_at (ε / 2) (half_pos hε) with ⟨δ, hδ, h_δ⟩
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨z, x⟩ hp h_dist => ?_⟩
  have hz : z ∈ rightHalfPlane := hp.1
  have hz_dist : dist z z₀ < δ :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le h_dist (min_le_left _ _))
  have hx_dist : dist x x₀ < ε / 2 :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le h_dist (min_le_right _ _))
  let Z := canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth
  rw [dist_eq_norm] at hx_dist ⊢
  have h_split : Z z x - Z z₀ x₀ = Z z (x - x₀) + (Z z x₀ - Z z₀ x₀) := by
    rw [map_sub]
    abel
  rw [h_split]
  have h1 : ‖Z z (x - x₀)‖ < ε / 2 :=
    (norm_canonicalOSHolomorphicSemigroupTotal_apply_le D htrans hcontr hsmooth z (x - x₀)).trans_lt
      hx_dist
  have h2 : ‖Z z x₀ - Z z₀ x₀‖ < ε / 2 := by
    simpa [Z, dist_eq_norm] using h_δ hz hz_dist
  calc ‖Z z (x - x₀) + (Z z x₀ - Z z₀ x₀)‖
      ≤ ‖Z z (x - x₀)‖ + ‖Z z x₀ - Z z₀ x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

theorem canonicalOSHolomorphicSemigroupTotal_real_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (τ : ℝ) (hτ : 0 ≤ τ) :
    canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth (τ : ℂ) =
      osContractionSemigroup D hcontr τ hτ := by
  rw [canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth
      (ofReal_mem_rightHalfPlane hτ)]
  exact (canonicalOSHolomorphicSemigroup D htrans hcontr hsmooth).real_eq τ hτ

theorem canonicalOSHolomorphicSemigroupTotal_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ rightHalfPlane) (hz₂ : z₂ ∈ rightHalfPlane) :
    canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth (z₁ + z₂) =
      (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z₁).comp
        (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z₂) := by
  rw [canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth
        (add_mem_rightHalfPlane hz₁ hz₂),
      canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth hz₁,
      canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth hz₂]
  exact (canonicalOSHolomorphicSemigroup D htrans hcontr hsmooth).map_add z₁ z₂ hz₁ hz₂

theorem osSpatialTranslate_comm_canonicalOSHolomorphicSemigroupTotal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (a : Fin 3 → ℝ) (z : ℂ) :
    (osSpatialTranslate D htrans a).comp
        (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z) =
      (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z).comp
        (osSpatialTranslate D htrans a) := by
  by_cases hz : z ∈ rightHalfPlane
  · rw [canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth hz]
    exact (canonicalOSHolomorphicSemigroup D htrans hcontr hsmooth).comm_spatial htrans a z hz
  · rw [canonicalOSHolomorphicSemigroupTotal_eq_zero_of_notMem D htrans hcontr hsmooth hz,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

theorem osSpinorRot_comm_canonicalOSHolomorphicSemigroupTotal
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hrot : OSSpinorRotCovariant R D.𝒮)
    (hcontr : OSContractionCondition D)
    (hsmooth : ∀ (n : ℕ) (α : Fin n → ι), ContDiffOn ℝ (⊤ : ℕ∞) (D.𝒮 n α) (orderedEuclidN n))
    (U : SU2) (z : ℂ) :
    (osSpinorRot D hrot U).comp
        (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z) =
      (canonicalOSHolomorphicSemigroupTotal D htrans hcontr hsmooth z).comp
        (osSpinorRot D hrot U) := by
  by_cases hz : z ∈ rightHalfPlane
  · rw [canonicalOSHolomorphicSemigroupTotal_eq D htrans hcontr hsmooth hz]
    exact commute_semigroupRightHalfPlane
      (T := fun s : NNReal => osContractionSemigroup D hcontr (s : ℝ) s.2)
      (fun s₁ s₂ => osContractionSemigroup_add D hcontr (s₁ : ℝ) (s₂ : ℝ) s₁.2 s₂.2)
      (fun s => osContractionSemigroup_nonneg D htrans hcontr (s : ℝ) s.2)
      (opNorm_osContractionSemigroup_le_one D hcontr 1 zero_le_one)
      (continuous_osContractionSemigroup_of_continuousOn D htrans hcontr
        (fun n α => (hsmooth n α).continuousOn))
      (osSpinorRot_comm_osContractionSemigroup D hrot hcontr U 1 zero_le_one) hz
  · rw [canonicalOSHolomorphicSemigroupTotal_eq_zero_of_notMem D htrans hcontr hsmooth hz,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

lemma time_pos_euclidTimeVec_add_spatial {ε : ℝ} (hε : 0 < ε) (x_sp : Fin 3 → ℝ) :
    0 < (euclidTimeVec ε + euclidSpatialVec x_sp) 0 :=
  time_pos_of_add_euclidSpatialVec (by simpa [euclidTimeVec] using hε) x_sp

def osPrependShiftLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    OSPreHilbertSpace D →ₗ[ℂ] OSPreHilbertSpace D :=
  (osFieldPrependLM D α₀ (euclidTimeVec ε + euclidSpatialVec x_sp)
    (time_pos_euclidTimeVec_add_spatial hε x_sp)).comp (osTimeShiftLM D ε hε.le)

lemma osSpatialTranslateLM_comm_osTimeShiftLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (a : Fin 3 → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) :
    (osSpatialTranslateLM D a).comp (osTimeShiftLM D τ hτ) =
      (osTimeShiftLM D τ hτ).comp (osSpatialTranslateLM D a) := by
  unfold osSpatialTranslateLM osTimeShiftLM
  rw [← osLiftConfigMap_comp, ← osLiftConfigMap_comp, osConfigSpatialShift_comm_osConfigTimeShift]

theorem osSpatialTranslateLM_osPrependShiftLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x_sp a : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) (Ψ : OSPreHilbertSpace D) :
    osSpatialTranslateLM D a (osPrependShiftLM D α₀ x_sp ε hε Ψ) =
      osPrependShiftLM D α₀ (x_sp + a) ε hε (osSpatialTranslateLM D a Ψ) := by
  unfold osPrependShiftLM
  have h_comm : osSpatialTranslateLM D a (osTimeShiftLM D ε hε.le Ψ) =
      osTimeShiftLM D ε hε.le (osSpatialTranslateLM D a Ψ) :=
    LinearMap.congr_fun (osSpatialTranslateLM_comm_osTimeShiftLM D a ε hε.le) Ψ
  rw [LinearMap.comp_apply, osSpatialTranslateLM_osFieldPrependLM, h_comm, LinearMap.comp_apply]
  have h_pt : euclidTimeVec ε + euclidSpatialVec x_sp + euclidSpatialVec a =
      euclidTimeVec ε + euclidSpatialVec (x_sp + a) := by
    rw [add_assoc, euclidSpatialVec_add]
  congr 2

theorem osPrependShiftLM_eq_conjugate_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) (Ψ : OSPreHilbertSpace D) :
    osPrependShiftLM D α₀ x_sp ε hε Ψ =
      osSpatialTranslateLM D x_sp
        (osPrependShiftLM D α₀ 0 ε hε (osSpatialTranslateLM D (-x_sp) Ψ)) := by
  have h_cancel : osSpatialTranslateLM D x_sp (osSpatialTranslateLM D (-x_sp) Ψ) = Ψ := by
    have h1 := LinearMap.congr_fun (osSpatialTranslateLM_add D x_sp (-x_sp)).symm Ψ
    simp only [LinearMap.comp_apply, add_neg_cancel, osSpatialTranslateLM_zero,
      LinearMap.id_apply] at h1
    exact h1
  rw [osSpatialTranslateLM_osPrependShiftLM, zero_add, h_cancel]

theorem osSpinorRotLM_osPrependShiftLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (U : SU2) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) (Ψ : OSPreHilbertSpace D) :
    osSpinorRotLM D U (osPrependShiftLM D α₀ x_sp ε hε Ψ) =
      ∑ β₀ : ι, osSpinorRotMatrix R U⁻¹ α₀ β₀ •
        osPrependShiftLM D β₀ (euclidSpatialRot U x_sp) ε hε (osSpinorRotLM D U Ψ) := by
  unfold osPrependShiftLM
  rw [LinearMap.comp_apply, osSpinorRotLM_osFieldPrependLM]
  refine Finset.sum_congr rfl (fun β₀ _ => ?_)
  congr 1
  rw [← LinearMap.comp_apply (osSpinorRotLM D U) (osTimeShiftLM D ε hε.le),
      osSpinorRotLM_comm_osTimeShiftLM, LinearMap.comp_apply, LinearMap.comp_apply]
  have h_pt : euclidRotApply U (su2Conj U) (euclidTimeVec ε + euclidSpatialVec x_sp) =
      euclidTimeVec ε + euclidSpatialVec (euclidSpatialRot U x_sp) := by
    rw [euclidRotApply_add, euclidRotApply_su2Conj_euclidTimeVec,
        euclidRotApply_su2Conj_euclidSpatialVec]
  congr 2

theorem osTimeShiftLM_osPrependShiftLM_osTimeShiftLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 ≤ δ) (Ψ : OSPreHilbertSpace D) :
    osTimeShiftLM D δ hδ (osPrependShiftLM D α₀ x_sp ε hε (osTimeShiftLM D δ hδ Ψ)) =
      osPrependShiftLM D α₀ x_sp (ε + δ) (by linarith) Ψ := by
  unfold osPrependShiftLM
  rw [LinearMap.comp_apply, osTimeShiftLM_osFieldPrependLM,
      ← LinearMap.comp_apply (osTimeShiftLM D ε hε.le) (osTimeShiftLM D δ hδ),
      ← osTimeShiftLM_add, LinearMap.comp_apply]
  have h_pt : euclidTimeVec ε + euclidSpatialVec x_sp + euclidTimeVec δ =
      euclidTimeVec (ε + δ) + euclidSpatialVec x_sp := by
    ext μ
    fin_cases μ <;> simp [euclidTimeVec, euclidSpatialVec]
  congr 2

def OSDampedFieldBounded {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) : Prop :=
  ∃ (C₀ : ℝ) (K : ℕ), 0 ≤ C₀ ∧
    ∀ (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε) (Ψ : OSPreHilbertSpace D),
      ‖osPrependShiftLM D α₀ x_sp ε hε Ψ‖ ≤ C₀ * (1 + ε⁻¹) ^ K * ‖Ψ‖

theorem osDampedFieldBounded_of_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (h0 : ∃ (C₀ : ℝ) (K : ℕ), 0 ≤ C₀ ∧
      ∀ (α₀ : ι) (ε : ℝ) (hε : 0 < ε) (Ψ : OSPreHilbertSpace D),
        ‖osPrependShiftLM D α₀ 0 ε hε Ψ‖ ≤ C₀ * (1 + ε⁻¹) ^ K * ‖Ψ‖) :
    OSDampedFieldBounded D := by
  rcases h0 with ⟨C₀, K, hC₀, h_bd⟩
  refine ⟨C₀, K, hC₀, fun α₀ x_sp ε hε Ψ => ?_⟩
  rw [osPrependShiftLM_eq_conjugate_zero, norm_osSpatialTranslateLM D htrans x_sp]
  exact (h_bd α₀ ε hε (osSpatialTranslateLM D (-x_sp) Ψ)).trans_eq
    (by rw [norm_osSpatialTranslateLM D htrans (-x_sp)])

def osDampedFieldPreCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D)
    (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε) :
    OSPreHilbertSpace D →L[ℂ] OSPreHilbertSpace D :=
  let C₀ := Classical.choose hdamped
  let K := Classical.choose (Classical.choose_spec hdamped)
  (osPrependShiftLM D α₀ x_sp ε hε).mkContinuous (C₀ * (1 + ε⁻¹) ^ K)
    (fun Ψ => (Classical.choose_spec (Classical.choose_spec hdamped)).2 α₀ x_sp ε hε Ψ)

def osDampedFieldCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D)
    (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  (osDampedFieldPreCLM D hdamped α₀ x_sp ε hε).completion

@[simp]
lemma osDampedFieldCLM_toOSHilbert {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D)
    (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε) (Ψ : OSPreHilbertSpace D) :
    osDampedFieldCLM D hdamped α₀ x_sp ε hε (toOSHilbert D Ψ) =
      toOSHilbert D (osPrependShiftLM D α₀ x_sp ε hε Ψ) :=
  ContinuousLinearMap.completion_apply_coe (osDampedFieldPreCLM D hdamped α₀ x_sp ε hε) Ψ

theorem exists_osDampedFieldCLM_bound {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D) :
    ∃ (C₀ : ℝ) (K : ℕ), 0 ≤ C₀ ∧
      ∀ (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε) (x : OSHilbert D),
        ‖osDampedFieldCLM D hdamped α₀ x_sp ε hε x‖ ≤ C₀ * (1 + ε⁻¹) ^ K * ‖x‖ := by
  let C₀ := Classical.choose hdamped
  let K := Classical.choose (Classical.choose_spec hdamped)
  have hspec := Classical.choose_spec (Classical.choose_spec hdamped)
  refine ⟨C₀, K, hspec.1, fun α₀ x_sp ε hε x => ?_⟩
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change ‖osDampedFieldCLM D hdamped α₀ x_sp ε hε (toOSHilbert D Ψ)‖ ≤
      C₀ * (1 + ε⁻¹) ^ K * ‖toOSHilbert D Ψ‖
    rw [osDampedFieldCLM_toOSHilbert, norm_toOSHilbert, norm_toOSHilbert]
    exact hspec.2 α₀ x_sp ε hε Ψ

@[simp]
theorem osDampedFieldCLM_osVacuum {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D)
    (α₀ : ι) (x_sp : Fin 3 → ℝ) (ε : ℝ) (hε : 0 < ε) :
    osDampedFieldCLM D hdamped α₀ x_sp ε hε (osVacuum D) =
      osOneParticleState D α₀ (euclidTimeVec ε + euclidSpatialVec x_sp)
        (time_pos_euclidTimeVec_add_spatial hε x_sp) := by
  dsimp [osVacuum, osOneParticleState]
  rw [osDampedFieldCLM_toOSHilbert]
  unfold osPrependShiftLM
  rw [LinearMap.comp_apply, osTimeShiftLM_vacuumPre]

theorem osDampedFieldCLM_osIteratedFieldState {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hdamped : OSDampedFieldBounded D)
    (n : ℕ) (α₀ : ι) (α : Fin n → ι) (x_sp : Fin 3 → ℝ)
    (x : Fin n → Fin 4 → ℝ) (hx : x ∈ posOrderedEuclidN n) (ε : ℝ) (hε : 0 < ε) :
    osDampedFieldCLM D hdamped α₀ x_sp ε hε (osIteratedFieldState D n α x hx) =
      osIteratedFieldState D (n + 1) (Fin.cons α₀ α)
        (osPrependPoint n (euclidTimeVec ε + euclidSpatialVec x_sp)
          (fun i => x i + euclidTimeVec ε))
        (osPrependPoint_mem_posOrderedEuclidN n
          (time_pos_euclidTimeVec_add_spatial hε x_sp)
          (timeShift_mem_posOrderedEuclidN n hx hε.le)) := by
  unfold osIteratedFieldState
  rw [osDampedFieldCLM_toOSHilbert]
  congr 1
  unfold osPrependShiftLM
  rw [LinearMap.comp_apply, osIteratedFieldPre_eq_osBasisPre]
  unfold osTimeShiftLM
  rw [osLiftConfigMap_osBasisPre D _ (⟨n, (α, ⟨x, hx⟩)⟩ : OSConfig ι)]
  unfold osConfigTimeShift osFieldPrependLM
  rw [osLiftConfigMap_osBasisPre D _
      (⟨n, (α, ⟨fun i => x i + euclidTimeVec ε,
        timeShift_mem_posOrderedEuclidN n hx hε.le⟩)⟩ : OSConfig ι),
    osIteratedFieldPre_eq_osBasisPre]
  rfl

theorem osSpatialTranslate_osDampedFieldCLM {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdamped : OSDampedFieldBounded D) (α₀ : ι) (x_sp a : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) (x : OSHilbert D) :
    osSpatialTranslate D htrans a (osDampedFieldCLM D hdamped α₀ x_sp ε hε x) =
      osDampedFieldCLM D hdamped α₀ (x_sp + a) ε hε (osSpatialTranslate D htrans a x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih Ψ =>
    change osSpatialTranslate D htrans a
        (osDampedFieldCLM D hdamped α₀ x_sp ε hε (toOSHilbert D Ψ)) =
      osDampedFieldCLM D hdamped α₀ (x_sp + a) ε hε
        (osSpatialTranslate D htrans a (toOSHilbert D Ψ))
    rw [osDampedFieldCLM_toOSHilbert, osSpatialTranslate_toOSHilbert,
        osSpatialTranslate_toOSHilbert, osDampedFieldCLM_toOSHilbert,
        osSpatialTranslateLM_osPrependShiftLM]

theorem osDampedFieldCLM_eq_conjugate_zero {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hdamped : OSDampedFieldBounded D) (α₀ : ι) (x_sp : Fin 3 → ℝ)
    (ε : ℝ) (hε : 0 < ε) (x : OSHilbert D) :
    osDampedFieldCLM D hdamped α₀ x_sp ε hε x =
      osSpatialTranslate D htrans x_sp
        (osDampedFieldCLM D hdamped α₀ 0 ε hε (osSpatialTranslate D htrans (-x_sp) x)) := by
  have h_cancel : osSpatialTranslate D htrans x_sp (osSpatialTranslate D htrans (-x_sp) x) = x := by
    have h1 := DFunLike.congr_fun
      (osSpatialTranslate_add D htrans x_sp (-x_sp)).symm x
    simp only [ContinuousLinearMap.comp_apply, add_neg_cancel, osSpatialTranslate_zero,
      ContinuousLinearMap.id_apply] at h1
    exact h1
  rw [osSpatialTranslate_osDampedFieldCLM, zero_add, h_cancel]

theorem continuous_osDampedFieldCLM_apply {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcont : ∀ (n : ℕ) (α : Fin n → ι), ContinuousOn (D.𝒮 n α) (orderedEuclidN n))
    (hdamped : OSDampedFieldBounded D) (α₀ : ι) (ε : ℝ) (hε : 0 < ε) (v₀ : OSHilbert D) :
    Continuous (fun x_sp : Fin 3 → ℝ => osDampedFieldCLM D hdamped α₀ x_sp ε hε v₀) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro δ hδ
  let A₀ := osDampedFieldCLM D hdamped α₀ 0 ε hε
  let w₀ := A₀ (osSpatialTranslate D htrans (-x₀) v₀)
  have h1_cont : Continuous (fun x_sp : Fin 3 → ℝ => osSpatialTranslate D htrans (-x_sp) v₀) :=
    (continuous_osSpatialTranslate_of_continuousOn D htrans hcont v₀).comp continuous_neg
  have h2_cont : Continuous (fun x_sp : Fin 3 → ℝ => osSpatialTranslate D htrans x_sp w₀) :=
    continuous_osSpatialTranslate_of_continuousOn D htrans hcont w₀
  rcases Metric.tendsto_nhds_nhds.mp (h1_cont.continuousAt (x := x₀))
      ((δ / 2) / (‖A₀‖ + 1)) (div_pos (half_pos hδ) (by positivity)) with ⟨r₁, hr₁, h_r₁⟩
  rcases Metric.tendsto_nhds_nhds.mp (h2_cont.continuousAt (x := x₀))
      (δ / 2) (half_pos hδ) with ⟨r₂, hr₂, h_r₂⟩
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun x_sp hx => ?_⟩
  have hx₁ : dist x_sp x₀ < r₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : dist x_sp x₀ < r₂ := lt_of_lt_of_le hx (min_le_right _ _)
  rw [dist_eq_norm, osDampedFieldCLM_eq_conjugate_zero D htrans hdamped α₀ x_sp ε hε v₀,
      osDampedFieldCLM_eq_conjugate_zero D htrans hdamped α₀ x₀ ε hε v₀]
  have h_split :
      osSpatialTranslate D htrans x_sp (A₀ (osSpatialTranslate D htrans (-x_sp) v₀)) -
        osSpatialTranslate D htrans x₀ w₀ =
      osSpatialTranslate D htrans x_sp
        (A₀ (osSpatialTranslate D htrans (-x_sp) v₀ - osSpatialTranslate D htrans (-x₀) v₀)) +
        (osSpatialTranslate D htrans x_sp w₀ - osSpatialTranslate D htrans x₀ w₀) := by
    dsimp [w₀]
    rw [map_sub, map_sub]
    abel
  change ‖osSpatialTranslate D htrans x_sp (A₀ (osSpatialTranslate D htrans (-x_sp) v₀)) -
      osSpatialTranslate D htrans x₀ w₀‖ < δ
  rw [h_split]
  have hb₁ : ‖osSpatialTranslate D htrans x_sp
      (A₀ (osSpatialTranslate D htrans (-x_sp) v₀ -
        osSpatialTranslate D htrans (-x₀) v₀))‖ < δ / 2 := by
    rw [norm_osSpatialTranslate]
    have hd₁ : ‖osSpatialTranslate D htrans (-x_sp) v₀ -
        osSpatialTranslate D htrans (-x₀) v₀‖ < (δ / 2) / (‖A₀‖ + 1) := by
      simpa [dist_eq_norm] using h_r₁ hx₁
    calc ‖A₀ (osSpatialTranslate D htrans (-x_sp) v₀ -
            osSpatialTranslate D htrans (-x₀) v₀)‖
        ≤ ‖A₀‖ * ‖osSpatialTranslate D htrans (-x_sp) v₀ -
            osSpatialTranslate D htrans (-x₀) v₀‖ := A₀.le_opNorm _
      _ ≤ (‖A₀‖ + 1) * ‖osSpatialTranslate D htrans (-x_sp) v₀ -
            osSpatialTranslate D htrans (-x₀) v₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖A₀‖ + 1) * ((δ / 2) / (‖A₀‖ + 1)) :=
          mul_lt_mul_of_pos_left hd₁ (by positivity)
      _ = δ / 2 := mul_div_cancel₀ _ (by positivity)
  have hb₂ : ‖osSpatialTranslate D htrans x_sp w₀ - osSpatialTranslate D htrans x₀ w₀‖ < δ / 2 := by
    simpa [dist_eq_norm] using h_r₂ hx₂
  exact (norm_add_le _ _).trans_lt ((add_lt_add hb₁ hb₂).trans_eq (add_halves δ))


end

end QFT
