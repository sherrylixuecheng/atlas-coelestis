import QFT.Wightman.BHW
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.LinearMapCompletion
import QFT.OS.Reconstruction.EtaParity

namespace QFT
open Geometry Geometry.PolarDecomposition MeasureTheory Filter Topology Matrix
open scoped ComplexOrder FourierTransform RealInnerProductSpace Interval ContDiff InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Geometry.MatrixAnalysis

namespace OSSpectralDecomposition

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}

noncomputable def entireZ (spec : OSSpectralDecomposition D hcontr m) (z : ℂ) :
    OSHilbert D →L[ℂ] OSHilbert D :=
  ∑ k : Fin m, laplaceExp (spec.E k) z • spec.P k

@[simp]
lemma entireZ_apply (spec : OSSpectralDecomposition D hcontr m) (z : ℂ) (x : OSHilbert D) :
    spec.entireZ z x = ∑ k : Fin m, laplaceExp (spec.E k) z • spec.P k x := by
  unfold entireZ
  rw [_root_.sum_apply]
  rfl

@[simp]
lemma proj_comp_self (spec : OSSpectralDecomposition D hcontr m) (k : Fin m) :
    (spec.P k).comp (spec.P k) = spec.P k := by
  rw [spec.proj_mul k k, ite_eq_left rfl]

@[simp]
lemma proj_apply_self (spec : OSSpectralDecomposition D hcontr m) (k : Fin m) (x : OSHilbert D) :
    spec.P k (spec.P k x) = spec.P k x := by
  change ((spec.P k).comp (spec.P k)) x = spec.P k x
  rw [spec.proj_comp_self k]

lemma inner_proj_eq_of_ne (spec : OSSpectralDecomposition D hcontr m)
    {j k : Fin m} (hjk : j ≠ k) (x y : OSHilbert D) :
    ⟪spec.P j x, spec.P k y⟫_ℂ = 0 := by
  rw [spec.proj_selfAdjoint j]
  change ⟪x, ((spec.P j).comp (spec.P k)) y⟫_ℂ = 0
  rw [spec.proj_mul j k, ite_eq_right hjk, _root_.zero_apply, inner_zero_right]

lemma inner_proj_self_eq_norm_sq (spec : OSSpectralDecomposition D hcontr m)
    (k : Fin m) (x : OSHilbert D) :
    ⟪spec.P k x, x⟫_ℂ = (‖spec.P k x‖ ^ 2 : ℂ) := by
  conv_lhs => rw [← spec.proj_apply_self k x]
  rw [spec.proj_selfAdjoint k (spec.P k x) x]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (spec.P k x)

theorem norm_sq_eq_sum_proj (spec : OSSpectralDecomposition D hcontr m) (x : OSHilbert D) :
    ‖x‖ ^ 2 = ∑ k : Fin m, ‖spec.P k x‖ ^ 2 := by
  have h_inner : ⟪x, x⟫_ℂ = ∑ k : Fin m, (‖spec.P k x‖ ^ 2 : ℂ) := by
    calc ⟪x, x⟫_ℂ = ⟪x, ∑ k : Fin m, spec.P k x⟫_ℂ :=
          congrArg (fun y => ⟪x, y⟫_ℂ) (spec.sum_proj x).symm
      _ = ∑ k : Fin m, ⟪x, spec.P k x⟫_ℂ := inner_sum _ _ _
      _ = ∑ k : Fin m, (‖spec.P k x‖ ^ 2 : ℂ) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← spec.proj_selfAdjoint k, spec.inner_proj_self_eq_norm_sq k x]
  have h_re := congrArg RCLike.re h_inner
  rw [inner_self_eq_norm_sq (𝕜 := ℂ), map_sum] at h_re
  refine h_re.trans (Finset.sum_congr rfl (fun k _ => ?_))
  norm_cast

theorem inner_sum_smul_proj (spec : OSSpectralDecomposition D hcontr m)
    (c d : Fin m → ℂ) (x y : OSHilbert D) :
    ⟪∑ j : Fin m, c j • spec.P j x, ∑ k : Fin m, d k • spec.P k y⟫_ℂ =
      ∑ k : Fin m, star (c k) * d k * ⟪spec.P k x, spec.P k y⟫_ℂ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_sum]
  have h_term : ∀ k ∈ Finset.univ,
      ⟪c j • spec.P j x, d k • spec.P k y⟫_ℂ =
        if k = j then star (c j) * d j * ⟪spec.P j x, spec.P j y⟫_ℂ else 0 := by
    intro k _
    rw [inner_smul_left, inner_smul_right]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl]
      change (starRingEnd ℂ) (c k) * (d k * ⟪spec.P k x, spec.P k y⟫_ℂ) =
        (starRingEnd ℂ) (c k) * d k * ⟪spec.P k x, spec.P k y⟫_ℂ
      ring
    · rw [ite_eq_right hkj, spec.inner_proj_eq_of_ne (Ne.symm hkj) x y, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl h_term, Finset.sum_ite_eq']
  simp

theorem norm_sq_sum_smul_proj (spec : OSSpectralDecomposition D hcontr m)
    (c : Fin m → ℂ) (x : OSHilbert D) :
    ‖∑ k : Fin m, c k • spec.P k x‖ ^ 2 =
      ∑ k : Fin m, ‖c k‖ ^ 2 * ‖spec.P k x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  have h := congrArg RCLike.re (spec.inner_sum_smul_proj c c x x)
  rw [h, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have h_pk : ⟪spec.P k x, spec.P k x⟫_ℂ = (‖spec.P k x‖ ^ 2 : ℂ) :=
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (spec.P k x)
  have h_ck : star (c k) * c k = (‖c k‖ ^ 2 : ℂ) := by
    change (starRingEnd ℂ) (c k) * c k = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [h_pk, h_ck]
  norm_cast

theorem entireZ_real_eq (spec : OSSpectralDecomposition D hcontr m)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    spec.entireZ (τ : ℂ) = osContractionSemigroup D hcontr τ hτ := by
  ext x
  rw [entireZ_apply, spec.semigroup_eq τ hτ x]

@[simp]
theorem entireZ_zero (spec : OSSpectralDecomposition D hcontr m) :
    spec.entireZ 0 = ContinuousLinearMap.id ℂ (OSHilbert D) := by
  ext x
  rw [entireZ_apply]
  simp [spec.sum_proj x]

theorem entireZ_add (spec : OSSpectralDecomposition D hcontr m) (z₁ z₂ : ℂ) :
    spec.entireZ (z₁ + z₂) = (spec.entireZ z₁).comp (spec.entireZ z₂) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, entireZ_apply]
  have h_rhs : ∀ j : Fin m,
      laplaceExp (spec.E j) z₁ •
        spec.P j (∑ k : Fin m, laplaceExp (spec.E k) z₂ • spec.P k x) =
      laplaceExp (spec.E j) (z₁ + z₂) • spec.P j x := by
    intro j
    rw [map_sum]
    have h_inner : ∀ k ∈ Finset.univ,
        spec.P j (laplaceExp (spec.E k) z₂ • spec.P k x) =
          if k = j then laplaceExp (spec.E j) z₂ • spec.P j x else 0 := by
      intro k _
      rw [map_smul]
      change laplaceExp (spec.E k) z₂ • ((spec.P j).comp (spec.P k) x) = _
      rw [spec.proj_mul j k]
      by_cases hkj : k = j
      · subst hkj
        simp
      · rw [ite_eq_right (Ne.symm hkj), ite_eq_right hkj, _root_.zero_apply, smul_zero]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, smul_smul, ← laplaceExp_add]
  exact (Finset.sum_congr rfl (fun j _ => (h_rhs j).symm))

@[simp]
theorem entireZ_vacuum (spec : OSSpectralDecomposition D hcontr m) (z : ℂ) :
    spec.entireZ z (osVacuum D) = osVacuum D := by
  rw [entireZ_apply]
  exact spec.vacuum_eq z

theorem entireZ_contraction (spec : OSSpectralDecomposition D hcontr m)
    {z : ℂ} (hz : z ∈ rightHalfPlane) (x : OSHilbert D) :
    ‖spec.entireZ z x‖ ≤ ‖x‖ := by
  have h_sq : ‖spec.entireZ z x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [entireZ_apply, spec.norm_sq_sum_smul_proj, spec.norm_sq_eq_sum_proj x]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hk : ‖laplaceExp (spec.E k) z‖ ≤ 1 :=
      norm_laplaceExp_le_one (spec.energy_nonneg k) hz
    have hk_sq : ‖laplaceExp (spec.E k) z‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (laplaceExp (spec.E k) z)]
    nlinarith [sq_nonneg ‖spec.P k x‖]
  have h_sqrt := Real.sqrt_le_sqrt h_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h_sqrt

theorem entireZ_adjoint_symm (spec : OSSpectralDecomposition D hcontr m)
    (z : ℂ) (x y : OSHilbert D) :
    ⟪spec.entireZ z x, y⟫_ℂ = ⟪x, spec.entireZ (star z) y⟫_ℂ := by
  rw [entireZ_apply, entireZ_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [inner_smul_left, inner_smul_right, spec.proj_selfAdjoint k, laplaceExp_star]
  rfl

theorem entireZ_comm_spatial (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (a : Fin 3 → ℝ) (z : ℂ) :
    (osSpatialTranslate D htrans a).comp (spec.entireZ z) =
      (spec.entireZ z).comp (osSpatialTranslate D htrans a) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, entireZ_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  exact congrArg (fun L => L x) (spec.comm_spatial htrans a k)

noncomputable def toOSHolomorphicSemigroup (spec : OSSpectralDecomposition D hcontr m) :
    OSHolomorphicSemigroup D hcontr where
  Z z _ := spec.entireZ z
  real_eq := spec.entireZ_real_eq
  map_add z₁ z₂ _ _ := spec.entireZ_add z₁ z₂
  vacuum z _ := spec.entireZ_vacuum z
  contraction _ hz x := spec.entireZ_contraction hz x
  adjoint_symm z _ x y := spec.entireZ_adjoint_symm z x y
  comm_spatial htrans a z _ := spec.entireZ_comm_spatial htrans a z

noncomputable def entirePropagator (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (z : ℂ) (a : Fin 3 → ℝ) : ℂ :=
  ⟪Ψ, spec.entireZ z (osSpatialTranslate D htrans a Φ)⟫_ℂ

lemma entirePropagator_eq_sum (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (z : ℂ) (a : Fin 3 → ℝ) :
    spec.entirePropagator htrans Ψ Φ z a =
      ∑ k : Fin m,
        laplaceExp (spec.E k) z * ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ := by
  unfold entirePropagator
  rw [entireZ_apply, inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [inner_smul_right]

theorem entirePropagator_eq_osComplexPropagator (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (z : ℂ) (hz : z ∈ rightHalfPlane) (a : Fin 3 → ℝ) :
    spec.entirePropagator htrans Ψ Φ z a =
      osComplexPropagator spec.toOSHolomorphicSemigroup htrans Ψ Φ z hz a :=
  rfl

theorem differentiable_entirePropagator (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ) :
    Differentiable ℂ (fun z : ℂ => spec.entirePropagator htrans Ψ Φ z a) := by
  have h_eq : (fun z : ℂ => spec.entirePropagator htrans Ψ Φ z a) =
      fun z : ℂ => ∑ k : Fin m,
        laplaceExp (spec.E k) z * ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ := by
    ext z
    exact spec.entirePropagator_eq_sum htrans Ψ Φ z a
  rw [h_eq]
  have h_term : ∀ k : Fin m,
      Differentiable ℂ (fun z : ℂ =>
        laplaceExp (spec.E k) z * ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ) :=
    fun k => (differentiable_laplaceExp (spec.E k)).mul (differentiable_const _)
  fun_prop

theorem analyticOnNhd_entirePropagator (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => spec.entirePropagator htrans Ψ Φ z a) s :=
  fun z _ => (spec.differentiable_entirePropagator htrans Ψ Φ a).analyticAt z

theorem analyticOn_entirePropagator (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ) (s : Set ℂ) :
    AnalyticOn ℂ (fun z : ℂ => spec.entirePropagator htrans Ψ Φ z a) s :=
  (spec.analyticOnNhd_entirePropagator htrans Ψ Φ a s).analyticOn

end OSSpectralDecomposition

noncomputable def rankOneProjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟪e, x⟫_ℂ • e
      map_add' := fun x y => by rw [inner_add_right, add_smul]
      map_smul' := fun c x => by rw [inner_smul_right, RingHom.id_apply, mul_smul] }
    (‖e‖ * ‖e‖)
    (fun x => by
      dsimp
      rw [norm_smul]
      have h_cs := norm_inner_le_norm (𝕜 := ℂ) e x
      nlinarith [norm_nonneg e, norm_nonneg x])

@[simp]
lemma rankOneProjCLM_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e x : H) :
    rankOneProjCLM e x = ⟪e, x⟫_ℂ • e := rfl

lemma rankOneProjCLM_selfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e x y : H) :
    ⟪rankOneProjCLM e x, y⟫_ℂ = ⟪x, rankOneProjCLM e y⟫_ℂ := by
  simp only [rankOneProjCLM_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

@[simp]
lemma rankOneProjCLM_comp_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : H} (he : ⟪e, e⟫_ℂ = 1) :
    (rankOneProjCLM e).comp (rankOneProjCLM e) = rankOneProjCLM e := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, rankOneProjCLM_apply, inner_smul_right, he, mul_one]

lemma rankOneProjCLM_comp_eq_zero_of_orth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e₁ e₂ : H} (h12 : ⟪e₁, e₂⟫_ℂ = 0) :
    (rankOneProjCLM e₁).comp (rankOneProjCLM e₂) = 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, rankOneProjCLM_apply, inner_smul_right, h12,
    mul_zero, zero_smul, _root_.zero_apply]

lemma rankOneProjCLM_comp_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ} {b : OrthonormalBasis (Fin m) ℂ H} (j k : Fin m) :
    (rankOneProjCLM (b j)).comp (rankOneProjCLM (b k)) =
      if j = k then rankOneProjCLM (b j) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    exact rankOneProjCLM_comp_self (b.inner_eq_one j)
  · rw [ite_eq_right hjk]
    exact rankOneProjCLM_comp_eq_zero_of_orth (b.inner_eq_zero hjk)

lemma sum_rankOneProjCLM_orthonormalBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ H) (x : H) :
    ∑ k : Fin m, rankOneProjCLM (b k) x = x := by
  simp_rw [rankOneProjCLM_apply]
  exact b.sum_repr' x

lemma rankOneProjCLM_comm_of_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ H)
    (T : H →L[ℂ] H) (μ : Fin m → ℂ)
    (hT : ∀ k : Fin m, T (b k) = μ k • b k)
    (hT_adj : ∀ k : Fin m, ∀ x : H, ⟪b k, T x⟫_ℂ = μ k * ⟪b k, x⟫_ℂ)
    (k : Fin m) :
    T.comp (rankOneProjCLM (b k)) = (rankOneProjCLM (b k)).comp T := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, rankOneProjCLM_apply, map_smul, hT k,
    hT_adj k x, smul_smul, mul_comm]

noncomputable def osSpectralDecompositionOfOrthonormalEigenbasis
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (OSHilbert D))
    (E : Fin m → ℝ) (hE : ∀ k : Fin m, 0 ≤ E k)
    (h_eigen : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (k : Fin m),
      osContractionSemigroup D hcontr τ hτ (b k) = laplaceExp (E k) (τ : ℂ) • b k)
    (h_vac : ∀ z : ℂ,
      ∑ k : Fin m, laplaceExp (E k) z • rankOneProjCLM (b k) (osVacuum D) = osVacuum D)
    (h_comm : ∀ (htrans : OSTranslationInvariant D.𝒮) (a : Fin 3 → ℝ) (k : Fin m),
      (osSpatialTranslate D htrans a).comp (rankOneProjCLM (b k)) =
        (rankOneProjCLM (b k)).comp (osSpatialTranslate D htrans a)) :
    OSSpectralDecomposition D hcontr m where
  E := E
  energy_nonneg := hE
  P k := rankOneProjCLM (b k)
  proj_selfAdjoint k x y := rankOneProjCLM_selfAdjoint (b k) x y
  proj_mul j k := rankOneProjCLM_comp_orthonormal j k
  sum_proj x := sum_rankOneProjCLM_orthonormalBasis b x
  semigroup_eq τ hτ x := by
    conv_lhs => rw [← sum_rankOneProjCLM_orthonormalBasis b x]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [rankOneProjCLM_apply, map_smul, h_eigen τ hτ k, smul_smul, mul_comm]
  vacuum_eq := h_vac
  comm_spatial := h_comm

lemma sum_laplaceExp_rankOneProjCLM_vacuum_of_energy_mul_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ (OSHilbert D))
    (E : Fin m → ℝ)
    (h_vac_zero : ∀ k : Fin m, E k ≠ 0 → ⟪b k, osVacuum D⟫_ℂ = 0)
    (z : ℂ) :
    ∑ k : Fin m, laplaceExp (E k) z • rankOneProjCLM (b k) (osVacuum D) = osVacuum D := by
  conv_rhs => rw [← sum_rankOneProjCLM_orthonormalBasis b (osVacuum D)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : E k = 0
  · rw [hk, laplaceExp_zero_left, one_smul]
  · simp only [rankOneProjCLM_apply, h_vac_zero k hk, zero_smul, smul_zero]

lemma inner_eigenvector_osVacuum_eq_zero_of_energy_pos
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    {v : OSHilbert D} {E : ℝ} (hE : 0 < E)
    (h_eigen : osContractionSemigroup D hcontr 1 zero_le_one v = laplaceExp E 1 • v) :
    ⟪v, osVacuum D⟫_ℂ = 0 := by
  have h_symm :
      ⟪osContractionSemigroup D hcontr 1 zero_le_one v, osVacuum D⟫_ℂ =
        ⟪v, osContractionSemigroup D hcontr 1 zero_le_one (osVacuum D)⟫_ℂ :=
    osContractionSemigroup_isSymmetric D htrans hcontr 1 zero_le_one v (osVacuum D)
  rw [osContractionSemigroup_vacuum, h_eigen, inner_smul_left] at h_symm
  have h_exp : starRingEnd ℂ (laplaceExp E 1) = (Real.exp (-E) : ℂ) := by
    change star (laplaceExp E ((1 : ℝ) : ℂ)) = _
    rw [← laplaceExp_star, Complex.star_def, Complex.conj_ofReal, laplaceExp_ofReal, neg_one_mul]
  rw [h_exp] at h_symm
  have h_ne : (Real.exp (-E) : ℂ) ≠ 1 := by
    intro h1
    have h_re := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.one_re] at h_re
    have h_lt : Real.exp (-E) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h_sub : ((Real.exp (-E) : ℂ) - 1) * ⟪v, osVacuum D⟫_ℂ = 0 := by
    linear_combination h_symm
  exact (mul_eq_zero.mp h_sub).resolve_left (sub_ne_zero.mpr h_ne)

noncomputable def osSpectralDecompositionOfFiniteDimensional
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (htrans : OSTranslationInvariant D.𝒮)
    (hcontr : OSContractionCondition D)
    [FiniteDimensional ℂ (OSHilbert D)]
    {m : ℕ} (hm : Module.finrank ℂ (OSHilbert D) = m)
    (h_pos_eig : ∀ k : Fin m,
      0 < (osContractionSemigroup_isSymmetric D htrans hcontr 1 zero_le_one).eigenvalues hm k)
    (h_semigroup_pow : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (k : Fin m),
      osContractionSemigroup D hcontr τ hτ
        ((osContractionSemigroup_isSymmetric D htrans hcontr 1 zero_le_one).eigenvectorBasis hm k) =
      laplaceExp
        (-Real.log
          ((osContractionSemigroup_isSymmetric D htrans hcontr 1 zero_le_one).eigenvalues hm k))
        (τ : ℂ) •
        (osContractionSemigroup_isSymmetric D htrans hcontr 1 zero_le_one).eigenvectorBasis hm k)
    (h_comm : ∀ (htrans' : OSTranslationInvariant D.𝒮) (a : Fin 3 → ℝ) (k : Fin m),
      (osSpatialTranslate D htrans' a).comp
        (rankOneProjCLM
          ((osContractionSemigroup_isSymmetric D htrans hcontr 1
            zero_le_one).eigenvectorBasis hm k)) =
      (rankOneProjCLM
        ((osContractionSemigroup_isSymmetric D htrans hcontr 1
          zero_le_one).eigenvectorBasis hm k)).comp
        (osSpatialTranslate D htrans' a)) :
    OSSpectralDecomposition D hcontr m := by
  let hT := osContractionSemigroup_isSymmetric D htrans hcontr 1 zero_le_one
  let b := hT.eigenvectorBasis hm
  let μ := hT.eigenvalues hm
  let E : Fin m → ℝ := fun k => -Real.log (μ k)
  have hμ_le_one : ∀ k : Fin m, μ k ≤ 1 := by
    intro k
    have h_apply := hT.apply_eigenvectorBasis hm k
    have h_norm := norm_osContractionSemigroup_le D hcontr 1 zero_le_one (b k)
    change ‖(osContractionSemigroup D hcontr 1 zero_le_one : OSHilbert D →ₗ[ℂ] OSHilbert D) (b k)‖ ≤
      ‖b k‖ at h_norm
    rw [h_apply, norm_smul, b.norm_eq_one k, mul_one, RCLike.norm_ofReal,
        abs_of_pos (h_pos_eig k)] at h_norm
    exact h_norm
  have hE_nonneg : ∀ k : Fin m, 0 ≤ E k := by
    intro k
    dsimp [E]
    rw [neg_nonneg]
    exact Real.log_nonpos (le_of_lt (h_pos_eig k)) (hμ_le_one k)
  have h_vac_orth : ∀ k : Fin m, E k ≠ 0 → ⟪b k, osVacuum D⟫_ℂ = 0 := by
    intro k hk
    have hE_pos : 0 < E k := lt_of_le_of_ne (hE_nonneg k) (Ne.symm hk)
    exact inner_eigenvector_osVacuum_eq_zero_of_energy_pos D htrans hcontr hE_pos
      (by simpa using h_semigroup_pow 1 zero_le_one k)
  exact osSpectralDecompositionOfOrthonormalEigenbasis D hcontr b E hE_nonneg
    h_semigroup_pow
    (sum_laplaceExp_rankOneProjCLM_vacuum_of_energy_mul_eq_zero D b E h_vac_orth)
    h_comm


def tubeWickTimeDiff (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (i : Fin n) (hi : i.val + 1 < n) : ℂ :=
  -Complex.I * (z ⟨i.val + 1, hi⟩ 0 - z i 0)

@[simp]
lemma re_tubeWickTimeDiff (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (i : Fin n) (hi : i.val + 1 < n) :
    (tubeWickTimeDiff n z i hi).re = (z ⟨i.val + 1, hi⟩ 0 - z i 0).im := by
  unfold tubeWickTimeDiff
  simp [Complex.mul_re]

@[simp]
lemma im_tubeWickTimeDiff (n : ℕ) (z : Fin n → Fin 4 → ℂ)
    (i : Fin n) (hi : i.val + 1 < n) :
    (tubeWickTimeDiff n z i hi).im = -(z ⟨i.val + 1, hi⟩ 0 - z i 0).re := by
  unfold tubeWickTimeDiff
  simp [Complex.mul_im]

@[simp]
theorem tubeWickTimeDiff_add_const (n : ℕ) (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ)
    (i : Fin n) (hi : i.val + 1 < n) :
    tubeWickTimeDiff n (fun k => z k + a) i hi = tubeWickTimeDiff n z i hi := by
  unfold tubeWickTimeDiff
  simp only [Pi.add_apply]
  ring

@[simp]
theorem tubeWickTimeDiff_wickEmbedN (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    tubeWickTimeDiff n (wickEmbedN n x) i hi =
      ((x ⟨i.val + 1, hi⟩ 0 - x i 0 : ℝ) : ℂ) := by
  unfold tubeWickTimeDiff wickEmbedN wickEmbed
  simp only [↓reduceIte, Complex.ofReal_sub]
  calc
    -Complex.I * ((x ⟨i.val + 1, hi⟩ 0 : ℂ) * Complex.I - (x i 0 : ℂ) * Complex.I)
      = ((x ⟨i.val + 1, hi⟩ 0 : ℂ) - (x i 0 : ℂ)) * (-(Complex.I * Complex.I)) := by ring
    _ = (x ⟨i.val + 1, hi⟩ 0 : ℂ) - (x i 0 : ℂ) := by rw [Complex.I_mul_I]; ring

theorem tubeWickTimeDiff_mem_openRightHalfPlane {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) (i : Fin n) (hi : i.val + 1 < n) :
    tubeWickTimeDiff n z i hi ∈ openRightHalfPlane := by
  change 0 < (tubeWickTimeDiff n z i hi).re
  rw [re_tubeWickTimeDiff]
  have h_cone := (hz i hi).1
  change 0 < -((z i - z ⟨i.val + 1, hi⟩) 0).im at h_cone
  simp only [Pi.sub_apply, Complex.sub_im] at h_cone ⊢
  linarith

theorem tubeWickTimeDiff_mem_rightHalfPlane {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) (i : Fin n) (hi : i.val + 1 < n) :
    tubeWickTimeDiff n z i hi ∈ rightHalfPlane := by
  change 0 ≤ (tubeWickTimeDiff n z i hi).re
  exact le_of_lt (tubeWickTimeDiff_mem_openRightHalfPlane hz i hi)

noncomputable def tubeWickTimeDiffCLM (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => tubeWickTimeDiff n z i hi
      map_add' := fun z w => by
        unfold tubeWickTimeDiff
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c z => by
        unfold tubeWickTimeDiff
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp]
lemma tubeWickTimeDiffCLM_apply (n : ℕ) (i : Fin n) (hi : i.val + 1 < n)
    (z : Fin n → Fin 4 → ℂ) :
    tubeWickTimeDiffCLM n i hi z = tubeWickTimeDiff n z i hi := rfl

theorem differentiable_tubeWickTimeDiff (n : ℕ) (i : Fin n) (hi : i.val + 1 < n) :
    Differentiable ℂ (fun z : Fin n → Fin 4 → ℂ => tubeWickTimeDiff n z i hi) :=
  (tubeWickTimeDiffCLM n i hi).differentiable

theorem analyticAt_tubeWickTimeDiff (n : ℕ) (i : Fin n) (hi : i.val + 1 < n)
    (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (fun w : Fin n → Fin 4 → ℂ => tubeWickTimeDiff n w i hi) z :=
  (tubeWickTimeDiffCLM n i hi).analyticAt z

theorem analyticOnNhd_tubeWickTimeDiff (n : ℕ) (i : Fin n) (hi : i.val + 1 < n)
    (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (fun z : Fin n → Fin 4 → ℂ => tubeWickTimeDiff n z i hi) s :=
  fun z _ => analyticAt_tubeWickTimeDiff n i hi z

theorem analyticOn_tubeWickTimeDiff (n : ℕ) (i : Fin n) (hi : i.val + 1 < n)
    (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (fun z : Fin n → Fin 4 → ℂ => tubeWickTimeDiff n z i hi) s :=
  (analyticOnNhd_tubeWickTimeDiff n i hi s).analyticOn

noncomputable def spectralTwoPointTube (E : ℝ) (z : Fin 2 → Fin 4 → ℂ) : ℂ :=
  laplaceExp E (tubeWickTimeDiff 2 z 0 (by decide))

theorem differentiable_spectralTwoPointTube (E : ℝ) :
    Differentiable ℂ (spectralTwoPointTube E) :=
  (differentiable_laplaceExp E).comp (differentiable_tubeWickTimeDiff 2 0 (by decide))

theorem analyticAt_spectralTwoPointTube (E : ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    AnalyticAt ℂ (spectralTwoPointTube E) z :=
  AnalyticAt.comp (g := laplaceExp E)
    (f := fun w : Fin 2 → Fin 4 → ℂ => tubeWickTimeDiff 2 w 0 (by decide))
    (analyticAt_laplaceExp E (tubeWickTimeDiff 2 z 0 (by decide)))
    (analyticAt_tubeWickTimeDiff 2 0 (by decide) z)

theorem analyticOnNhd_spectralTwoPointTube (E : ℝ) (s : Set (Fin 2 → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (spectralTwoPointTube E) s :=
  fun z _ => analyticAt_spectralTwoPointTube E z

theorem analyticOn_spectralTwoPointTube (E : ℝ) (s : Set (Fin 2 → Fin 4 → ℂ)) :
    AnalyticOn ℂ (spectralTwoPointTube E) s :=
  (analyticOnNhd_spectralTwoPointTube E s).analyticOn

@[simp]
theorem spectralTwoPointTube_add_const (E : ℝ) (z : Fin 2 → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    spectralTwoPointTube E (fun k => z k + a) = spectralTwoPointTube E z := by
  unfold spectralTwoPointTube
  rw [tubeWickTimeDiff_add_const]

theorem norm_spectralTwoPointTube_le_one {E : ℝ} (hE : 0 ≤ E)
    {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖spectralTwoPointTube E z‖ ≤ 1 :=
  norm_laplaceExp_le_one hE (tubeWickTimeDiff_mem_rightHalfPlane hz 0 (by decide))

@[simp]
theorem spectralTwoPointTube_wickEmbedN (E : ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    spectralTwoPointTube E (wickEmbedN 2 x) =
      ((Real.exp (-(x 1 0 - x 0 0) * E) : ℝ) : ℂ) := by
  unfold spectralTwoPointTube
  rw [tubeWickTimeDiff_wickEmbedN, laplaceExp_ofReal]
  rfl

def osEuclideanTubeBridgeOfTubeExtension
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (W : WightmanFamily ι) (E : TubeExtension W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x)
    (h_tcov : TubeCovariant R E)
    (h_tpct : TubePCT η R E)
    (h_spec : ZeroMomentumSpectrumCondition W)
    (h_poinc : PoincareCovariant R W)
    (h_loc : WeakLocality η W)
    (h_pos : Positivity S W) :
    OSEuclideanTubeBridge R S η 𝒮 where
  W := W
  E := E
  schwinger_eq := h_schw
  tube_covariant := h_tcov
  tube_pct := h_tpct
  spectrum := h_spec
  poincare := h_poinc
  weakLocality := h_loc
  positivity := h_pos

def vladimirovEuclideanTubeBridge
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W) (hpos : Positivity S W) :
    OSEuclideanTubeBridge R S η (vladimirovSchwinger W) :=
  osEuclideanTubeBridgeOfTubeExtension R S η (vladimirovSchwinger W)
    W (vladimirovTubeExtension R W hspec hP)
    (fun _ _ _ _ => rfl)
    (vladimirov_tubeCovariant R W hspec hP)
    (fun n α z hz => vladimirov_tube_pct_theorem R W hspec hP hloc n z hz α)
    hspec hP hloc hpos

theorem osEuclideanTubeBridge_wightman_unique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (B₁ B₂ : OSEuclideanTubeBridge R S η 𝒮)
    (hrigid : ForwardTubeRigidFromEuclid B₁.E B₂.E) :
    B₁.W = B₂.W := by
  apply wightman_eq_of_schwingerFromTube_eq B₁.E B₂.E hrigid
  intro n α x hx
  rw [← B₁.schwinger_eq n α x hx, ← B₂.schwinger_eq n α x hx]

theorem osEuclideanTubeBridge_tube_unique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (B₁ B₂ : OSEuclideanTubeBridge R S η 𝒮)
    (hrigid : ForwardTubeRigidFromEuclid B₁.E B₂.E)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    B₁.E.H n α z = B₂.E.H n α z := by
  refine hrigid (fun m β x hx => ?_) n α z hz
  rw [← B₁.schwinger_eq m β x hx, ← B₂.schwinger_eq m β x hx]

noncomputable def euclidSpectralTwoPoint (E : ℝ) (x : Fin 2 → Fin 4 → ℝ) : ℂ :=
  laplaceExp E ((x 1 0 - x 0 0 : ℝ) : ℂ)

@[simp]
theorem spectralTwoPointTube_wickEmbedN_eq_euclidSpectralTwoPoint
    (E : ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    spectralTwoPointTube E (wickEmbedN 2 x) = euclidSpectralTwoPoint E x := by
  unfold spectralTwoPointTube euclidSpectralTwoPoint
  rw [tubeWickTimeDiff_wickEmbedN]
  rfl

theorem euclidSpectralTwoPoint_eq_ofReal_exp (E : ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    euclidSpectralTwoPoint E x = ((Real.exp (-(x 1 0 - x 0 0) * E) : ℝ) : ℂ) :=
  laplaceExp_ofReal E (x 1 0 - x 0 0)

@[simp]
theorem euclidSpectralTwoPoint_add_const (E : ℝ) (x : Fin 2 → Fin 4 → ℝ) (a : Fin 4 → ℝ) :
    euclidSpectralTwoPoint E (fun i => x i + a) = euclidSpectralTwoPoint E x := by
  unfold euclidSpectralTwoPoint
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

@[simp]
lemma osConcatPoint_one_one_time_diff (x y : Fin 1 → Fin 4 → ℝ) :
    osConcatPoint 1 1 x y 1 0 - osConcatPoint 1 1 x y 0 0 = x 0 0 + y 0 0 := by
  have h0 : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h1 : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
  rw [h0, h1, osConcatPoint_castAdd, osConcatPoint_natAdd]
  have hrev : Fin.rev (0 : Fin 1) = 0 := rfl
  rw [hrev, euclidTimeReflect_zero_coord]
  ring

theorem euclidSpectralTwoPoint_osConcatPoint_one_one
    (E : ℝ) (x y : Fin 1 → Fin 4 → ℝ) :
    euclidSpectralTwoPoint E (osConcatPoint 1 1 x y) =
      laplaceExp E (x 0 0 : ℂ) * laplaceExp E (y 0 0 : ℂ) := by
  unfold euclidSpectralTwoPoint
  rw [osConcatPoint_one_one_time_diff, Complex.ofReal_add, laplaceExp_add]

theorem euclidSpectralTwoPoint_osConcatPoint_one_one_eq_star_mul
    (E : ℝ) (x y : Fin 1 → Fin 4 → ℝ) :
    euclidSpectralTwoPoint E (osConcatPoint 1 1 x y) =
      star (laplaceExp E (x 0 0 : ℂ)) * laplaceExp E (y 0 0 : ℂ) := by
  rw [euclidSpectralTwoPoint_osConcatPoint_one_one, ← laplaceExp_star]
  congr 2

theorem euclidSpectralTwoPoint_sesquilinear_eq_norm_sq
    (E : ℝ) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ) :
    (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        euclidSpectralTwoPoint E (osConcatPoint 1 1 (x j) (x k))) =
      (‖∑ k : Fin m, c k * laplaceExp E (x k 0 0 : ℂ)‖ ^ 2 : ℂ) := by
  have h_term : ∀ j k : Fin m,
      star (c j) * c k *
        euclidSpectralTwoPoint E (osConcatPoint 1 1 (x j) (x k)) =
      star (c j * laplaceExp E (x j 0 0 : ℂ)) *
        (c k * laplaceExp E (x k 0 0 : ℂ)) := by
    intro j k
    rw [euclidSpectralTwoPoint_osConcatPoint_one_one_eq_star_mul, star_mul']
    ring
  simp_rw [h_term, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  change (starRingEnd ℂ) (∑ k : Fin m, c k * laplaceExp E (x k 0 0 : ℂ)) *
      (∑ k : Fin m, c k * laplaceExp E (x k 0 0 : ℂ)) = _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem euclidSpectralTwoPoint_reflectionPositive
    (E : ℝ) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        euclidSpectralTwoPoint E (osConcatPoint 1 1 (x j) (x k))) := by
  rw [euclidSpectralTwoPoint_sesquilinear_eq_norm_sq]
  have h_re :
      RCLike.re (‖∑ k : Fin m, c k * laplaceExp E (x k 0 0 : ℂ)‖ ^ 2 : ℂ) =
        ‖∑ k : Fin m, c k * laplaceExp E (x k 0 0 : ℂ)‖ ^ 2 := by
    norm_cast
  rw [h_re]
  exact sq_nonneg _

theorem euclidSpectralTwoPoint_timeShift_right
    (E τ : ℝ) (x y : Fin 1 → Fin 4 → ℝ) :
    euclidSpectralTwoPoint E
      (osConcatPoint 1 1 x (fun i => y i + euclidTimeVec τ)) =
      laplaceExp E (τ : ℂ) *
        euclidSpectralTwoPoint E (osConcatPoint 1 1 x y) := by
  rw [euclidSpectralTwoPoint_osConcatPoint_one_one,
      euclidSpectralTwoPoint_osConcatPoint_one_one]
  have hy : (y 0 + euclidTimeVec τ) 0 = y 0 0 + τ := by
    simp [euclidTimeVec]
  rw [hy, Complex.ofReal_add, laplaceExp_add]
  ring

theorem norm_euclidSpectralTwoPoint_timeShift_right
    (E τ : ℝ) (x y : Fin 1 → Fin 4 → ℝ) :
    ‖euclidSpectralTwoPoint E
      (osConcatPoint 1 1 x (fun i => y i + euclidTimeVec τ))‖ =
      Real.exp (-(x 0 0 + y 0 0 + τ) * E) := by
  unfold euclidSpectralTwoPoint
  rw [osConcatPoint_one_one_time_diff]
  have hy : (y 0 + euclidTimeVec τ) 0 = y 0 0 + τ := by
    simp [euclidTimeVec]
  rw [hy, norm_laplaceExp]
  congr 1
  simp only [Complex.ofReal_re]
  ring

theorem tendsto_euclidSpectralTwoPoint_timeShift_atTop_zero
    {E : ℝ} (hE : 0 < E) (x y : Fin 1 → Fin 4 → ℝ) :
    Tendsto
      (fun τ : ℝ =>
        euclidSpectralTwoPoint E
          (osConcatPoint 1 1 x (fun i => y i + euclidTimeVec τ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_euclidSpectralTwoPoint_timeShift_right]
  have h_fac : ∀ τ : ℝ,
      Real.exp (-(x 0 0 + y 0 0 + τ) * E) =
        Real.exp (-(x 0 0 + y 0 0) * E) * Real.exp (τ * (-E)) := by
    intro τ
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h_fac]
  have h_atBot : Tendsto (fun τ : ℝ => τ * (-E)) atTop atBot :=
    Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hE) tendsto_id
  have h_exp : Tendsto (fun τ : ℝ => Real.exp (τ * (-E))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h_atBot
  simpa using h_exp.const_mul (Real.exp (-(x 0 0 + y 0 0) * E))

lemma analyticAt_finset_sum_normed {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset α) {f : α → E → ℂ} {z : E}
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) z) :
    AnalyticAt ℂ (fun w => ∑ a ∈ s, f a w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) z)
  | insert a s ha ih =>
    have h_eq : (fun w : E => ∑ x ∈ insert a s, f x w) =
        fun w : E => f a w + ∑ x ∈ s, f x w := by
      ext w
      exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma analyticAt_finset_prod_normed {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset α) {f : α → E → ℂ} {z : E}
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) z) :
    AnalyticAt ℂ (fun w => ∏ a ∈ s, f a w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (1 : ℂ)) z)
  | insert a s ha ih =>
    have h_eq : (fun w : E => ∏ x ∈ insert a s, f x w) =
        fun w : E => f a w * ∏ x ∈ s, f x w := by
      ext w
      exact Finset.prod_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma fin_sub_one_lt {n : ℕ} (i : Fin (n - 1)) : i.val < n := by
  have := i.isLt
  omega

lemma fin_sub_one_add_one_lt {n : ℕ} (i : Fin (n - 1)) : i.val + 1 < n := by
  have := i.isLt
  omega

lemma fin_sub_one_succ_lt {n : ℕ} (i : Fin (n - 1)) :
    (⟨i.val, fin_sub_one_lt i⟩ : Fin n).val + 1 < n :=
  fin_sub_one_add_one_lt i

noncomputable def spectralMultiPointTube (n : ℕ) (E : Fin (n - 1) → ℝ)
    (z : Fin n → Fin 4 → ℂ) : ℂ :=
  ∏ i : Fin (n - 1),
    laplaceExp (E i)
      (tubeWickTimeDiff n z ⟨i.val, fin_sub_one_lt i⟩ (fin_sub_one_succ_lt i))

noncomputable def euclidSpectralMultiPoint (n : ℕ) (E : Fin (n - 1) → ℝ)
    (x : Fin n → Fin 4 → ℝ) : ℂ :=
  ∏ i : Fin (n - 1),
    laplaceExp (E i)
      ((x ⟨i.val + 1, fin_sub_one_add_one_lt i⟩ 0 -
        x ⟨i.val, fin_sub_one_lt i⟩ 0 : ℝ) : ℂ)

@[simp]
theorem spectralMultiPointTube_zero (E : Fin 0 → ℝ) (z : Fin 0 → Fin 4 → ℂ) :
    spectralMultiPointTube 0 E z = 1 := by
  simp [spectralMultiPointTube]

@[simp]
theorem spectralMultiPointTube_one (E : Fin 0 → ℝ) (z : Fin 1 → Fin 4 → ℂ) :
    spectralMultiPointTube 1 E z = 1 := by
  simp [spectralMultiPointTube]

@[simp]
theorem spectralMultiPointTube_two_eq_spectralTwoPointTube
    (E : Fin 1 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    spectralMultiPointTube 2 E z = spectralTwoPointTube (E 0) z := by
  simp [spectralMultiPointTube, spectralTwoPointTube]

@[simp]
theorem euclidSpectralMultiPoint_two_eq_euclidSpectralTwoPoint
    (E : Fin 1 → ℝ) (x : Fin 2 → Fin 4 → ℝ) :
    euclidSpectralMultiPoint 2 E x = euclidSpectralTwoPoint (E 0) x := by
  simp [euclidSpectralMultiPoint, euclidSpectralTwoPoint]

theorem differentiable_spectralMultiPointTube (n : ℕ) (E : Fin (n - 1) → ℝ) :
    Differentiable ℂ (spectralMultiPointTube n E) := by
  unfold spectralMultiPointTube
  have h_term : ∀ i : Fin (n - 1),
      Differentiable ℂ (fun z : Fin n → Fin 4 → ℂ =>
        laplaceExp (E i)
          (tubeWickTimeDiff n z ⟨i.val, fin_sub_one_lt i⟩
            (fin_sub_one_succ_lt i))) :=
    fun i => (differentiable_laplaceExp (E i)).comp
      (differentiable_tubeWickTimeDiff n ⟨i.val, fin_sub_one_lt i⟩
        (fin_sub_one_succ_lt i))
  fun_prop

theorem analyticAt_spectralMultiPointTube (n : ℕ) (E : Fin (n - 1) → ℝ)
    (z : Fin n → Fin 4 → ℂ) :
    AnalyticAt ℂ (spectralMultiPointTube n E) z := by
  unfold spectralMultiPointTube
  refine analyticAt_finset_prod_normed Finset.univ (fun i _ => ?_)
  exact AnalyticAt.comp (g := laplaceExp (E i))
    (f := fun w : Fin n → Fin 4 → ℂ =>
      tubeWickTimeDiff n w ⟨i.val, fin_sub_one_lt i⟩ (fin_sub_one_succ_lt i))
    (analyticAt_laplaceExp (E i)
      (tubeWickTimeDiff n z ⟨i.val, fin_sub_one_lt i⟩ (fin_sub_one_succ_lt i)))
    (analyticAt_tubeWickTimeDiff n ⟨i.val, fin_sub_one_lt i⟩
      (fin_sub_one_succ_lt i) z)

theorem analyticOnNhd_spectralMultiPointTube (n : ℕ) (E : Fin (n - 1) → ℝ)
    (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (spectralMultiPointTube n E) s :=
  fun z _ => analyticAt_spectralMultiPointTube n E z

theorem analyticOn_spectralMultiPointTube (n : ℕ) (E : Fin (n - 1) → ℝ)
    (s : Set (Fin n → Fin 4 → ℂ)) :
    AnalyticOn ℂ (spectralMultiPointTube n E) s :=
  (analyticOnNhd_spectralMultiPointTube n E s).analyticOn

@[simp]
theorem spectralMultiPointTube_add_const (n : ℕ) (E : Fin (n - 1) → ℝ)
    (z : Fin n → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    spectralMultiPointTube n E (fun k => z k + a) = spectralMultiPointTube n E z := by
  unfold spectralMultiPointTube
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [tubeWickTimeDiff_add_const]

@[simp]
theorem euclidSpectralMultiPoint_add_const (n : ℕ) (E : Fin (n - 1) → ℝ)
    (x : Fin n → Fin 4 → ℝ) (a : Fin 4 → ℝ) :
    euclidSpectralMultiPoint n E (fun k => x k + a) = euclidSpectralMultiPoint n E x := by
  unfold euclidSpectralMultiPoint
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 2
  simp only [Pi.add_apply]
  ring

theorem norm_spectralMultiPointTube_le_one {n : ℕ} {E : Fin (n - 1) → ℝ}
    (hE : ∀ i : Fin (n - 1), 0 ≤ E i)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    ‖spectralMultiPointTube n E z‖ ≤ 1 := by
  unfold spectralMultiPointTube
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  exact norm_laplaceExp_le_one (hE i)
    (tubeWickTimeDiff_mem_rightHalfPlane hz ⟨i.val, fin_sub_one_lt i⟩
      (fin_sub_one_succ_lt i))

@[simp]
theorem spectralMultiPointTube_wickEmbedN (n : ℕ) (E : Fin (n - 1) → ℝ)
    (x : Fin n → Fin 4 → ℝ) :
    spectralMultiPointTube n E (wickEmbedN n x) = euclidSpectralMultiPoint n E x := by
  unfold spectralMultiPointTube euclidSpectralMultiPoint
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [tubeWickTimeDiff_wickEmbedN]

def osIndexedBaseConfig (j : ℕ) (α : Fin j → ι) : OSConfig ι :=
  ⟨j, (α, ⟨euclidOrderedBasePoint j, euclidOrderedBasePoint_mem_posOrderedEuclidN j⟩)⟩

noncomputable def osBorchersVector {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (N : ℕ)
    (u : ∀ j : ℕ, (Fin j → ι) → ℂ) : OSHilbert D :=
  ∑ j ∈ Finset.range (N + 1), ∑ α : Fin j → ι,
    u j α • osBasis D (osIndexedBaseConfig j α)

noncomputable def osWavepacketVector {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (N : ℕ)
    (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) : OSHilbert D :=
  osBorchersVector D N (fun j α => ∫ x : Fin j → Fin 4 → ℝ, F j α x)

theorem inner_osBorchersVector_eq_vladimirovSesquilinear
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (hD : D.𝒮 = vladimirovSchwinger W) (N : ℕ)
    (u v : ∀ j : ℕ, (Fin j → ι) → ℂ) :
    ⟪osBorchersVector D N u, osBorchersVector D N v⟫_ℂ =
      vladimirovSesquilinear S W N u v := by
  unfold osBorchersVector vladimirovSesquilinear
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun α' _ => ?_)
  rw [inner_smul_left, inner_smul_right, inner_osBasis, hD,
      osKernel_vladimirovSchwinger S hspec, ← Complex.star_def]
  dsimp [osIndexedBaseConfig]
  ring

theorem norm_sq_osBorchersVector_eq_vladimirovSesquilinear
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (hD : D.𝒮 = vladimirovSchwinger W) (N : ℕ)
    (u : ∀ j : ℕ, (Fin j → ι) → ℂ) :
    (‖osBorchersVector D N u‖ ^ 2 : ℂ) =
      vladimirovSesquilinear S W N u u :=
  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (osBorchersVector D N u)).symm.trans
    (inner_osBorchersVector_eq_vladimirovSesquilinear D hspec hD N u u)

theorem wightmanSesquilinear_eq_vladimirovSesquilinear
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    (W : WightmanFamily ι) (hspec : ZeroMomentumSpectrumCondition W) (N : ℕ)
    (F F' : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F' k α' (fun i => x (Fin.natAdd j i))) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      vladimirovSesquilinear S W N
        (fun j α => ∫ y : Fin j → Fin 4 → ℝ, F j α y)
        (fun k α' => ∫ z : Fin k → Fin 4 → ℝ, F' k α' z) := by
  unfold vladimirovSesquilinear vladimirovKernel
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun α _ => ?_)
  refine Finset.sum_congr rfl (fun α' _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [W_n_eq_vladimirov_H_zero_mul_integral hspec (j + k)
      (Fin.append (β ∘ Fin.rev) α') (G j k α α')]
  have h_int : (∫ x : Fin (j + k) → Fin 4 → ℝ, G j k α α' x) =
      star (∫ y : Fin j → Fin 4 → ℝ, F j α y) *
        (∫ z : Fin k → Fin 4 → ℝ, F' k α' z) := by
    have h_fun : (fun x : Fin (j + k) → Fin 4 → ℝ => G j k α α' x) =
        fun x => ((fun y => (starRingEnd ℂ) (F j α y))
          (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          ((fun z => F' k α' z) (fun i => x (Fin.natAdd j i))) := by
      ext x
      exact hG j k α α' x
    rw [h_fun, integral_split_rev_mul j k
        (fun y => (starRingEnd ℂ) (F j α y)) (fun z => F' k α' z),
        integral_conj, ← Complex.star_def]
  rw [h_int]
  ring

theorem wightmanSesquilinear_eq_inner_osWavepacketVector
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (hD : D.𝒮 = vladimirovSchwinger W) (N : ℕ)
    (F F' : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F' k α' (fun i => x (Fin.natAdd j i))) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      ⟪osWavepacketVector D N F, osWavepacketVector D N F'⟫_ℂ := by
  rw [wightmanSesquilinear_eq_vladimirovSesquilinear S W hspec N F F' G hG,
      osWavepacketVector, osWavepacketVector,
      inner_osBorchersVector_eq_vladimirovSesquilinear D hspec hD N]

theorem wightmanSesquilinear_diag_eq_norm_sq_osWavepacketVector
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (hD : D.𝒮 = vladimirovSchwinger W) (N : ℕ)
    (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F k α' (fun i => x (Fin.natAdd j i))) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      (‖osWavepacketVector D N F‖ ^ 2 : ℂ) :=
  (wightmanSesquilinear_eq_inner_osWavepacketVector D hspec hD N F F G hG).trans
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (osWavepacketVector D N F))

namespace OSSpectralDecomposition

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}

noncomputable def twoPointTubePropagator (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) : ℂ :=
  spec.entirePropagator htrans Ψ Φ (tubeWickTimeDiff 2 z 0 (by decide)) a

theorem twoPointTubePropagator_eq_sum_spectralTwoPointTube
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    spec.twoPointTubePropagator htrans Ψ Φ a z =
      ∑ k : Fin m,
        spectralTwoPointTube (spec.E k) z *
          ⟪Ψ, spec.P k (osSpatialTranslate D htrans a Φ)⟫_ℂ :=
  spec.entirePropagator_eq_sum htrans Ψ Φ (tubeWickTimeDiff 2 z 0 (by decide)) a

theorem differentiable_twoPointTubePropagator
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (a : Fin 3 → ℝ) :
    Differentiable ℂ (spec.twoPointTubePropagator htrans Ψ Φ a) :=
  (spec.differentiable_entirePropagator htrans Ψ Φ a).comp
    (differentiable_tubeWickTimeDiff 2 0 (by decide))

theorem analyticAt_twoPointTubePropagator
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    AnalyticAt ℂ (spec.twoPointTubePropagator htrans Ψ Φ a) z :=
  AnalyticAt.comp
    (g := fun w : ℂ => spec.entirePropagator htrans Ψ Φ w a)
    (f := fun w : Fin 2 → Fin 4 → ℂ => tubeWickTimeDiff 2 w 0 (by decide))
    ((spec.differentiable_entirePropagator htrans Ψ Φ a).analyticAt
      (tubeWickTimeDiff 2 z 0 (by decide)))
    (analyticAt_tubeWickTimeDiff 2 0 (by decide) z)

theorem analyticOnNhd_twoPointTubePropagator
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) (s : Set (Fin 2 → Fin 4 → ℂ)) :
    AnalyticOnNhd ℂ (spec.twoPointTubePropagator htrans Ψ Φ a) s :=
  fun z _ => spec.analyticAt_twoPointTubePropagator htrans Ψ Φ a z

theorem analyticOn_twoPointTubePropagator
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) (s : Set (Fin 2 → Fin 4 → ℂ)) :
    AnalyticOn ℂ (spec.twoPointTubePropagator htrans Ψ Φ a) s :=
  (spec.analyticOnNhd_twoPointTubePropagator htrans Ψ Φ a s).analyticOn

@[simp]
theorem twoPointTubePropagator_add_const
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) (b : Fin 4 → ℂ) :
    spec.twoPointTubePropagator htrans Ψ Φ a (fun i => z i + b) =
      spec.twoPointTubePropagator htrans Ψ Φ a z := by
  unfold twoPointTubePropagator
  rw [tubeWickTimeDiff_add_const]

theorem twoPointTubePropagator_eq_osComplexPropagator
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    spec.twoPointTubePropagator htrans Ψ Φ a z =
      osComplexPropagator spec.toOSHolomorphicSemigroup htrans Ψ Φ
        (tubeWickTimeDiff 2 z 0 (by decide))
        (tubeWickTimeDiff_mem_rightHalfPlane hz 0 (by decide)) a :=
  rfl

theorem norm_twoPointTubePropagator_le
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖spec.twoPointTubePropagator htrans Ψ Φ a z‖ ≤ ‖Ψ‖ * ‖Φ‖ := by
  rw [spec.twoPointTubePropagator_eq_osComplexPropagator htrans Ψ Φ a hz]
  exact norm_osComplexPropagator_le spec.toOSHolomorphicSemigroup htrans Ψ Φ
    (tubeWickTimeDiff 2 z 0 (by decide))
    (tubeWickTimeDiff_mem_rightHalfPlane hz 0 (by decide)) a

theorem twoPointTubePropagator_wickEmbedN_eq_osComplexPropagator
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (a : Fin 3 → ℝ) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    spec.twoPointTubePropagator htrans Ψ Φ a (wickEmbedN 2 x) =
      osComplexPropagator spec.toOSHolomorphicSemigroup htrans Ψ Φ
        ((x 1 0 - x 0 0 : ℝ) : ℂ)
        (ofReal_mem_rightHalfPlane (sub_nonneg.mpr (le_of_lt (hx 0 (by decide))))) a := by
  unfold twoPointTubePropagator
  rw [tubeWickTimeDiff_wickEmbedN]
  rfl

theorem twoPointTubePropagator_oneParticle_wickEmbedN_eq_schwinger
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮)
    (α₀ α₁ : ι) (x₀ y₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (hy₀ : 0 < y₀ 0)
    (a : Fin 3 → ℝ) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    spec.twoPointTubePropagator htrans
      (osOneParticleState D α₀ x₀ hx₀)
      (osOneParticleState D α₁ y₀ hy₀)
      a (wickEmbedN 2 x) =
      ∑ β₀ : ι, S.C α₀ β₀ *
        D.𝒮 2 (osConcatIdx 1 1 (fun _ => β₀) (fun _ => α₁))
          (osConcatPoint 1 1 (fun _ => x₀)
            (fun _ => y₀ + euclidSpatialVec a + euclidTimeVec (x 1 0 - x 0 0))) := by
  rw [spec.twoPointTubePropagator_wickEmbedN_eq_osComplexPropagator htrans _ _ a hx]
  exact osComplexPropagator_real_oneParticle_eq_schwinger_twoPoint
    spec.toOSHolomorphicSemigroup htrans α₀ α₁ x₀ y₀ hx₀ hy₀
    (x 1 0 - x 0 0) (sub_nonneg.mpr (le_of_lt (hx 0 (by decide)))) a

end OSSpectralDecomposition

theorem osKernel_eq_vladimirovKernel_of_schwinger_eq
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {𝒮 : SchwingerFamily ι} {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger W n α x)
    (A B : OSConfig ι) :
    osKernel S 𝒮 A B = vladimirovKernel S W A.1 B.1 A.2.1 B.2.1 := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  dsimp [osKernel]
  have h_eq : ∀ β : Fin j → ι,
      𝒮 (j + k) (osConcatIdx j k β α') (osConcatPoint j k x y) =
        vladimirovSchwinger W (j + k) (osConcatIdx j k β α') (osConcatPoint j k x y) :=
    fun β => h_schw (j + k) (osConcatIdx j k β α') (osConcatPoint j k x y)
      (osConcatPoint_mem_orderedEuclidN j k hx hy)
  simp_rw [h_eq]
  exact osKernel_vladimirovSchwinger S hspec ⟨j, α, x, hx⟩ ⟨k, α', y, hy⟩

theorem inner_osBorchersVector_eq_vladimirovSesquilinear_of_schwinger_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (N : ℕ) (u v : ∀ j : ℕ, (Fin j → ι) → ℂ) :
    ⟪osBorchersVector D N u, osBorchersVector D N v⟫_ℂ =
      vladimirovSesquilinear S W N u v := by
  unfold osBorchersVector vladimirovSesquilinear
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun α' _ => ?_)
  rw [inner_smul_left, inner_smul_right, inner_osBasis,
      osKernel_eq_vladimirovKernel_of_schwinger_eq S hspec h_schw, ← Complex.star_def]
  dsimp [osIndexedBaseConfig]
  ring

theorem wightmanSesquilinear_diag_eq_norm_sq_osWavepacketVector_of_schwinger_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x)
    (N : ℕ)
    (F : ∀ j : ℕ, (Fin j → ι) → SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (G : ∀ j k : ℕ, (Fin j → ι) → (Fin k → ι) →
      SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ j k α α' (x : Fin (j + k) → Fin 4 → ℝ),
      G j k α α' x =
        (starRingEnd ℂ) (F j α (fun i => x (Fin.castAdd k (Fin.rev i)))) *
          F k α' (fun i => x (Fin.natAdd j i))) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
      ∑ α : Fin j → ι, ∑ α' : Fin k → ι, ∑ β : Fin j → ι,
        (∏ i : Fin j, S.C (α i) (β i)) *
          W (j + k) (Fin.append (β ∘ Fin.rev) α') (G j k α α')) =
      (‖osWavepacketVector D N F‖ ^ 2 : ℂ) := by
  rw [wightmanSesquilinear_eq_vladimirovSesquilinear S W hspec N F F G hG,
      osWavepacketVector,
      ← inner_osBorchersVector_eq_vladimirovSesquilinear_of_schwinger_eq D hspec h_schw N]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (osWavepacketVector D N F)

theorem positivity_of_schwinger_eq_vladimirovSchwinger
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    Positivity S W := by
  intro N F G hG
  rw [wightmanSesquilinear_diag_eq_norm_sq_osWavepacketVector_of_schwinger_eq
      D hspec h_schw N F G hG]
  have h_nonneg : 0 ≤ ‖osWavepacketVector D N F‖ ^ 2 := sq_nonneg _
  exact_mod_cast h_nonneg

theorem positivity_of_osReflectionPositiveData
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) {W : WightmanFamily ι}
    (hspec : ZeroMomentumSpectrumCondition W) (hD : D.𝒮 = vladimirovSchwinger W) :
    Positivity S W :=
  positivity_of_schwinger_eq_vladimirovSchwinger D hspec (fun n α x _ => by rw [hD])

def vladimirovEuclideanTubeBridgeOfOSData
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (D : OSReflectionPositiveData R S) (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = vladimirovSchwinger W n α x) :
    OSEuclideanTubeBridge R S η D.𝒮 :=
  osEuclideanTubeBridgeOfTubeExtension R S η D.𝒮
    W (vladimirovTubeExtension R W hspec hP)
    h_schw
    (vladimirov_tubeCovariant R W hspec hP)
    (fun n α z hz => vladimirov_tube_pct_theorem R W hspec hP hloc n z hz α)
    hspec hP hloc
    (positivity_of_schwinger_eq_vladimirovSchwinger D hspec h_schw)

def vladimirovOSReconstructionOfOSReflectionPositive
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (W : WightmanFamily ι) {η : ℂ}
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W)
    (hloc : WeakLocality η W)
    (hherm : TubeWickHermiticity S (vladimirovTubeExtension R W hspec hP))
    (hrp : OSReflectionPositive S (vladimirovSchwinger W))
    (hcontr : OSContractionCondition
      { 𝒮 := vladimirovSchwinger W
        hermiticity := schwingerFromTube_os_hermiticity S _ hherm
        positivity := hrp })
    (ℰ : OSHolomorphicSemigroup
      { 𝒮 := vladimirovSchwinger W
        hermiticity := schwingerFromTube_os_hermiticity S _ hherm
        positivity := hrp }
      hcontr) :
    OSReconstructedWightman R S η (vladimirovSchwinger W) :=
  vladimirovOSReconstruction R S W hspec hP hloc
    (positivity_of_osReflectionPositiveData
      { 𝒮 := vladimirovSchwinger W
        hermiticity := schwingerFromTube_os_hermiticity S _ hherm
        positivity := hrp }
      hspec rfl)
    hherm hrp hcontr ℰ

def vladimirovOSReconstructedWightmanOfTimeCluster
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (W : WightmanFamily ι)
    (hspec : ZeroMomentumSpectrumCondition W) (hP : PoincareCovariant R W) (hloc : WeakLocality η W)
    (h_schw : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = vladimirovSchwinger W n α x) :
    OSReconstructedWightman R S η 𝒮 :=
  osReconstructedWightmanOfTimeCluster R S η 𝒮 hOS hcluster ℰ
    (vladimirovEuclideanTubeBridgeOfOSData R S hOS.toReflectionPositiveData
      W hspec hP hloc h_schw)

lemma integral_fintype_count {A E : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : A → E) :
    (∫ a : A, f a ∂Measure.count) = ∑ a : A, f a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [Measure.real]

noncomputable def measureKallenLehmannTube
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (z : Fin 2 → Fin 4 → ℂ) : ℂ :=
  ∫ a : A, (w a : ℂ) * spectralTwoPointTube (E a) z ∂μ

noncomputable def measureKallenLehmannEuclid
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (x : Fin 2 → Fin 4 → ℝ) : ℂ :=
  ∫ a : A, (w a : ℂ) * euclidSpectralTwoPoint (E a) x ∂μ

@[simp]
theorem measureKallenLehmannTube_wickEmbedN
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (x : Fin 2 → Fin 4 → ℝ) :
    measureKallenLehmannTube μ w E (wickEmbedN 2 x) =
      measureKallenLehmannEuclid μ w E x := by
  unfold measureKallenLehmannTube measureKallenLehmannEuclid
  simp_rw [spectralTwoPointTube_wickEmbedN_eq_euclidSpectralTwoPoint]

@[simp]
theorem measureKallenLehmannTube_add_const
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (z : Fin 2 → Fin 4 → ℂ) (b : Fin 4 → ℂ) :
    measureKallenLehmannTube μ w E (fun i => z i + b) =
      measureKallenLehmannTube μ w E z := by
  unfold measureKallenLehmannTube
  simp_rw [spectralTwoPointTube_add_const]

@[simp]
theorem measureKallenLehmannEuclid_add_const
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (x : Fin 2 → Fin 4 → ℝ) (b : Fin 4 → ℝ) :
    measureKallenLehmannEuclid μ w E (fun i => x i + b) =
      measureKallenLehmannEuclid μ w E x := by
  unfold measureKallenLehmannEuclid
  simp_rw [euclidSpectralTwoPoint_add_const]

theorem norm_measureKallenLehmannTube_le_integral_norm
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (w E : A → ℝ)
    (z : Fin 2 → Fin 4 → ℂ) :
    ‖measureKallenLehmannTube μ w E z‖ ≤
      ∫ a : A, ‖(w a : ℂ) * spectralTwoPointTube (E a) z‖ ∂μ :=
  norm_integral_le_integral_norm _

theorem norm_measureKallenLehmannTube_integrand_le
    {A : Type*} {w E : A → ℝ} {a : A} (hw : 0 ≤ w a) (hE : 0 ≤ E a)
    {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖(w a : ℂ) * spectralTwoPointTube (E a) z‖ ≤ w a := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  have h_le := norm_spectralTwoPointTube_le_one hE hz
  nlinarith

theorem norm_measureKallenLehmannTube_le_integral
    {A : Type*} [MeasurableSpace A] (μ : Measure A) {w E : A → ℝ}
    (hw_int : Integrable w μ)
    (hw : ∀ a : A, 0 ≤ w a) (hE : ∀ a : A, 0 ≤ E a)
    {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖measureKallenLehmannTube μ w E z‖ ≤ ∫ a : A, w a ∂μ := by
  by_cases h_int :
      Integrable (fun a : A => (w a : ℂ) * spectralTwoPointTube (E a) z) μ
  · refine (norm_measureKallenLehmannTube_le_integral_norm μ w E z).trans ?_
    exact integral_mono h_int.norm hw_int
      (fun a => norm_measureKallenLehmannTube_integrand_le (hw a) (hE a) hz)
  · unfold measureKallenLehmannTube
    rw [integral_undef h_int, norm_zero]
    exact integral_nonneg hw

theorem measureKallenLehmannEuclid_sesquilinear_integrand_eq
    {A : Type*} (w E : A → ℝ) (a : A)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ) :
    (∑ j : Fin m, ∑ k : Fin m,
      (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)))) =
      (w a : ℂ) *
        (‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 : ℂ) := by
  simp_rw [← Finset.mul_sum]
  rw [euclidSpectralTwoPoint_sesquilinear_eq_norm_sq]

theorem measureKallenLehmannEuclid_sesquilinear_eq_integral
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (w E : A → ℝ) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ)
    (hint : ∀ j k : Fin m,
      Integrable (fun a : A =>
        (w a : ℂ) * euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) μ) :
    (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        measureKallenLehmannEuclid μ w E (osConcatPoint 1 1 (x j) (x k))) =
      ∫ a : A, (w a : ℂ) *
        (‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 : ℂ) ∂μ := by
  unfold measureKallenLehmannEuclid
  have h_pull : ∀ j k : Fin m,
      star (c j) * c k *
        (∫ a : A, (w a : ℂ) *
          euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)) ∂μ) =
      ∫ a : A, (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) ∂μ := by
    intro j k
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
    dsimp
    ring
  simp_rw [h_pull]
  have h_sum_k : ∀ j : Fin m,
      (∑ k : Fin m, ∫ a : A, (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) ∂μ) =
      ∫ a : A, ∑ k : Fin m, (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) ∂μ := by
    intro j
    rw [← integral_finsetSum]
    intro k _
    have h_eq : (fun a : A => (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)))) =
      (fun a : A => (star (c j) * c k) * ((w a : ℂ) *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)))) := by
      ext a
      ring
    rw [h_eq]
    exact (hint j k).const_mul (star (c j) * c k)
  simp_rw [h_sum_k]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
    exact measureKallenLehmannEuclid_sesquilinear_integrand_eq w E a m c x
  · intro j _
    refine integrable_finsetSum _ (fun k _ => ?_)
    have h_eq : (fun a : A => (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)))) =
      (fun a : A => (star (c j) * c k) * ((w a : ℂ) *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)))) := by
      ext a
      ring
    rw [h_eq]
    exact (hint j k).const_mul (star (c j) * c k)

theorem measureKallenLehmannEuclid_reflectionPositive
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {w : A → ℝ} (hw : ∀ a : A, 0 ≤ w a) (E : A → ℝ)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ)
    (hint : ∀ j k : Fin m,
      Integrable (fun a : A =>
        (w a : ℂ) * euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) μ) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        measureKallenLehmannEuclid μ w E (osConcatPoint 1 1 (x j) (x k))) := by
  rw [measureKallenLehmannEuclid_sesquilinear_eq_integral μ w E m c x hint,
      ← integral_re]
  · refine integral_nonneg (fun a => ?_)
    have h_re :
        RCLike.re ((w a : ℂ) *
          (‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 : ℂ)) =
          w a * ‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 := by
      change ((w a : ℂ) *
        ((‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ : ℂ) ^ 2)).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h_re]
    exact mul_nonneg (hw a) (sq_nonneg _)
  · have h_eq : (fun a : A => (w a : ℂ) *
        (‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 : ℂ)) =
      (fun a : A => ∑ j : Fin m, ∑ k : Fin m,
        (star (c j) * c k) * ((w a : ℂ) *
          euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k)))) := by
      ext a
      rw [← measureKallenLehmannEuclid_sesquilinear_integrand_eq]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
      ring
    rw [h_eq]
    exact integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => (hint j k).const_mul (star (c j) * c k)))

theorem measureKallenLehmannEuclid_sesquilinear_eq_of_fintype
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (w E : A → ℝ) (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ) :
    (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        measureKallenLehmannEuclid Measure.count w E (osConcatPoint 1 1 (x j) (x k))) =
      ∑ a : A, (w a : ℂ) *
        (‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 : ℂ) := by
  unfold measureKallenLehmannEuclid
  simp_rw [integral_fintype_count, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  have h_pull : ∀ j k : Fin m,
      star (c j) * c k * ((w a : ℂ) *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) =
      (w a : ℂ) * (star (c j) * c k *
        euclidSpectralTwoPoint (E a) (osConcatPoint 1 1 (x j) (x k))) := by
    intro j k
    ring
  simp_rw [h_pull]
  exact measureKallenLehmannEuclid_sesquilinear_integrand_eq w E a m c x

theorem measureKallenLehmannEuclid_reflectionPositive_of_finite
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {w : A → ℝ} (hw : ∀ a : A, 0 ≤ w a) (E : A → ℝ)
    (m : ℕ) (c : Fin m → ℂ) (x : Fin m → Fin 1 → Fin 4 → ℝ) :
    0 ≤ RCLike.re (∑ j : Fin m, ∑ k : Fin m,
      star (c j) * c k *
        measureKallenLehmannEuclid Measure.count w E (osConcatPoint 1 1 (x j) (x k))) := by
  cases nonempty_fintype A
  rw [measureKallenLehmannEuclid_sesquilinear_eq_of_fintype, map_sum]
  refine Finset.sum_nonneg (fun a _ => ?_)
  have h_re :
      RCLike.re ((w a : ℂ) *
        (‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 : ℂ)) =
        w a * ‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ ^ 2 := by
    change ((w a : ℂ) *
      ((‖∑ k : Fin m, c k * laplaceExp (E a) (x k 0 0 : ℂ)‖ : ℂ) ^ 2)).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h_re]
  exact mul_nonneg (hw a) (sq_nonneg _)

structure OSSpectralMeasure {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (D : OSReflectionPositiveData R S) (hcontr : OSContractionCondition D)
    (A : Type*) [MeasurableSpace A] where
  μ : Measure A
  E : A → ℝ
  energy_nonneg : ∀ a : A, 0 ≤ E a
  P : A → (OSHilbert D →L[ℂ] OSHilbert D)
  proj_selfAdjoint : ∀ (a : A) (x y : OSHilbert D),
    ⟪P a x, y⟫_ℂ = ⟪x, P a y⟫_ℂ
  proj_idem : ∀ (a : A) (x : OSHilbert D),
    P a (P a x) = P a x
  integrable_norm_sq : ∀ x : OSHilbert D,
    Integrable (fun a : A => ‖P a x‖ ^ 2) μ
  norm_sq_eq_integral : ∀ x : OSHilbert D,
    ‖x‖ ^ 2 = ∫ a : A, ‖P a x‖ ^ 2 ∂μ
  semigroup_inner_eq : ∀ (τ : ℝ) (hτ : 0 ≤ τ) (x y : OSHilbert D),
    ⟪x, osContractionSemigroup D hcontr τ hτ y⟫_ℂ =
      ∫ a : A, laplaceExp (E a) (τ : ℂ) * ⟪x, P a y⟫_ℂ ∂μ
  comm_spatial : ∀ (htrans : OSTranslationInvariant D.𝒮) (b : Fin 3 → ℝ) (a : A),
    (osSpatialTranslate D htrans b).comp (P a) =
      (P a).comp (osSpatialTranslate D htrans b)

namespace OSSpectralMeasure

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
  {A : Type*} [MeasurableSpace A]

theorem inner_proj_self_eq_norm_sq (M : OSSpectralMeasure D hcontr A)
    (a : A) (x : OSHilbert D) :
    ⟪x, M.P a x⟫_ℂ = (‖M.P a x‖ ^ 2 : ℂ) := by
  conv_lhs => rw [← M.proj_idem a x]
  rw [← M.proj_selfAdjoint a x (M.P a x)]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (M.P a x)

noncomputable def propagator (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (z : ℂ) (b : Fin 3 → ℝ) : ℂ :=
  ∫ a : A, laplaceExp (M.E a) z * ⟪Ψ, M.P a (osSpatialTranslate D htrans b Φ)⟫_ℂ ∂M.μ

noncomputable def twoPointTubePropagator (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) : ℂ :=
  M.propagator htrans Ψ Φ (tubeWickTimeDiff 2 z 0 (by decide)) b

theorem twoPointTubePropagator_eq_integral_spectralTwoPointTube
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    M.twoPointTubePropagator htrans Ψ Φ b z =
      ∫ a : A,
        spectralTwoPointTube (M.E a) z *
          ⟪Ψ, M.P a (osSpatialTranslate D htrans b Φ)⟫_ℂ ∂M.μ :=
  rfl

@[simp]
theorem twoPointTubePropagator_add_const
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) (c : Fin 4 → ℂ) :
    M.twoPointTubePropagator htrans Ψ Φ b (fun i => z i + c) =
      M.twoPointTubePropagator htrans Ψ Φ b z := by
  unfold twoPointTubePropagator
  rw [tubeWickTimeDiff_add_const]

theorem twoPointTubePropagator_diag_zero_eq_measureKallenLehmannTube
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ : OSHilbert D)
    (z : Fin 2 → Fin 4 → ℂ) :
    M.twoPointTubePropagator htrans Ψ Ψ 0 z =
      measureKallenLehmannTube M.μ (fun a => ‖M.P a Ψ‖ ^ 2) M.E z := by
  unfold twoPointTubePropagator propagator measureKallenLehmannTube
  refine integral_congr_ae (Filter.Eventually.of_forall (fun a => ?_))
  dsimp
  rw [osSpatialTranslate_zero, ContinuousLinearMap.id_apply,
      M.inner_proj_self_eq_norm_sq a Ψ, ← Complex.ofReal_pow, mul_comm]
  rfl

theorem norm_twoPointTubePropagator_diag_zero_le_norm_sq
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ : OSHilbert D)
    {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖M.twoPointTubePropagator htrans Ψ Ψ 0 z‖ ≤ ‖Ψ‖ ^ 2 := by
  rw [M.twoPointTubePropagator_diag_zero_eq_measureKallenLehmannTube htrans Ψ z,
      M.norm_sq_eq_integral Ψ]
  exact norm_measureKallenLehmannTube_le_integral M.μ
    (M.integrable_norm_sq Ψ) (fun a => sq_nonneg _) M.energy_nonneg hz

theorem twoPointTubePropagator_wickEmbedN_eq_osContractionSemigroup
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (b : Fin 3 → ℝ) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    M.twoPointTubePropagator htrans Ψ Φ b (wickEmbedN 2 x) =
      ⟪Ψ, osContractionSemigroup D hcontr (x 1 0 - x 0 0)
        (sub_nonneg.mpr (le_of_lt (hx 0 (by decide))))
        (osSpatialTranslate D htrans b Φ)⟫_ℂ := by
  unfold twoPointTubePropagator
  have h_time : tubeWickTimeDiff 2 (wickEmbedN 2 x) 0 (by decide) =
      ((x 1 0 - x 0 0 : ℝ) : ℂ) :=
    tubeWickTimeDiff_wickEmbedN 2 x 0 (by decide)
  rw [h_time]
  exact (M.semigroup_inner_eq (x 1 0 - x 0 0)
    (sub_nonneg.mpr (le_of_lt (hx 0 (by decide))))
    Ψ (osSpatialTranslate D htrans b Φ)).symm

theorem twoPointTubePropagator_oneParticle_wickEmbedN_eq_schwinger
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮)
    (α₀ α₁ : ι) (x₀ y₀ : Fin 4 → ℝ) (hx₀ : 0 < x₀ 0) (hy₀ : 0 < y₀ 0)
    (b : Fin 3 → ℝ) {x : Fin 2 → Fin 4 → ℝ} (hx : x ∈ orderedEuclidN 2) :
    M.twoPointTubePropagator htrans
      (osOneParticleState D α₀ x₀ hx₀)
      (osOneParticleState D α₁ y₀ hy₀)
      b (wickEmbedN 2 x) =
      ∑ β₀ : ι, S.C α₀ β₀ *
        D.𝒮 2 (osConcatIdx 1 1 (fun _ => β₀) (fun _ => α₁))
          (osConcatPoint 1 1 (fun _ => x₀)
            (fun _ => y₀ + euclidSpatialVec b + euclidTimeVec (x 1 0 - x 0 0))) := by
  rw [M.twoPointTubePropagator_wickEmbedN_eq_osContractionSemigroup htrans _ _ b hx,
      osSpatialTranslate_osOneParticleState D htrans α₁ y₀ hy₀ b,
      osContractionSemigroup_osOneParticleState D hcontr α₁
        (y₀ + euclidSpatialVec b) (time_pos_of_add_euclidSpatialVec hy₀ b)
        (x 1 0 - x 0 0) (sub_nonneg.mpr (le_of_lt (hx 0 (by decide)))),
      inner_osOneParticleState]

end OSSpectralMeasure

noncomputable def OSSpectralDecomposition.toOSSpectralMeasure
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}
    (spec : OSSpectralDecomposition D hcontr m) :
    OSSpectralMeasure D hcontr (Fin m) where
  μ := Measure.count
  E := spec.E
  energy_nonneg := spec.energy_nonneg
  P := spec.P
  proj_selfAdjoint := spec.proj_selfAdjoint
  proj_idem := spec.proj_apply_self
  integrable_norm_sq _ := Integrable.of_finite
  norm_sq_eq_integral x := by
    rw [integral_fintype_count]
    exact spec.norm_sq_eq_sum_proj x
  semigroup_inner_eq τ hτ x y := by
    rw [integral_fintype_count, spec.semigroup_eq τ hτ y, inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_smul_right]
  comm_spatial := spec.comm_spatial

@[simp]
theorem OSSpectralDecomposition.toOSSpectralMeasure_twoPointTubePropagator
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D} {m : ℕ}
    (spec : OSSpectralDecomposition D hcontr m)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (b : Fin 3 → ℝ) (z : Fin 2 → Fin 4 → ℂ) :
    spec.toOSSpectralMeasure.twoPointTubePropagator htrans Ψ Φ b z =
      spec.twoPointTubePropagator htrans Ψ Φ b z := by
  unfold OSSpectralMeasure.twoPointTubePropagator OSSpectralMeasure.propagator
  change (∫ a : Fin m,
      laplaceExp (spec.E a) (tubeWickTimeDiff 2 z 0 (by decide)) *
        ⟪Ψ, spec.P a (osSpatialTranslate D htrans b Φ)⟫_ℂ ∂Measure.count) =
    spec.twoPointTubePropagator htrans Ψ Φ b z
  rw [integral_fintype_count]
  exact (spec.twoPointTubePropagator_eq_sum_spectralTwoPointTube htrans Ψ Φ b z).symm

namespace OSSpectralMeasure

variable {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {D : OSReflectionPositiveData R S} {hcontr : OSContractionCondition D}
  {A : Type*} [MeasurableSpace A]

theorem norm_inner_proj_le_mul_norm_proj (M : OSSpectralMeasure D hcontr A)
    (a : A) (x y : OSHilbert D) :
    ‖⟪x, M.P a y⟫_ℂ‖ ≤ ‖M.P a x‖ * ‖M.P a y‖ := by
  conv_lhs => rw [← M.proj_idem a y, ← M.proj_selfAdjoint a x (M.P a y)]
  exact norm_inner_le_norm (M.P a x) (M.P a y)

theorem norm_inner_proj_le_half_add_norm_sq (M : OSSpectralMeasure D hcontr A)
    (a : A) (x y : OSHilbert D) :
    ‖⟪x, M.P a y⟫_ℂ‖ ≤ (‖M.P a x‖ ^ 2 + ‖M.P a y‖ ^ 2) / 2 := by
  have h_cs := M.norm_inner_proj_le_mul_norm_proj a x y
  have h_sq : 0 ≤ (‖M.P a x‖ - ‖M.P a y‖) ^ 2 := sq_nonneg _
  linarith

theorem norm_proj_le_norm (M : OSSpectralMeasure D hcontr A)
    (a : A) (x : OSHilbert D) :
    ‖M.P a x‖ ≤ ‖x‖ := by
  by_cases h0 : ‖M.P a x‖ = 0
  · rw [h0]
    exact norm_nonneg x
  · have hpos : 0 < ‖M.P a x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h_sq : ‖M.P a x‖ ^ 2 ≤ ‖M.P a x‖ * ‖x‖ := by
      have h_id := M.inner_proj_self_eq_norm_sq a x
      have h_norm := congrArg Norm.norm h_id
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          ← M.proj_selfAdjoint a x x] at h_norm
      exact h_norm.symm.le.trans (norm_inner_le_norm (M.P a x) x)
    nlinarith

theorem integrable_half_add_norm_sq (M : OSSpectralMeasure D hcontr A)
    (x y : OSHilbert D) :
    Integrable (fun a : A => (‖M.P a x‖ ^ 2 + ‖M.P a y‖ ^ 2) / 2) M.μ :=
  ((M.integrable_norm_sq x).add (M.integrable_norm_sq y)).div_const 2

theorem integral_half_add_norm_sq (M : OSSpectralMeasure D hcontr A)
    (x y : OSHilbert D) :
    (∫ a : A, (‖M.P a x‖ ^ 2 + ‖M.P a y‖ ^ 2) / 2 ∂M.μ) =
      (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have h_eq : (fun a : A => (‖M.P a x‖ ^ 2 + ‖M.P a y‖ ^ 2) / 2) =
      fun a : A => (1 / 2 : ℝ) * (‖M.P a x‖ ^ 2 + ‖M.P a y‖ ^ 2) := by
    ext a
    ring
  rw [h_eq, integral_const_mul,
      integral_add (M.integrable_norm_sq x) (M.integrable_norm_sq y),
      ← M.norm_sq_eq_integral x, ← M.norm_sq_eq_integral y]
  ring

theorem norm_laplaceExp_mul_inner_proj_le_half_add_norm_sq
    (M : OSSpectralMeasure D hcontr A)
    {z : ℂ} (hz : z ∈ rightHalfPlane) (a : A) (x y : OSHilbert D) :
    ‖laplaceExp (M.E a) z * ⟪x, M.P a y⟫_ℂ‖ ≤
      (‖M.P a x‖ ^ 2 + ‖M.P a y‖ ^ 2) / 2 := by
  rw [norm_mul]
  have h_exp : ‖laplaceExp (M.E a) z‖ ≤ 1 :=
    norm_laplaceExp_le_one (M.energy_nonneg a) hz
  have h_in := M.norm_inner_proj_le_half_add_norm_sq a x y
  have h_le : ‖laplaceExp (M.E a) z‖ * ‖⟪x, M.P a y⟫_ℂ‖ ≤ 1 * ‖⟪x, M.P a y⟫_ℂ‖ :=
    mul_le_mul_of_nonneg_right h_exp (norm_nonneg _)
  linarith

theorem integrable_inner_proj_of_aestronglyMeasurable
    (M : OSSpectralMeasure D hcontr A)
    (x y : OSHilbert D)
    (h_meas : AEStronglyMeasurable (fun a : A => ⟪x, M.P a y⟫_ℂ) M.μ) :
    Integrable (fun a : A => ⟪x, M.P a y⟫_ℂ) M.μ :=
  (M.integrable_half_add_norm_sq x y).mono' h_meas
    (Filter.Eventually.of_forall (fun a => M.norm_inner_proj_le_half_add_norm_sq a x y))

theorem norm_propagator_le_half_add_norm_sq
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    {z : ℂ} (hz : z ∈ rightHalfPlane) (b : Fin 3 → ℝ) :
    ‖M.propagator htrans Ψ Φ z b‖ ≤ (‖Ψ‖ ^ 2 + ‖Φ‖ ^ 2) / 2 := by
  let Φb := osSpatialTranslate D htrans b Φ
  by_cases h_int :
      Integrable (fun a : A => laplaceExp (M.E a) z * ⟪Ψ, M.P a Φb⟫_ℂ) M.μ
  · have h_bound :
        ‖M.propagator htrans Ψ Φ z b‖ ≤
          ∫ a : A, (‖M.P a Ψ‖ ^ 2 + ‖M.P a Φb‖ ^ 2) / 2 ∂M.μ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact integral_mono h_int.norm (M.integrable_half_add_norm_sq Ψ Φb)
        (fun a => M.norm_laplaceExp_mul_inner_proj_le_half_add_norm_sq hz a Ψ Φb)
    have h_norm_b : ‖Φb‖ = ‖Φ‖ := norm_osSpatialTranslate D htrans b Φ
    rw [M.integral_half_add_norm_sq Ψ Φb, h_norm_b] at h_bound
    exact h_bound
  · unfold propagator
    rw [integral_undef h_int, norm_zero]
    positivity

theorem norm_twoPointTubePropagator_le_half_add_norm_sq
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (b : Fin 3 → ℝ) {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 2) :
    ‖M.twoPointTubePropagator htrans Ψ Φ b z‖ ≤ (‖Ψ‖ ^ 2 + ‖Φ‖ ^ 2) / 2 :=
  M.norm_propagator_le_half_add_norm_sq htrans Ψ Φ
    (tubeWickTimeDiff_mem_rightHalfPlane hz 0 (by decide)) b

theorem propagator_real_eq_osContractionSemigroup
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (τ : ℝ) (hτ : 0 ≤ τ) (b : Fin 3 → ℝ) :
    M.propagator htrans Ψ Φ (τ : ℂ) b =
      ⟪Ψ, osContractionSemigroup D hcontr τ hτ (osSpatialTranslate D htrans b Φ)⟫_ℂ :=
  (M.semigroup_inner_eq τ hτ Ψ (osSpatialTranslate D htrans b Φ)).symm

@[simp]
theorem propagator_zero
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (b : Fin 3 → ℝ) :
    M.propagator htrans Ψ Φ 0 b = ⟪Ψ, osSpatialTranslate D htrans b Φ⟫_ℂ := by
  have h0 := M.propagator_real_eq_osContractionSemigroup htrans Ψ Φ 0 le_rfl b
  simpa [osContractionSemigroup_zero] using h0

noncomputable def bochnerZ (M : OSSpectralMeasure D hcontr A)
    (z : ℂ) (x : OSHilbert D) : OSHilbert D :=
  ∫ a : A, laplaceExp (M.E a) z • M.P a x ∂M.μ

@[simp]
theorem bochnerZ_zero_right (M : OSSpectralMeasure D hcontr A) (z : ℂ) :
    M.bochnerZ z 0 = 0 := by
  unfold bochnerZ
  simp

theorem bochnerZ_eq_sum_of_fintype
    [Fintype A] [MeasurableSingletonClass A]
    (M : OSSpectralMeasure D hcontr A)
    (h_count : M.μ = Measure.count) (z : ℂ) (x : OSHilbert D) :
    M.bochnerZ z x = ∑ a : A, laplaceExp (M.E a) z • M.P a x := by
  unfold bochnerZ
  rw [h_count, integral_fintype_count]

noncomputable def toOSSpectralDecompositionOfFintype
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    (M : OSSpectralMeasure D hcontr A)
    (h_count : M.μ = Measure.count)
    (h_orth : ∀ a b : A, (M.P a).comp (M.P b) = if a = b then M.P a else 0)
    (h_sum : ∀ x : OSHilbert D, ∑ a : A, M.P a x = x)
    (h_vac : ∀ z : ℂ, ∑ a : A, laplaceExp (M.E a) z • M.P a (osVacuum D) = osVacuum D) :
    OSSpectralDecomposition D hcontr (Fintype.card A) := by
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  exact
    { E := fun k => M.E (e k)
      energy_nonneg := fun k => M.energy_nonneg (e k)
      P := fun k => M.P (e k)
      proj_selfAdjoint := fun k x y => M.proj_selfAdjoint (e k) x y
      proj_mul := fun j k => by
        rw [h_orth (e j) (e k)]
        by_cases hjk : j = k
        · subst hjk
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · have he : e j ≠ e k := e.injective.ne hjk
          rw [ite_eq_right he, ite_eq_right hjk]
      sum_proj := fun x => by
        refine (e.sum_comp (fun a => M.P a x)).trans (h_sum x)
      semigroup_eq := fun τ hτ x => by
        apply ext_inner_left ℂ
        intro y
        have h_inner := M.semigroup_inner_eq τ hτ y x
        rw [h_count, integral_fintype_count] at h_inner
        rw [h_inner, inner_sum, ← e.sum_comp (fun a => laplaceExp (M.E a) (τ : ℂ) * ⟪y, M.P a x⟫_ℂ)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [inner_smul_right]
      vacuum_eq := fun z => by
        refine (e.sum_comp (fun a => laplaceExp (M.E a) z • M.P a (osVacuum D))).trans (h_vac z)
      comm_spatial := fun htrans b k => M.comm_spatial htrans b (e k) }

noncomputable def toOSHolomorphicSemigroupOfFintype
    [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    (M : OSSpectralMeasure D hcontr A)
    (h_count : M.μ = Measure.count)
    (h_orth : ∀ a b : A, (M.P a).comp (M.P b) = if a = b then M.P a else 0)
    (h_sum : ∀ x : OSHilbert D, ∑ a : A, M.P a x = x)
    (h_vac : ∀ z : ℂ, ∑ a : A, laplaceExp (M.E a) z • M.P a (osVacuum D) = osVacuum D) :
    OSHolomorphicSemigroup D hcontr :=
  (M.toOSSpectralDecompositionOfFintype h_count h_orth h_sum h_vac).toOSHolomorphicSemigroup

noncomputable def innerRightCLM (y : OSHilbert D) : OSHilbert D →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟪y, w⟫_ℂ
      map_add' := fun u v => inner_add_right y u v
      map_smul' := fun c w => inner_smul_right y w c }
    ‖y‖
    (fun w => norm_inner_le_norm (𝕜 := ℂ) y w)

@[simp]
lemma innerRightCLM_apply (y w : OSHilbert D) :
    innerRightCLM (D := D) y w = ⟪y, w⟫_ℂ := rfl

theorem inner_bochnerZ_right
    (M : OSSpectralMeasure D hcontr A)
    (z : ℂ) (x y : OSHilbert D)
    (h_int : Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ) :
    ⟪y, M.bochnerZ z x⟫_ℂ =
      ∫ a : A, laplaceExp (M.E a) z * ⟪y, M.P a x⟫_ℂ ∂M.μ := by
  change innerRightCLM (D := D) y (∫ a : A, laplaceExp (M.E a) z • M.P a x ∂M.μ) = _
  rw [← (innerRightCLM (D := D) y).integral_comp_comm h_int]
  refine integral_congr_ae (ae_of_all M.μ (fun a => ?_))
  simp

theorem inner_bochnerZ_left
    (M : OSSpectralMeasure D hcontr A)
    (z : ℂ) (x y : OSHilbert D)
    (h_int : Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ) :
    ⟪M.bochnerZ z x, y⟫_ℂ =
      ∫ a : A, laplaceExp (M.E a) (star z) * ⟪M.P a x, y⟫_ℂ ∂M.μ := by
  rw [← inner_conj_symm, M.inner_bochnerZ_right z x y h_int, ← integral_conj]
  refine integral_congr_ae (ae_of_all M.μ (fun a => ?_))
  dsimp
  rw [map_mul, inner_conj_symm, ← Complex.star_def, ← laplaceExp_star]

theorem bochnerZ_real_eq_osContractionSemigroup
    (M : OSSpectralMeasure D hcontr A)
    (τ : ℝ) (hτ : 0 ≤ τ) (x : OSHilbert D)
    (h_int : Integrable (fun a : A => laplaceExp (M.E a) (τ : ℂ) • M.P a x) M.μ) :
    M.bochnerZ (τ : ℂ) x = osContractionSemigroup D hcontr τ hτ x := by
  apply ext_inner_left ℂ
  intro y
  rw [M.inner_bochnerZ_right (τ : ℂ) x y h_int, ← M.semigroup_inner_eq τ hτ y x]

theorem bochnerZ_zero_eq_self
    (M : OSSpectralMeasure D hcontr A)
    (x : OSHilbert D)
    (h_int : Integrable (fun a : A => M.P a x) M.μ) :
    M.bochnerZ 0 x = x := by
  have h_int0 : Integrable (fun a : A => laplaceExp (M.E a) ((0 : ℝ) : ℂ) • M.P a x) M.μ := by
    simpa [laplaceExp_zero_right] using h_int
  have h0 := M.bochnerZ_real_eq_osContractionSemigroup 0 le_rfl x h_int0
  simpa [osContractionSemigroup_zero] using h0

theorem bochnerZ_adjoint_symm
    (M : OSSpectralMeasure D hcontr A)
    (z : ℂ) (x y : OSHilbert D)
    (h_int_x : Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ)
    (h_int_y : Integrable (fun a : A => laplaceExp (M.E a) (star z) • M.P a y) M.μ) :
    ⟪M.bochnerZ z x, y⟫_ℂ = ⟪x, M.bochnerZ (star z) y⟫_ℂ := by
  rw [M.inner_bochnerZ_left z x y h_int_x, M.inner_bochnerZ_right (star z) y x h_int_y]
  refine integral_congr_ae (ae_of_all M.μ (fun a => ?_))
  dsimp
  rw [M.proj_selfAdjoint a x y]

theorem bochnerZ_comm_spatial
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (b : Fin 3 → ℝ) (z : ℂ) (x : OSHilbert D)
    (h_int : Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ) :
    osSpatialTranslate D htrans b (M.bochnerZ z x) =
      M.bochnerZ z (osSpatialTranslate D htrans b x) := by
  unfold bochnerZ
  rw [← (osSpatialTranslate D htrans b).integral_comp_comm h_int]
  refine integral_congr_ae (ae_of_all M.μ (fun a => ?_))
  dsimp
  rw [map_smul]
  congr 1
  exact congrArg (fun L => L x) (M.comm_spatial htrans b a)

theorem inner_bochnerZ_osSpatialTranslate_eq_propagator
    (M : OSSpectralMeasure D hcontr A)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D) (z : ℂ) (b : Fin 3 → ℝ)
    (h_int : Integrable
      (fun a : A => laplaceExp (M.E a) z • M.P a (osSpatialTranslate D htrans b Φ)) M.μ) :
    ⟪Ψ, M.bochnerZ z (osSpatialTranslate D htrans b Φ)⟫_ℂ =
      M.propagator htrans Ψ Φ z b :=
  M.inner_bochnerZ_right z (osSpatialTranslate D htrans b Φ) Ψ h_int

noncomputable def toOSHolomorphicSemigroupOfBochner
    (M : OSSpectralMeasure D hcontr A)
    (Z : ℂ → (OSHilbert D →L[ℂ] OSHilbert D))
    (h_eq : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D, Z z x = M.bochnerZ z x)
    (h_int : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D,
      Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ)
    (h_add : ∀ (z₁ z₂ : ℂ), z₁ ∈ rightHalfPlane → z₂ ∈ rightHalfPlane →
      Z (z₁ + z₂) = (Z z₁).comp (Z z₂))
    (h_vac : ∀ (z : ℂ), z ∈ rightHalfPlane → M.bochnerZ z (osVacuum D) = osVacuum D)
    (h_contr : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D,
      ‖M.bochnerZ z x‖ ≤ ‖x‖) :
    OSHolomorphicSemigroup D hcontr where
  Z z _ := Z z
  real_eq τ hτ := by
    ext x
    have hτ_rhp : (τ : ℂ) ∈ rightHalfPlane := ofReal_mem_rightHalfPlane hτ
    rw [h_eq (τ : ℂ) hτ_rhp x]
    exact M.bochnerZ_real_eq_osContractionSemigroup τ hτ x (h_int (τ : ℂ) hτ_rhp x)
  map_add z₁ z₂ hz₁ hz₂ := h_add z₁ z₂ hz₁ hz₂
  vacuum z hz := by
    rw [h_eq z hz (osVacuum D)]
    exact h_vac z hz
  contraction z hz x := by
    rw [h_eq z hz x]
    exact h_contr z hz x
  adjoint_symm z hz x y := by
    have hz_star : star z ∈ rightHalfPlane := star_mem_rightHalfPlane hz
    rw [h_eq z hz x, h_eq (star z) hz_star y]
    exact M.bochnerZ_adjoint_symm z x y (h_int z hz x) (h_int (star z) hz_star y)
  comm_spatial htrans b z hz := by
    ext x
    simp only [ContinuousLinearMap.comp_apply]
    rw [h_eq z hz x, h_eq z hz (osSpatialTranslate D htrans b x)]
    exact M.bochnerZ_comm_spatial htrans b z x (h_int z hz x)

@[simp]
theorem toOSHolomorphicSemigroupOfBochner_osComplexPropagator
    (M : OSSpectralMeasure D hcontr A)
    (Z : ℂ → (OSHilbert D →L[ℂ] OSHilbert D))
    (h_eq : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D, Z z x = M.bochnerZ z x)
    (h_int : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D,
      Integrable (fun a : A => laplaceExp (M.E a) z • M.P a x) M.μ)
    (h_add : ∀ (z₁ z₂ : ℂ), z₁ ∈ rightHalfPlane → z₂ ∈ rightHalfPlane →
      Z (z₁ + z₂) = (Z z₁).comp (Z z₂))
    (h_vac : ∀ (z : ℂ), z ∈ rightHalfPlane → M.bochnerZ z (osVacuum D) = osVacuum D)
    (h_contr : ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ x : OSHilbert D,
      ‖M.bochnerZ z x‖ ≤ ‖x‖)
    (htrans : OSTranslationInvariant D.𝒮) (Ψ Φ : OSHilbert D)
    (z : ℂ) (hz : z ∈ rightHalfPlane) (b : Fin 3 → ℝ) :
    osComplexPropagator
        (M.toOSHolomorphicSemigroupOfBochner Z h_eq h_int h_add h_vac h_contr)
        htrans Ψ Φ z hz b =
      M.propagator htrans Ψ Φ z b := by
  dsimp [osComplexPropagator, OSHolomorphicSemigroup.complexSpacetimeStep,
    toOSHolomorphicSemigroupOfBochner]
  rw [h_eq z hz (osSpatialTranslate D htrans b Φ)]
  exact M.inner_bochnerZ_osSpatialTranslate_eq_propagator htrans Ψ Φ z b
    (h_int z hz (osSpatialTranslate D htrans b Φ))

end OSSpectralMeasure

abbrev forwardConeSpectralRegion (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  spectralRegion n

abbrev ForwardConeSpectrumCondition (W : WightmanFamily ι) : Prop :=
  SpectrumCondition W

theorem forwardConeSpectralRegion_one (p : Fin 1 → Fin 4 → ℝ)
    (hp : p ∈ forwardConeSpectralRegion 1) :
    p 0 = 0 := by
  have h_sum := hp.1
  simp only [Fin.sum_univ_one] at h_sum
  exact h_sum

theorem forwardConeSpectralRegion_one_eq_zero (p : Fin 1 → Fin 4 → ℝ)
    (hp : p ∈ forwardConeSpectralRegion 1) :
    p = 0 := by
  ext i μ
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have h0 := forwardConeSpectralRegion_one p hp
  exact congr_fun h0 μ

theorem partial_sum_p_mem_closure_of_forwardConeSpectralRegion
    (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ forwardConeSpectralRegion n) (k : Fin n) :
    partial_sum_p n p k ∈ closure forward_light_cone :=
  hp.2 k

theorem partial_cone_inner_nonneg_of_forwardConeSpectralRegion
    (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ forwardConeSpectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n)
    (i : Fin n) (hi : i.val + 1 < n) :
    0 ≤ minkowskiInner (partial_sum_p n p i) (diff_im n z i hi) := by
  have hq := partial_sum_p_mem_closure_of_forwardConeSpectralRegion n p hp i
  have hv := diff_im_mem_forward_cone n z hz i hi
  have h_bound := minkowskiInner_ge_coneGap_closure
    (diff_im n z i hi) (partial_sum_p n p i) hq
  have h_gap := coneGap_pos _ hv
  have hq_closed := closure_forward_light_cone_subset hq
  have hq0 : 0 ≤ (partial_sum_p n p i) 0 := hq_closed.1
  have h_prod : 0 ≤ coneGap (diff_im n z i hi) * (partial_sum_p n p i) 0 :=
    mul_nonneg (le_of_lt h_gap) hq0
  exact h_prod.trans h_bound

theorem totalConePairing_nonneg_of_forwardConeSpectralRegion
    (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ forwardConeSpectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    0 ≤ totalConePairing n p z := by
  dsimp [totalConePairing]
  apply Finset.sum_nonneg
  intro i _
  split_ifs with hi
  · exact partial_cone_inner_nonneg_of_forwardConeSpectralRegion n p hp z hz i hi
  · rfl

theorem norm_exp_sum_neg_I_minkowskiInnerC_of_forwardConeSpectralRegion
    (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ forwardConeSpectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    ‖Complex.exp (- Complex.I *
      (∑ k : Fin n, minkowskiInnerC (fun μ => (p k μ : ℂ)) (z k)))‖ ≤ 1 := by
  rw [norm_exp_sum_neg_I_minkowskiInnerC,
      sum_minkowskiInner_im_eq_neg_totalConePairing n p z hp.1]
  have h_pair := totalConePairing_nonneg_of_forwardConeSpectralRegion n p hp z hz
  have h_le_zero : -totalConePairing n p z ≤ 0 := by linarith
  have h_exp := Real.exp_le_exp_of_le h_le_zero
  rw [Real.exp_zero] at h_exp
  exact h_exp

theorem vladimirov_kernel_norm_le_one_of_forwardConeSpectralRegion
    (n : ℕ) (p : Fin n → Fin 4 → ℝ) (hp : p ∈ forwardConeSpectralRegion n)
    (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    ‖vladimirov_kernel n z p‖ ≤ 1 := by
  rw [vladimirov_kernel_norm,
      sum_minkowskiInner_im_eq_neg_totalConePairing n p z hp.1]
  have h_pair := totalConePairing_nonneg_of_forwardConeSpectralRegion n p hp z hz
  have h_neg : - totalConePairing n p z ≤ 0 := by linarith
  exact Real.exp_le_one_iff.mpr h_neg

omit [Fintype ι] [DecidableEq ι] in
theorem ZeroMomentumSpectrumCondition.toForwardConeSpectrumCondition
    {W : WightmanFamily ι} (hspec : ZeroMomentumSpectrumCondition W) :
    ForwardConeSpectrumCondition W :=
  ZeroMomentumSpectrumCondition.toSpectrumCondition hspec

noncomputable def tubeBoundaryLine (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    Fin n → Fin 4 → ℂ :=
  fun i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)

lemma tubeBoundaryLine_mem_forward_tube (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 < t) :
    tubeBoundaryLine n x v t ∈ forward_tube_n n :=
  line_mem_forward_tube n x v hv t ht

lemma neg_tubeBoundaryLine_comp_rev_add_shift
    (n : ℕ) (x : Fin n → Fin 4 → ℝ) (v : Fin 4 → ℝ) (t : ℝ) :
    (fun i : Fin n => -(tubeBoundaryLine n x v t (Fin.rev i)) +
      (fun k : Fin 4 => Complex.I * ((t * ((n - 1 : ℕ) : ℝ) * v k : ℝ) : ℂ))) =
      tubeBoundaryLine n (pctCLE n x) v t := by
  ext i k
  have h_rev : ((Fin.rev i : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - (i : ℕ) := by
    have h_eq : (Fin.rev i : ℕ) = n - 1 - (i : ℕ) := by
      rw [Fin.val_rev]
      omega
    have hi : (i : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
    rw [h_eq, Nat.cast_sub hi]
  dsimp only [tubeBoundaryLine, pctCLE_apply, Pi.add_apply, Pi.neg_apply]
  rw [h_rev]
  push_cast
  ring

lemma neg_tubeBoundaryLine_comp_rev_mem_forward_tube
    (n : ℕ) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 < t) :
    -(tubeBoundaryLine n x v t ∘ Fin.rev) ∈ forward_tube_n n :=
  neg_rev_mem_forward_tube_n n (tubeBoundaryLine n x v t)
    (tubeBoundaryLine_mem_forward_tube n x v hv ht)

omit [Fintype ι] [DecidableEq ι] in
lemma tube_boundary_line_pct_shift_eq {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 < t) :
    E.H n α (tubeBoundaryLine n (pctCLE n x) v t) =
      E.H n α (-(tubeBoundaryLine n x v t ∘ Fin.rev)) := by
  rw [← neg_tubeBoundaryLine_comp_rev_add_shift]
  exact htrans n α (-(tubeBoundaryLine n x v t ∘ Fin.rev))
    (fun k : Fin 4 => Complex.I * ((t * ((n - 1 : ℕ) : ℝ) * v k : ℝ) : ℂ))
    (neg_tubeBoundaryLine_comp_rev_mem_forward_tube n x v hv ht)

omit [Fintype ι] [DecidableEq ι] in
theorem tube_boundary_line_weakLocality_eq {W : WightmanFamily ι} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (hv : v ∈ forward_light_cone) {t : ℝ} (ht : 0 < t) :
    E.H n α (tubeBoundaryLine n (pctCLE n x) v t) =
      η ^ (n * (n - 1) / 2) *
        E.H n (α ∘ Fin.rev) (tubeBoundaryLine n x v t) := by
  rw [tube_boundary_line_pct_shift_eq E htrans n α x v hv ht]
  exact hloc n α (tubeBoundaryLine n x v t)
    (tubeBoundaryLine_mem_forward_tube n x v hv ht)

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_pct_scalar_of_tubeWeakLocality {W : WightmanFamily ι} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E)
    (n : ℕ) (α : Fin n → ι) (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => -x (Fin.rev i)) = f x) :
    W n α f = η ^ (n * (n - 1) / 2) * W n (α ∘ Fin.rev) f' := by
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  have hb_lhs := E.boundary n α f (euclidTimeVec 1) hv
  have hb_rhs :=
    (E.boundary n (α ∘ Fin.rev) f' (euclidTimeVec 1) hv).const_mul
      (η ^ (n * (n - 1) / 2))
  have hf_pct : ∀ x : Fin n → Fin 4 → ℝ, f (pctCLE n x) = f' x := by
    intro x
    have h_inv : pctCLE n (pctCLE n x) = x := by
      ext i k
      simp [pctCLE_apply, Fin.rev_rev]
    have h1 := (hf' (pctCLE n x)).symm
    have h_pct_def : (fun i => -(pctCLE n x) (Fin.rev i)) = pctCLE n (pctCLE n x) := rfl
    rwa [h_pct_def, h_inv] at h1
  have h_ev :
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (tubeBoundaryLine n x (euclidTimeVec 1) t) * f x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => η ^ (n * (n - 1) / 2) *
        ∫ x : Fin n → Fin 4 → ℝ,
          E.H n (α ∘ Fin.rev) (tubeBoundaryLine n x (euclidTimeVec 1) t) * f' x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h_comp := (integral_comp_pct n
      (fun x : Fin n → Fin 4 → ℝ =>
        E.H n α (tubeBoundaryLine n x (euclidTimeVec 1) t) * f x)).symm
    change (∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (tubeBoundaryLine n x (euclidTimeVec 1) t) * f x) =
      ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (tubeBoundaryLine n (pctCLE n x) (euclidTimeVec 1) t) *
          f (pctCLE n x) at h_comp
    rw [h_comp, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    rw [tube_boundary_line_weakLocality_eq E htrans hloc n α x (euclidTimeVec 1) hv ht,
        hf_pct x, mul_assoc]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb_lhs.congr' h_ev) hb_rhs

lemma sum_prod_sigma_pt_eq_of_smul_one {R : HolomorphicLorentzRep ι} {δ : ℂ}
    (hσ : R.σ (-1, 1) = δ • (1 : Matrix ι ι ℂ))
    (n : ℕ) (α : Fin n → ι) (F : (Fin n → ι) → ℂ) :
    (∑ β : Fin n → ι, (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) * F β) =
      δ ^ n * F α := by
  have h_prod : ∀ β : Fin n → ι,
      (∏ i : Fin n, R.σ (-1, 1) (α i) (β i)) =
        if α = β then δ ^ n else 0 := by
    intro β
    rw [hσ]
    by_cases h : α = β
    · subst h
      simp
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Matrix.one_apply_ne hi])
  simp_rw [h_prod, ite_mul, zero_mul]
  simp

theorem wightman_pct_of_sigma_pt_eq_one (R : HolomorphicLorentzRep ι)
    {W : WightmanFamily ι} {η : ℂ} (hσ : R.σ (-1, 1) = 1)
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E) :
    WightmanPCT η R W := by
  intro n α f f' hf'
  have hσ1 : R.σ (-1, 1) = (1 : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [one_smul, hσ]
  rw [sum_prod_sigma_pt_eq_of_smul_one hσ1 n α (fun β => W n (β ∘ Fin.rev) f'),
      one_pow, one_mul]
  exact wightman_pct_scalar_of_tubeWeakLocality E htrans hloc n α f f' hf'

theorem wightman_pct_of_sigma_pt_eq_neg_one_fermion (R : HolomorphicLorentzRep ι)
    {W : WightmanFamily ι} {η : ℂ}
    (hσ : R.σ (-1, 1) = (-1 : ℂ) • (1 : Matrix ι ι ℂ))
    (hε : R.HasSpinParity (-1))
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hcov : TubeCovariant R E) (hloc : TubeWeakLocality η E) :
    WightmanPCT η R W := by
  intro n α f f' hf'
  rw [sum_prod_sigma_pt_eq_of_smul_one hσ n α (fun β => W n (β ∘ Fin.rev) f')]
  rcases Nat.even_or_odd n with hn | hn
  · rw [Even.neg_one_pow hn, one_mul]
    exact wightman_pct_scalar_of_tubeWeakLocality E htrans hloc n α f f' hf'
  · rw [wightman_eq_zero_of_odd_fermion R W E hcov hε n hn α f,
        wightman_eq_zero_of_odd_fermion R W E hcov hε n hn (α ∘ Fin.rev) f',
        mul_zero, mul_zero]

theorem wightman_pct_trivialRep_of_tube {W : WightmanFamily Unit} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E) :
    WightmanPCT η trivialRep W :=
  wightman_pct_of_sigma_pt_eq_one trivialRep rfl E htrans hloc

theorem wightman_pct_rightWeylRep_of_tube {W : WightmanFamily (Fin 2)} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hloc : TubeWeakLocality η E) :
    WightmanPCT η rightWeylRep W :=
  wightman_pct_of_sigma_pt_eq_one rightWeylRep
    (by simp [rightWeylRep]) E htrans hloc

lemma tubePTScalar_rightWeylRep {W : WightmanFamily (Fin 2)} (E : TubeExtension W) :
    TubePTScalar rightWeylRep E :=
  tubePTScalar_of_sigma_pt_eq_one rightWeylRep (by simp [rightWeylRep]) E

theorem wightman_pct_leftWeylRep_of_tube {W : WightmanFamily (Fin 2)} {η : ℂ}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (hcov : TubeCovariant leftWeylRep E) (hloc : TubeWeakLocality η E) :
    WightmanPCT η leftWeylRep W :=
  wightman_pct_of_sigma_pt_eq_neg_one_fermion leftWeylRep
    (by
      change ((-1 : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) =
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      simp [Matrix.SpecialLinearGroup.coe_neg])
    leftWeylRep_spinParity E htrans hcov hloc

lemma tubeBoundaryLine_shift (n : ℕ) (x : Fin n → Fin 4 → ℝ) (a : Fin 4 → ℝ)
    (v : Fin 4 → ℝ) (t : ℝ) :
    tubeBoundaryLine n (fun i => x i + a) v t =
      fun i => tubeBoundaryLine n x v t i + (fun k => (a k : ℂ)) := by
  ext i k
  dsimp [tubeBoundaryLine]
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem wightman_translationInvariant_of_tubeTranslationInvariant {W : WightmanFamily ι}
    (E : TubeExtension W) (htrans : TubeTranslationInvariant E)
    (n : ℕ) (α : Fin n → ι) (a : Fin 4 → ℝ)
    (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf' : ∀ x : Fin n → Fin 4 → ℝ, f' (fun i => x i + a) = f x) :
    W n α f' = W n α f := by
  have hv : euclidTimeVec 1 ∈ forward_light_cone := timeUnitVec_mem_forward_light_cone
  have hb_lhs := E.boundary n α f' (euclidTimeVec 1) hv
  have hb_rhs := E.boundary n α f (euclidTimeVec 1) hv
  have h_ev :
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (tubeBoundaryLine n x (euclidTimeVec 1) t) * f' x) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ,
        E.H n α (tubeBoundaryLine n x (euclidTimeVec 1) t) * f x) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h_trans := (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun x : Fin n → Fin 4 → ℝ =>
        E.H n α (tubeBoundaryLine n x (euclidTimeVec 1) t) * f' x)
      (fun _ : Fin n => a)).symm
    rw [h_trans]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only
    have h_x_add : (x + fun _ : Fin n => a) = (fun i : Fin n => x i + a) := rfl
    rw [h_x_add, tubeBoundaryLine_shift,
        htrans n α (tubeBoundaryLine n x (euclidTimeVec 1) t)
          (fun k => (a k : ℂ))
          (tubeBoundaryLine_mem_forward_tube n x (euclidTimeVec 1) hv ht),
        hf' x]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hb_lhs.congr' h_ev) hb_rhs

structure ForwardConeOSEuclideanTubeBridge (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) (𝒮 : SchwingerFamily ι) where
  W : WightmanFamily ι
  E : TubeExtension W
  schwinger_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x
  tube_covariant : TubeCovariant R E
  tube_pct : TubePCT η R E
  spectrum : ForwardConeSpectrumCondition W
  poincare : PoincareCovariant R W
  weakLocality : WeakLocality η W
  positivity : Positivity S W

def OSEuclideanTubeBridge.toForwardConeOSEuclideanTubeBridge
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (B : OSEuclideanTubeBridge R S η 𝒮) :
    ForwardConeOSEuclideanTubeBridge R S η 𝒮 where
  W := B.W
  E := B.E
  schwinger_eq := B.schwinger_eq
  tube_covariant := B.tube_covariant
  tube_pct := B.tube_pct
  spectrum := B.spectrum.toForwardConeSpectrumCondition
  poincare := B.poincare
  weakLocality := B.weakLocality
  positivity := B.positivity

theorem forwardConeOSEuclideanTubeBridge_wightman_unique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (B₁ B₂ : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    B₁.W = B₂.W := by
  apply wightman_eq_of_schwingerFromTube_eq_unconditional B₁.E B₂.E
  intro n α x hx
  rw [← B₁.schwinger_eq n α x hx, ← B₂.schwinger_eq n α x hx]

theorem forwardConeOSEuclideanTubeBridge_tube_unique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (B₁ B₂ : ForwardConeOSEuclideanTubeBridge R S η 𝒮)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n) :
    B₁.E.H n α z = B₂.E.H n α z := by
  apply tubeExtension_eq_of_schwingerFromTube_eq B₁.E B₂.E _ n α z hz
  intro m β x hx
  rw [← B₁.schwinger_eq m β x hx, ← B₂.schwinger_eq m β x hx]

structure ForwardConeOSReconstructedWightman (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (η : ℂ) (𝒮 : SchwingerFamily ι) where
  osAxioms : OSAxioms R S η 𝒮
  contraction : OSContractionCondition osAxioms.toReflectionPositiveData
  semigroup : OSHolomorphicSemigroup osAxioms.toReflectionPositiveData contraction
  W : WightmanFamily ι
  E : TubeExtension W
  schwinger_eq : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
    x ∈ orderedEuclidN n → 𝒮 n α x = schwingerFromTube E n α x
  tube_covariant : TubeCovariant R E
  tube_pct : TubePCT η R E
  spectrum : ForwardConeSpectrumCondition W
  poincare : PoincareCovariant R W
  weakLocality : WeakLocality η W
  positivity : Positivity S W

def OSReconstructedWightman.toForwardConeOSReconstructedWightman
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (P : OSReconstructedWightman R S η 𝒮) :
    ForwardConeOSReconstructedWightman R S η 𝒮 where
  osAxioms := P.osAxioms
  contraction := P.contraction
  semigroup := P.semigroup
  W := P.W
  E := P.E
  schwinger_eq := P.schwinger_eq
  tube_covariant := P.tube_covariant
  tube_pct := P.tube_pct
  spectrum := P.spectrum.toForwardConeSpectrumCondition
  poincare := P.poincare
  weakLocality := P.weakLocality
  positivity := P.positivity

def forwardConeOSReconstructedWightmanOfTimeCluster
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster))
    (bridge : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    ForwardConeOSReconstructedWightman R S η 𝒮 where
  osAxioms := hOS
  contraction := osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
    hOS.os1_translation hcluster
  semigroup := ℰ
  W := bridge.W
  E := bridge.E
  schwinger_eq := bridge.schwinger_eq
  tube_covariant := bridge.tube_covariant
  tube_pct := bridge.tube_pct
  spectrum := bridge.spectrum
  poincare := bridge.poincare
  weakLocality := bridge.weakLocality
  positivity := bridge.positivity

def forwardConeOSReconstructedWightmanOfDiagonalBounded
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮)
    (ℰ : OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
        hOS.os1_translation hdiag))
    (bridge : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    ForwardConeOSReconstructedWightman R S η 𝒮 where
  osAxioms := hOS
  contraction := osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
    hOS.os1_translation hdiag
  semigroup := ℰ
  W := bridge.W
  E := bridge.E
  schwinger_eq := bridge.schwinger_eq
  tube_covariant := bridge.tube_covariant
  tube_pct := bridge.tube_pct
  spectrum := bridge.spectrum
  poincare := bridge.poincare
  weakLocality := bridge.weakLocality
  positivity := bridge.positivity

def OSAxioms.canonicalHolomorphicSemigroup_of_timeCluster
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData) :
    OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
        hOS.os1_translation hcluster) :=
  hOS.canonicalHolomorphicSemigroup_of_contraction
    (osContractionCondition_of_timeCluster hOS.toReflectionPositiveData
      hOS.os1_translation hcluster)

def OSAxioms.canonicalHolomorphicSemigroup_of_diagonalBounded
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ} {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮) :
    OSHolomorphicSemigroup hOS.toReflectionPositiveData
      (osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
        hOS.os1_translation hdiag) :=
  hOS.canonicalHolomorphicSemigroup_of_contraction
    (osContractionCondition_of_diagonalKernelBounded hOS.toReflectionPositiveData
      hOS.os1_translation hdiag)

def forwardConeOSReconstructedWightmanOfBridge
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (bridge : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfTimeCluster R S η 𝒮 hOS hcluster
    (hOS.canonicalHolomorphicSemigroup_of_timeCluster hcluster) bridge

def forwardConeOSReconstructedWightmanOfDiagonalBoundedBridge
    (R : HolomorphicLorentzRep ι) (S : StarStructure R) (η : ℂ) (𝒮 : SchwingerFamily ι)
    (hOS : OSAxioms R S η 𝒮)
    (hdiag : OSDiagonalKernelBounded S 𝒮)
    (bridge : ForwardConeOSEuclideanTubeBridge R S η 𝒮) :
    ForwardConeOSReconstructedWightman R S η 𝒮 :=
  forwardConeOSReconstructedWightmanOfDiagonalBounded R S η 𝒮 hOS hdiag
    (hOS.canonicalHolomorphicSemigroup_of_diagonalBounded hdiag) bridge


end

end QFT
