import Coelestis.Elasticity.EshelbyWeightedConfocalKernel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# EA-14 · Weak Laplacian of the clipped weighted confocal kernel

At a fixed nonnegative confocal parameter and for positive semiaxes, a
positive density power gives a clipped kernel whose spatial weak
Laplacian is the ordinary weighted-kernel parameter derivative on the
open confocal ellipsoid. Each nonempty coordinate slice is an interval.
The kernel and its first coordinate derivative vanish at both ends, so
two integrations by parts give the identity without an interface term.
Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, describes
the underlying weighted confocal potential. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Coelestis.Elasticity

private abbrev Cartesian := Fin 3 → ℝ

private theorem weighted_line_affine (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    (i.insertNth t q : Cartesian) = i.insertNth 0 q + t • Pi.single i 1 := by
  rw [funext_iff, i.forall_iff_succAbove]
  exact ⟨by simp, fun j => by simp⟩

private theorem weighted_line_contDiff (i : Fin 3) (q : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun t => (i.insertNth t q : Cartesian)) := by
  rw [show (fun t => (i.insertNth t q : Cartesian)) =
    (fun t : ℝ => i.insertNth 0 q + t • Pi.single i 1) from funext (weighted_line_affine i q)]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem weighted_line_hasDerivAt (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun u => (i.insertNth u q : Cartesian)) (Pi.single i 1) t := by
  rw [show (fun u => (i.insertNth u q : Cartesian)) =
    (fun u : ℝ => i.insertNth 0 q + u • Pi.single i 1) from funext (weighted_line_affine i q)]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Cartesian)).const_add (i.insertNth 0 q)

private theorem weighted_line_second_derivative {f : Cartesian → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    deriv (deriv (fun u => f (i.insertNth u q))) t =
      fderiv ℝ (fderiv ℝ f) (i.insertNth t q) (Pi.single i 1) (Pi.single i 1) := by
  let b : Cartesian := Pi.single i 1
  let ev := (ContinuousLinearMap.apply ℝ ℝ) b
  have hFirst : deriv (fun u => f (i.insertNth u q)) = fun u => fderiv ℝ f (i.insertNth u q) b := by
    funext u
    have hu : HasFDerivAt f (fderiv ℝ f (i.insertNth u q)) (i.insertNth u q) :=
      (hf.differentiable (by norm_num) (i.insertNth u q)).hasFDerivAt
    exact (hu.comp_hasDerivAt u (weighted_line_hasDerivAt i q u)).deriv
  rw [hFirst]
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  let x : Cartesian := i.insertNth t q
  have hEval : HasFDerivAt (fun y => fderiv ℝ f y b) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x (hDf.differentiable (by norm_num) x).hasFDerivAt
  exact (hEval.comp_hasDerivAt t (weighted_line_hasDerivAt i q t)).deriv

private theorem weighted_interval_two_parts {P φ : ℝ → ℝ} (hP : ContDiff ℝ 2 P) (hφ : ContDiff ℝ 2 φ)
    {l r : ℝ} (hPl : P l = 0) (hPr : P r = 0) (hDl : deriv P l = 0) (hDr : deriv P r = 0) :
    (∫ t in l..r, P t * deriv (deriv φ) t) = ∫ t in l..r, deriv (deriv P) t * φ t := by
  have hPD : ContDiff ℝ 1 (deriv P) := hP.deriv'
  have hφD : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hOne := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hP.continuous.continuousOn hφD.continuous.continuousOn
    (fun t _ => (hP.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hφD.differentiable (by norm_num) t).hasDerivAt)
    (hPD.continuous.intervalIntegrable l r) (hφD.continuous_deriv_one.intervalIntegrable l r)
  have hTwo := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hPD.continuous.continuousOn hφ.continuous.continuousOn
    (fun t _ => (hPD.differentiable (by norm_num) t).hasDerivAt)
    (fun t _ => (hφ.differentiable (by norm_num) t).hasDerivAt)
    (hPD.continuous_deriv_one.intervalIntegrable l r) (hφD.continuous.intervalIntegrable l r)
  rw [hOne, hTwo, hPl, hPr, hDl, hDr]
  simp

private theorem weighted_open_slice_pairing (a : Cartesian) (ha : ∀ i, 0 < a i)
    (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 ≤ s) (i : Fin 3) (q : Fin 2 → ℝ)
    (φ : Cartesian → ℝ) (hφ : ContDiff ℝ 2 φ) :
    let P := fun x => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ (m + 1)
    let Ω := {x | eshelbyConfocalLevel a x s < 1}
    let b : Cartesian := Pi.single i 1
    (∫ t, Ω.indicator (fun x => P x * fderiv ℝ (fderiv ℝ φ) x b b) (i.insertNth t q)) =
      ∫ t, Ω.indicator (fun x => fderiv ℝ (fderiv ℝ P) x b b * φ x) (i.insertNth t q) := by
  let Ω : Set Cartesian := {x | eshelbyConfocalLevel a x s < 1}
  let W := eshelbyConfocalWeight a s
  let P : Cartesian → ℝ := fun x => W * eshelbyConfocalDeficit a x s ^ (m + 1)
  let X : ℝ → Cartesian := fun t => i.insertNth t q
  let b : Cartesian := Pi.single i 1
  let d := a i ^ 2 + s
  let z := (1 : ℝ) - ∑ j, q j ^ 2 / (a (i.succAbove j) ^ 2 + s)
  let T : Set ℝ := X ⁻¹' Ω
  have hd : 0 < d := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs
  have hDef (t : ℝ) : eshelbyConfocalDeficit a (X t) s = z - t ^ 2 / d := by
    unfold eshelbyConfocalDeficit eshelbyConfocalLevel
    rw [Fin.sum_univ_succAbove (fun j => (X t) j ^ 2 / (a j ^ 2 + s)) i]
    simp only [X, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, d, z]
    ring
  change (∫ t, Ω.indicator (fun x => P x * fderiv ℝ (fderiv ℝ φ) x b b) (X t)) =
    ∫ t, Ω.indicator (fun x => fderiv ℝ (fderiv ℝ P) x b b * φ x) (X t)
  by_cases hz : 0 < z
  · let R := Real.sqrt (z * d)
    have hR : 0 < R := Real.sqrt_pos.2 (mul_pos hz hd)
    have hRsq : R ^ 2 = z * d := Real.sq_sqrt (mul_nonneg hz.le hd.le)
    have hSec : T = Ioo (-R) R := by
      ext t
      change eshelbyConfocalLevel a (X t) s < 1 ↔ t ∈ Ioo (-R) R
      have hQ : eshelbyConfocalLevel a (X t) s < 1 ↔ t ^ 2 < R ^ 2 := by
        rw [hRsq, ← div_lt_iff₀ hd]
        have h := hDef t
        unfold eshelbyConfocalDeficit at h
        constructor <;> intro hlt <;> linarith
      rw [hQ, sq_lt_sq, abs_of_pos hR, abs_lt]
      rfl
    have hP : ContDiff ℝ 2 P := by
      unfold P eshelbyConfocalDeficit eshelbyConfocalLevel
      fun_prop
    let P₁ (t : ℝ) := P (X t)
    let φ₁ (t : ℝ) := φ (X t)
    have hP₁ : ContDiff ℝ 2 P₁ := hP.comp (weighted_line_contDiff i q)
    have hφ₁ : ContDiff ℝ 2 φ₁ := hφ.comp (weighted_line_contDiff i q)
    have hEdge (t : ℝ) (ht : t ^ 2 = R ^ 2) : P₁ t = 0 ∧ deriv P₁ t = 0 := by
      let G (u : ℝ) := eshelbyConfocalDeficit a (X u) s
      have hg : DifferentiableAt ℝ G t := by
        have hC : ContDiff ℝ 2 G := by
          simp_rw [G, hDef]
          fun_prop
        exact hC.differentiable (by norm_num) t
      have h0 : G t = 0 := by
        change eshelbyConfocalDeficit a (X t) s = 0
        rw [hDef, ht, hRsq, mul_div_cancel_right₀ _ hd.ne', sub_self]
      have hD := ((hg.hasDerivAt.fun_pow (m + 1)).const_mul W).deriv
      change W * G t ^ (m + 1) = 0 ∧ deriv (fun u => W * G u ^ (m + 1)) t = 0
      rw [hD]
      simp [h0, zero_pow hm.ne']
    obtain ⟨hPl, hDl⟩ := hEdge (-R) (by ring)
    obtain ⟨hPr, hDr⟩ := hEdge R rfl
    have hIBP := weighted_interval_two_parts hP₁ hφ₁ hPl hPr hDl hDr
    have hIntOrder : -R ≤ R := by linarith
    rw [intervalIntegral.integral_of_le hIntOrder, intervalIntegral.integral_of_le hIntOrder,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hIBP
    have hPair (g : Cartesian → ℝ) : (fun t => Ω.indicator g (X t)) = T.indicator (g ∘ X) := by
      funext t
      by_cases ht : X t ∈ Ω <;> simp [ht, T, Function.comp_def]
    simp_rw [hPair, hSec, integral_indicator measurableSet_Ioo]
    simpa only [P₁, φ₁, X, b, Function.comp_def, weighted_line_second_derivative hP,
      weighted_line_second_derivative hφ] using hIBP
  · have hNot (t : ℝ) : X t ∉ Ω := by
      intro ht
      have h := hDef t
      unfold eshelbyConfocalDeficit at h
      change eshelbyConfocalLevel a (X t) s < 1 at ht
      linarith [div_nonneg (sq_nonneg t) hd.le]
    have hZero (g : Cartesian → ℝ) : (fun t => Ω.indicator g (X t)) = 0 :=
      funext fun t => indicator_of_notMem (hNot t) _
    rw [hZero, hZero]

/-- The clipped weighted confocal kernel has a bulk weak Laplacian on its confocal ellipsoid. -/
theorem eshelby_weighted_confocal_clipped_weak_kernel (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m) (s : ℝ) (hs : 0 ≤ s)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ 2 φ) :
    (∫ x, (eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)) *
        ∑ i : Fin 3, fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1)) =
      ∫ x in {x | eshelbyConfocalLevel a x s < 1},
        (4 * ((m : ℝ) + 1)) * deriv (fun t =>
          eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s * φ x := by
  let Ω : Set Cartesian := {x | eshelbyConfocalLevel a x s < 1}
  let C : Set Cartesian := {x | eshelbyConfocalLevel a x s ≤ 1}
  let W := eshelbyConfocalWeight a s
  let P : Cartesian → ℝ := fun x => W * eshelbyConfocalDeficit a x s ^ (m + 1)
  let b (i : Fin 3) : Cartesian := Pi.single i 1
  let H (f : Cartesian → ℝ) (i : Fin 3) (x : Cartesian) := fderiv ℝ (fderiv ℝ f) x (b i) (b i)
  have hP : ContDiff ℝ 2 P := by unfold P eshelbyConfocalDeficit eshelbyConfocalLevel; fun_prop
  have hH {f : Cartesian → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) : Continuous (H f i) :=
    (((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).clm_apply continuous_const
  have hLevel : Continuous (fun x => eshelbyConfocalLevel a x s) := by
    unfold eshelbyConfocalLevel
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2).div_const _
  have hΩ : MeasurableSet Ω := (isOpen_lt hLevel continuous_const).measurableSet
  have hC : IsCompact C := by
    let B := ∑ i, (a i ^ 2 + s)
    refine isCompact_of_isClosed_isBounded (isClosed_le hLevel continuous_const)
      ((isBounded_closedBall (x := 0) (r := Real.sqrt B)).subset ?_)
    intro x hx
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have hi := (Finset.single_le_sum (f := fun j => x j ^ 2 / (a j ^ 2 + s))
      (fun j _ => div_nonneg (sq_nonneg _) (by positivity)) (Finset.mem_univ i)).trans hx
    have hDen : 0 < a i ^ 2 + s := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs
    have hCoord := (div_le_iff₀ hDen).mp hi
    exact (by simpa only [one_mul] using hCoord : x i ^ 2 ≤ a i ^ 2 + s).trans
      (Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _) hs) (Finset.mem_univ i))
  have hSub : Ω ⊆ C := fun _ hx => (show eshelbyConfocalLevel a _ s < 1 from hx).le
  have hLeft (i : Fin 3) : IntegrableOn (fun x => P x * H φ i x) Ω :=
    ((hP.continuous.mul (hH hφ i)).continuousOn.integrableOn_compact hC).mono_set hSub
  have hRight (i : Fin 3) : IntegrableOn (fun x => H P i x * φ x) Ω :=
    (((hH hP i).mul hφ.continuous).continuousOn.integrableOn_compact hC).mono_set hSub
  have hEach (i : Fin 3) : (∫ x in Ω, P x * H φ i x) = ∫ x in Ω, H P i x * φ x := by
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    have hMP : MeasurePreserving E ((volume : Measure ℝ).prod volume) volume := by
      rw [← Measure.volume_eq_prod]
      exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    rw [← integral_indicator hΩ, ← integral_indicator hΩ,
      ← hMP.integral_comp E.measurableEmbedding, ← hMP.integral_comp E.measurableEmbedding]
    have hProdLeft : Integrable (fun z => Ω.indicator (fun x => P x * H φ i x) (E z))
        ((volume : Measure ℝ).prod volume) :=
      (hMP.integrable_comp_emb E.measurableEmbedding).mpr ((integrable_indicator_iff hΩ).mpr (hLeft i))
    have hProdRight : Integrable (fun z => Ω.indicator (fun x => H P i x * φ x) (E z))
        ((volume : Measure ℝ).prod volume) :=
      (hMP.integrable_comp_emb E.measurableEmbedding).mpr ((integrable_indicator_iff hΩ).mpr (hRight i))
    rw [integral_prod_symm _ hProdLeft, integral_prod_symm _ hProdRight]
    exact integral_congr_ae (Eventually.of_forall fun q => weighted_open_slice_pairing a ha m hm s hs i q φ hφ)
  have hCut (x : Cartesian) : W * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1) = Ω.indicator P x := by
    by_cases hx : x ∈ Ω
    · have hDef : 0 ≤ eshelbyConfocalDeficit a x s := sub_nonneg.mpr (show eshelbyConfocalLevel a x s < 1 from hx).le
      simp only [max_eq_right hDef, indicator_of_mem hx, P]
    · have hDef : eshelbyConfocalDeficit a x s ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
      simp [max_eq_left hDef, indicator_of_notMem hx]
  have hCutProd (x : Cartesian) : W * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1) *
      (∑ i, H φ i x) = Ω.indicator (fun y => P y * ∑ i, H φ i y) x := by
    rw [hCut]
    by_cases hx : x ∈ Ω <;> simp [hx]
  change (∫ x, W * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1) * ∑ i, H φ i x) = _
  simp_rw [hCutProd]
  rw [integral_indicator hΩ]
  have hFormula (x : Cartesian) : (∑ i, H P i x) =
      (4 * ((m : ℝ) + 1)) * deriv (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s :=
    eshelby_weighted_confocal_kernel_laplacian a x ha m s hs
  simp_rw [← hFormula, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hLeft i), integral_finsetSum _ (fun i _ => hRight i)]
  exact Finset.sum_congr rfl (fun i _ => hEach i)

end Coelestis.Elasticity
