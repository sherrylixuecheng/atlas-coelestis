import Coelestis.MaterialsResponse.BlochWallSecondVariation
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# MR-22 · Whole-line Bloch-wall coercivity modulo translation

For the actual translated exchange–anisotropy wall, its linearized
first-order square controls the whole-line L² mass of compactly
supported C¹ variations orthogonal to the wall speed. The constant
is the anisotropy coefficient κ² for the square (twice this for the
second variation). Exact orthogonality produces a compactly supported
preimage under the adjoint first-order operator. Its partner square
has the constant positive potential κ².
-/

set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped Topology

namespace Coelestis.MaterialsResponse

private lemma compact_support_bracket {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ a b : ℝ, a < b ∧ support f ⊆ Ioo a b := by
  obtain ⟨l, hl⟩ := hf.bddBelow
  obtain ⟨r, hr⟩ := hf.bddAbove
  refine ⟨min l r - 1, max l r + 1, ?_, ?_⟩
  · linarith [le_trans (min_le_left l r) (le_max_left l r)]
  · intro x hx
    have hx' : x ∈ tsupport f := subset_closure hx
    exact ⟨by linarith [le_trans (min_le_left l r) (hl hx')],
      by linarith [le_trans (hr hx') (le_max_right l r)]⟩

private lemma compact_primitive_bracket {f : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f) (hab : a < b) (hs : support f ⊆ Ioo a b) (hzero : ∫ x, f x = 0) :
    support (fun x => ∫ t in a..x, f t) ⊆ Icc a b := by
  intro x hx
  have hvanish (t : ℝ) (ht : t ∉ Ioo a b) : f t = 0 := by
    by_contra hne
    exact ht (hs (mem_support.mpr hne))
  have habzero : (∫ t in a..b, f t) = 0 :=
    (intervalIntegral.integral_eq_integral_of_support_subset
      (hs.trans Ioo_subset_Ioc_self)).trans hzero
  constructor
  · by_contra! hlt
    apply hx
    calc
      (∫ t in a..x, f t) = ∫ _ in a..x, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => hvanish t ?_
        rw [uIcc_of_ge hlt.le] at ht
        exact fun h => (not_lt_of_ge ht.2) h.1
      _ = 0 := by simp
  · by_contra! hlt
    apply hx
    have hbzero : (∫ t in b..x, f t) = 0 := by
      calc
        (∫ t in b..x, f t) = ∫ _ in b..x, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht => hvanish t ?_
          rw [uIcc_of_le hlt.le] at ht
          exact fun h => (not_lt_of_ge ht.1) h.2
        _ = 0 := by simp
    change (∫ t in a..x, f t) = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a b) (hf.intervalIntegrable b x), habzero, hbzero, add_zero]

private lemma bloch_adjoint_compact_preimage
    (η k b : ℝ → ℝ) (α : ℝ) (hα : 0 < α)
    (hη : Continuous η) (hηs : HasCompactSupport η) (hb : Continuous b)
    (hk : ∀ x, HasDerivAt k (-(b x * k x) / α) x) (hkp : ∀ x, 0 < k x)
    (hOrth : ∫ x, η x * k x = 0) :
    ∃ y z : ℝ → ℝ, HasCompactSupport y ∧ Continuous z ∧
      (∀ x, HasDerivAt y (z x) x) ∧ (∀ x, -α * z x + b x * y x = η x) := by
  obtain ⟨a, d, had, hs⟩ := compact_support_bracket hηs
  let f (x : ℝ) := η x * k x
  let I (x : ℝ) := ∫ t in a..x, f t
  let y (x : ℝ) := -I x / (α * k x)
  let z (x : ℝ) := (b x * y x - η x) / α
  have hkc : Continuous k := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
  have hf : Continuous f := hη.mul hkc
  have hI (x : ℝ) : HasDerivAt I (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a x)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hfs : support f ⊆ Ioo a d := fun x hx =>
    hs (mem_support.mpr (fun h => hx (by simp [f, h])))
  have hIs : support I ⊆ Icc a d := compact_primitive_bracket hf had hfs hOrth
  have hys : HasCompactSupport y := by
    refine (isCompact_Icc : IsCompact (Icc a d)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_Icc)
    intro x hx
    exact hIs (mem_support.mpr (fun h => hx (by simp [y, h])))
  have hy (x : ℝ) : HasDerivAt y (z x) x := by
    have hden : (α * k x) ≠ 0 := (mul_pos hα (hkp x)).ne'
    refine ((hI x).neg.div ((hk x).const_mul α) hden).congr_deriv ?_
    dsimp only [y, z, f, Pi.neg_apply]
    field_simp [hα.ne', (hkp x).ne']
    ring
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have hzc : Continuous z := (hb.mul hyc |>.sub hη).div_const _
  refine ⟨y, z, hys, hzc, hy, fun x => ?_⟩
  dsimp only [z]
  field_simp [hα.ne']
  ring

private lemma compact_sq_integrable {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) := by
  simp only [pow_two]
  change Integrable (f * f)
  exact (hf.mul hf).integrable_of_hasCompactSupport (hs.mul_right (f' := f))

private lemma bloch_paired_energy_residual
    (η w b db y z : ℝ → ℝ) (α κ : ℝ)
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hb : ∀ x, HasDerivAt b (db x) x) (hdb : Continuous db)
    (hy : ∀ x, HasDerivAt y (z x) x) (hz : Continuous z) (hys : HasCompactSupport y)
    (hPartner : ∀ x, α * db x + b x ^ 2 = κ ^ 2)
    (hAdj : ∀ x, -α * z x + b x * y x = η x) :
    let A : ℝ → ℝ := fun x => α * w x + b x * η x
    (∫ x, A x ^ 2) - κ ^ 2 * (∫ x, η x ^ 2) =
      (∫ x, (A x - κ ^ 2 * y x) ^ 2) + α ^ 2 * κ ^ 2 * (∫ x, z x ^ 2) := by
  intro A
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have hws : HasCompactSupport w := by
    rw [← show deriv η = w from funext fun x => (hη x).deriv]
    exact hηs.deriv
  have hzs : HasCompactSupport z := by
    rw [← show deriv y = z from funext fun x => (hy x).deriv]
    exact hys.deriv
  have hAc : Continuous A := (hw.const_mul _).add (hbc.mul hηc)
  have hAs : HasCompactSupport A := by
    change HasCompactSupport (((fun _ : ℝ => α) * w) + b * η)
    exact (hws.mul_left (f := fun _ : ℝ => α)).add (hηs.mul_left (f := b))
  have hy₂ := compact_sq_integrable hyc hys
  have hz₂ := compact_sq_integrable hz hzs
  have hη₂ := compact_sq_integrable hηc hηs
  have hA₂ := compact_sq_integrable hAc hAs
  have hAy : Integrable (fun x => A x * y x) :=
    (hAc.mul hyc).integrable_of_hasCompactSupport (hys.mul_left (f := A))
  let dg (x : ℝ) := db x * y x ^ 2 + 2 * b x * y x * z x
  have hdg (x : ℝ) : HasDerivAt (fun u => b u * y u ^ 2) (dg x) x := by
    simp only [pow_two]
    exact ((hb x).mul ((hy x).mul (hy x))).congr_deriv (by dsimp [dg]; ring)
  have hBys : HasCompactSupport (fun x => b x * y x ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport (b * (y * y))
    exact (hys.mul_right (f' := y)).mul_left (f := b)
  have hdgi : Integrable dg := by
    have hdc : Continuous dg := by dsimp [dg]; fun_prop
    have hss : HasCompactSupport dg := by
      rw [← show deriv (fun x => b x * y x ^ 2) = dg from funext fun x => (hdg x).deriv]
      exact hBys.deriv
    exact hdc.integrable_of_hasCompactSupport hss
  have hdg0 : (∫ x, dg x) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hdg hdgi
    ((hbc.mul (hyc.pow 2)).integrable_of_hasCompactSupport hBys)
  have hPartnerInt : α ^ 2 * (∫ x, z x ^ 2) + κ ^ 2 * (∫ x, y x ^ 2) = ∫ x, η x ^ 2 := by
    calc
      _ = ∫ x, α ^ 2 * z x ^ 2 + κ ^ 2 * y x ^ 2 := by
        rw [integral_add (hz₂.const_mul _) (hy₂.const_mul _), integral_const_mul, integral_const_mul]
      _ = ∫ x, η x ^ 2 + α * dg x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change α ^ 2 * z x ^ 2 + κ ^ 2 * y x ^ 2 = η x ^ 2 + α * dg x
          rw [← hAdj x]
          dsimp only [dg]
          linear_combination -y x ^ 2 * hPartner x
      _ = _ := by rw [integral_add hη₂ (hdgi.const_mul _), integral_const_mul, hdg0, mul_zero, add_zero]
  let dp (x : ℝ) := w x * y x + η x * z x
  have hdp (x : ℝ) : HasDerivAt (fun u => η u * y u) (dp x) x := by
    exact ((hη x).mul (hy x)).congr_deriv (by dsimp [dp])
  have hdpi : Integrable dp :=
    ((hw.mul hyc).integrable_of_hasCompactSupport (hys.mul_left (f := w))).add
      ((hηc.mul hz).integrable_of_hasCompactSupport (hηs.mul_right (f' := z)))
  have hdp0 : (∫ x, dp x) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hdp hdpi
    ((hηc.mul hyc).integrable_of_hasCompactSupport (hys.mul_left (f := η)))
  have hPair : (∫ x, A x * y x) = ∫ x, η x ^ 2 := by
    calc
      _ = ∫ x, η x ^ 2 + α * dp x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change A x * y x = η x ^ 2 + α * dp x
          dsimp only [A, dp]
          linear_combination η x * hAdj x
      _ = _ := by rw [integral_add hη₂ (hdpi.const_mul _), integral_const_mul, hdp0, mul_zero, add_zero]
  have hExpand : (∫ x, (A x - κ ^ 2 * y x) ^ 2) =
      (∫ x, A x ^ 2) - 2 * κ ^ 2 * (∫ x, η x ^ 2) + κ ^ 4 * (∫ x, y x ^ 2) := by
    calc
      _ = ∫ x, (A x ^ 2 - (2 * κ ^ 2) * (A x * y x)) + κ ^ 4 * y x ^ 2 :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
      _ = _ := by
        have hSub : Integrable (fun x => A x ^ 2 - (2 * κ ^ 2) * (A x * y x)) :=
          hA₂.sub (hAy.const_mul _)
        rw [integral_add hSub (hy₂.const_mul _), integral_sub hA₂ (hAy.const_mul _),
          integral_const_mul, integral_const_mul, hPair]
  linear_combination -hExpand - κ ^ 2 * hPartnerInt

/-- Exact residual above the compact Bloch-wall gap, witnessed by the adjoint preimage. -/
theorem blochWall_compact_adjoint_residual (θ η w : ℝ → ℝ) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hOrth : ∫ x, η x * deriv θ x = 0) :
    let A : ℝ → ℝ := fun x => α * w x - κ * Real.cos (θ x) * η x
    ∃ y z : ℝ → ℝ, HasCompactSupport y ∧ Continuous z ∧
      (∀ x, HasDerivAt y (z x) x) ∧
      (∫ x, A x ^ 2) - κ ^ 2 * (∫ x, η x ^ 2) =
        (∫ x, (A x - κ ^ 2 * y x) ^ 2) + α ^ 2 * κ ^ 2 * (∫ x, z x ^ 2) := by
  intro A
  let k (x : ℝ) := Real.sin (θ x)
  let b (x : ℝ) := -κ * Real.cos (θ x)
  let db (x : ℝ) := κ ^ 2 / α * k x ^ 2
  have hWall (x : ℝ) : HasDerivAt θ (κ / α * k x) x := by
    have h := (blochWall_minimizer α κ hα hκ).2.2.1 (x - c)
    have hshift : HasDerivAt (fun t : ℝ => t - c) 1 x := (hasDerivAt_id x).sub_const c
    change HasDerivAt θ (κ / α * Real.sin (θ x)) x
    rw [hθ]
    simpa only [Function.comp_def, mul_one] using h.comp x hshift
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hWall x).continuousAt
  have hηc : Continuous η := continuous_iff_continuousAt.mpr fun x => (hη x).continuousAt
  have hkp (x : ℝ) : 0 < k x := by
    dsimp only [k]
    rw [hθ]
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))
    · linarith [Real.arctan_lt_pi_div_two (Real.exp (κ / α * (x - c)))]
  have hk (x : ℝ) : HasDerivAt k (-(b x * k x) / α) x := by
    refine (hWall x).sin.congr_deriv ?_
    dsimp only [b]
    ring
  have hb (x : ℝ) : HasDerivAt b (db x) x := by
    refine ((hWall x).cos.const_mul (-κ)).congr_deriv ?_
    dsimp only [db, k]
    ring
  have hdb : Continuous db := (Real.continuous_sin.comp hθc).pow 2 |>.const_mul _
  have hbc : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  have hPart (x : ℝ) : α * db x + b x ^ 2 = κ ^ 2 := by
    dsimp only [db, b, k]
    have he : α * (κ ^ 2 / α * Real.sin (θ x) ^ 2) = κ ^ 2 * Real.sin (θ x) ^ 2 := by
      field_simp [hα.ne']
    rw [he]
    linear_combination κ ^ 2 * (Real.sin_sq_add_cos_sq (θ x))
  have hOrthK : ∫ x, η x * k x = 0 := by
    have hv : deriv θ = fun x => κ / α * k x := funext fun x => (hWall x).deriv
    rw [hv] at hOrth
    have hmul : (∫ x, η x * (κ / α * k x)) = κ / α * (∫ x, η x * k x) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hmul] at hOrth
    exact (mul_eq_zero.mp hOrth).resolve_left (div_pos hκ hα).ne'
  obtain ⟨y, z, hys, hz, hy, hAdj⟩ :=
    bloch_adjoint_compact_preimage η k b α hα hηc hηs hbc hk hkp hOrthK
  refine ⟨y, z, hys, hz, hy, ?_⟩
  simpa only [A, b, neg_mul, ← sub_eq_add_neg] using
    bloch_paired_energy_residual η w b db y z α κ hη hw hηs hb hdb hy hz hys hPart hAdj

/-- The whole-line linearized Bloch-wall square controls orthogonal compact test variations. -/
theorem blochWall_coercive_orthogonal_compact (θ η w : ℝ → ℝ) (α κ c : ℝ)
    (hα : 0 < α) (hκ : 0 < κ)
    (hθ : θ = fun x => 2 * Real.arctan (Real.exp (κ / α * (x - c))))
    (hη : ∀ x, HasDerivAt η (w x) x) (hw : Continuous w) (hηs : HasCompactSupport η)
    (hOrth : ∫ x, η x * deriv θ x = 0) :
    κ ^ 2 * (∫ x, η x ^ 2) ≤ ∫ x, (α * w x - κ * Real.cos (θ x) * η x) ^ 2 := by
  obtain ⟨y, z, _, _, _, hResidual⟩ :=
    blochWall_compact_adjoint_residual θ η w α κ c hα hκ hθ hη hw hηs hOrth
  apply sub_nonneg.mp
  rw [hResidual]
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg κ))
      (integral_nonneg fun _ => sq_nonneg _))

end Coelestis.MaterialsResponse
