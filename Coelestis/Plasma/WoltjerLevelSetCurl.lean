import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Coelestis.Plasma.WoltjerBoundedDomainInductionAssembly
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# PL-12 · The zero-extension curl law on a defining-function domain

The open domain is the positive set of a smooth defining function and has
compact closure. The boundary has a quantitative collar: near the zero
level, an interior point is at distance at most a constant times the
defining function from a zero in the closure. Zero tangential potential
on the zero level then makes the differentiated cutoff uniformly bounded.
Interior approximation proves both admissibility and the zero-extension
curl law. A nonvanishing gradient on the zero level supplies the metric
collar by a uniform downhill-segment estimate. A boundary-normal
potential gives the usual potential-curl formula for helicity, and an
explicit family realizes every signed helicity on a nonempty domain.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

open Filter Matrix MeasureTheory Metric Set Space
open scoped ContDiff Convolution NNReal RealInnerProductSpace Topology

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

private theorem smoothTransition_deriv_zero {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
    (eventually_gt_nhds hs).mono fun _ ht => Real.smoothTransition.one_of_one_le ht.le
  rw [heq.deriv_eq, _root_.deriv_const]

private theorem smoothTransition_deriv_bounded :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv le_rfl).continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun s => ?_⟩
  by_cases hn : s ∈ Icc (0 : ℝ) 1
  · exact (show |deriv Real.smoothTransition s| ≤ M by
      simpa only [Real.norm_eq_abs] using hM s hn).trans (le_max_right _ _)
  · rcases not_and_or.mp (show ¬ (0 ≤ s ∧ s ≤ 1) from hn) with hneg | hpos
    · have heq : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds (not_le.mp hneg)).mono fun _ ht =>
          Real.smoothTransition.zero_of_nonpos ht.le
      rw [heq.deriv_eq, _root_.deriv_const, abs_zero]
      exact le_max_left _ _
    · rw [smoothTransition_deriv_zero (not_le.mp hpos), abs_zero]
      exact le_max_left _ _

private theorem curl_continuous {F : Field} (hF : ContDiff ℝ 1 F) :
    Continuous (Space.curl F) := by
  have hPartial (i j : Fin 3) : ContDiff ℝ 0 (∂[i] (fun x => F x j)) :=
    ((contDiff_euclidean.1 hF j).fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (contDiff_euclidean.2 fun i => (hPartial (i + 1) (i + 2)).sub
    (hPartial (i + 2) (i + 1)) : ContDiff ℝ 0 (Space.curl F)).continuous

private theorem curl_mul_field {θ : Point → ℝ} {G : Field} (hθ : Differentiable ℝ θ)
    (hG : Differentiable ℝ G) (x : Point) :
    Space.curl (fun y => θ y • G y) x = θ x • Space.curl G x +
      (Space.grad θ x ⨯ₑ₃ G x) := by
  have hPartial (i j : Fin 3) :
      ∂[i] (fun y => θ y * G y j) x =
        θ x * ∂[i] (fun y => G y j) x + Space.grad θ x i * G x j := by
    have hj := differentiable_euclidean.1 hG j
    change fderiv ℝ (fun y => θ y * G y j) x (Space.basis i) = _
    rw [fderiv_fun_mul (hθ x) (hj x)]
    simp [Space.deriv, Space.grad_apply, mul_comm]
  ext i
  simp only [Space.curl, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hPartial]
  fin_cases i <;> simp [cross_apply] <;> ring

/-- Translating a smooth scalar kernel into the domain interior gives a
valid weak-curl test in each coordinate. The integral of the kernel gradient
cross the field therefore vanishes. -/
theorem woltjer_weak_curl_free_kernel_pairing (Ω : Set Point) (F : WoltjerDomainL2 Ω)
    (hF : WoltjerWeakCurlFree Ω F)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (x : Point)
    (hInside : tsupport (fun y => η (x - y)) ⊆ Ω) (i : Fin 3) :
    (∫ y in Ω, (Space.grad η (x - y) ⨯ₑ₃ F y) i) = 0 := by
  let a (y : Point) := η (x - y)
  let e := EuclideanSpace.single i (1 : ℝ)
  let ψ : Field := fun y => a y • e
  have ha : ContDiff ℝ ∞ a := hη.comp (contDiff_const.sub contDiff_id)
  have hψ : ContDiff ℝ ∞ ψ := ha.smul contDiff_const
  have hSupp : tsupport ψ ⊆ Ω := by
    exact (closure_mono (show Function.support ψ ⊆ Function.support a from fun y hy h =>
      hy (by simp [ψ, h]))).trans hInside
  have hGrad (y : Point) : Space.grad a y = -Space.grad η (x - y) := by
    have hd := ((hη.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv
    change fderiv ℝ a y = _ at hd
    ext j
    simp [Space.grad_apply, Space.deriv, hd]
  have hPoint (y : Point) : ⟪Space.curl ψ y, F y⟫ =
      (Space.grad η (x - y) ⨯ₑ₃ F y) i := by
    change ⟪Space.curl (fun y => a y • e) y, F y⟫ = _
    rw [curl_mul_field (ha.differentiable (by simp)) (differentiable_const e),
      Space.curl_const, Pi.zero_apply, smul_zero, zero_add, hGrad]
    fin_cases i <;> simp [e, cross_apply, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.single] <;> ring
  let test : WoltjerDomainTest Ω := ⟨ψ, hψ, hSupp⟩
  have hZero := hF test
  change (∫ y in Ω, ⟪Space.curl ψ y, F y⟫) = 0 at hZero
  simpa only [hPoint] using hZero

/-- Convolution of the zero extension of an interior weakly curl-free field
with a smooth compactly supported kernel is smooth. Its classical curl is
zero wherever the translated kernel is supported inside the domain. -/
theorem woltjer_weak_curl_free_mollification (Ω : Set Point)
    (hΩ : MeasurableSet Ω) (hK : IsCompact (closure Ω))
    (F : WoltjerDomainL2 Ω) (hF : WoltjerWeakCurlFree Ω F)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hηS : HasCompactSupport η) :
    let Q : Field := fun x => ∫ y in Ω, η (x - y) • F y
    ContDiff ℝ ∞ Q ∧ ∀ x, tsupport (fun y => η (x - y)) ⊆ Ω → Space.curl Q x = 0 := by
  let μ := (volume : Measure Point).restrict Ω
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  let E : Field := Ω.indicator (F : Field)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hE : LocallyIntegrable E volume := by
    apply Integrable.locallyIntegrable
    apply (integrable_indicator_iff hΩ).mpr
    exact MemLp.integrable (by norm_num) (Lp.memLp F)
  let U : Field := E ⋆[L, volume] η
  have hUeq (x : Point) : U x = ∫ y in Ω, η (x - y) • F y := by
    change (E ⋆[L, volume] η) x = _
    rw [convolution_def, ← integral_indicator hΩ]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases hy : y ∈ Ω <;> simp [E, L, hy]
  have hU : ContDiff ℝ ∞ U := hηS.contDiff_convolution_right L hE hη
  have hUEq : U = fun x => ∫ y in Ω, η (x - y) • F y := funext hUeq
  refine ⟨hUEq ▸ hU, ?_⟩
  intro x hx
  rw [← hUEq]
  let D (y : Point) := L.precompR Point (E y) (fderiv ℝ η (x - y))
  have hD : Integrable D volume :=
    (hηS.fderiv ℝ).convolutionExists_right (L.precompR Point) hE
      ((hη.of_le (by simp) : ContDiff ℝ 1 η).continuous_fderiv one_ne_zero) x
  have hDeriv : HasFDerivAt U (∫ y, D y) x :=
    hηS.hasFDerivAt_convolution_right L hE (hη.of_le (by simp)) x
  let coord (i j : Fin 3) : (Point →L[ℝ] EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ _ (Space.basis i))
  have hCoord (i j : Fin 3) (y : Point) :
      coord i j (D y) = Space.grad η (x - y) i * E y j := by
    change (fderiv ℝ η (x - y) (Space.basis i) • E y) j = _
    rfl
  have hInt (i j : Fin 3) : Integrable (fun y => Space.grad η (x - y) i * E y j) volume := by
    simpa only [Function.comp_apply, hCoord] using (coord i j).integrable_comp hD
  have hPart (i j : Fin 3) :
      ∂[i] (fun y => U y j) x = ∫ y, Space.grad η (x - y) i * E y j := by
    have h := ((EuclideanSpace.proj j).hasFDerivAt.comp x hDeriv).fderiv
    change fderiv ℝ (fun y => U y j) x = _ at h
    rw [Space.deriv, h]
    change coord i j (∫ y, D y) = _
    rw [← (coord i j).integral_comp_comm hD]
    simp only [hCoord]
  ext i
  simp only [PiLp.zero_apply]
  change ∂[i + 1] (fun y => U y (i + 2)) x -
    ∂[i + 2] (fun y => U y (i + 1)) x = 0
  rw [hPart, hPart, ← integral_sub (hInt _ _) (hInt _ _)]
  rw [← woltjer_weak_curl_free_kernel_pairing Ω F hF η hη x hx i, ← integral_indicator hΩ]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ Ω
  · fin_cases i <;> simp [E, hy, cross_apply]
  · simp [E, hy]

/-- The Cartesian derivative of a curl-free field is symmetric at a
point, viewed through the Euclidean inner product. -/
theorem woltjer_curl_free_fderiv_symmetric_at_local {F : Field}
    {a : Point} (hF : DifferentiableAt ℝ F a) (hCurl : Space.curl F a = 0) (x y : Point) :
    ⟪Space.basis.repr.symm (fderiv ℝ F a x), y⟫ =
      ⟪Space.basis.repr.symm (fderiv ℝ F a y), x⟫ := by
  have hComp (i j : Fin 3) : ∂[i] (fun x => F x j) a =
      fderiv ℝ F a (Space.basis i) j := by
    rw [Space.deriv_eq_fderiv_basis]
    have hd := ((EuclideanSpace.proj j).hasFDerivAt.comp a hF.hasFDerivAt).fderiv
    change fderiv ℝ (fun x => F x j) a = _ at hd
    rw [hd]
    rfl
  have hPartComm (i j : Fin 3) :
      ∂[i] (fun x => F x j) a = ∂[j] (fun x => F x i) a := by
    have hc (k : Fin 3) : ∂[k + 1] (fun x => F x (k + 2)) a -
        ∂[k + 2] (fun x => F x (k + 1)) a = 0 := by
      change Space.curl F a k = 0
      simp [hCurl]
    fin_cases i <;> fin_cases j <;> try rfl
    · exact sub_eq_zero.mp (hc 2)
    · exact (sub_eq_zero.mp (hc 1)).symm
    · exact (sub_eq_zero.mp (hc 2)).symm
    · exact sub_eq_zero.mp (hc 0)
    · exact sub_eq_zero.mp (hc 1)
    · exact (sub_eq_zero.mp (hc 0)).symm
  induction' y using Space.basis_induction_on with i p q hp hq c p hp
  rotate_left
  · simp
  · simp [inner_add_left, inner_add_right, hp, hq]
  · simp [inner_smul_left, inner_smul_right, hp]
  induction' x using Space.basis_induction_on with j p q hp hq c p hp
  rotate_left
  · simp
  · simp [inner_add_right, ← hp, ← hq]
  · simp [inner_smul_right, ← hp]
  simp only [Space.inner_basis, Space.basis_repr_symm_apply]
  rw [← hComp j i, ← hComp i j]
  exact hPartComm j i

/-- The Cartesian derivative of a curl-free field is symmetric at a
point, viewed through the Euclidean inner product. -/
theorem woltjer_curl_free_fderiv_symmetric_at {F : Field} (hF : Differentiable ℝ F)
    {a : Point} (hCurl : Space.curl F a = 0) (x y : Point) :
    ⟪Space.basis.repr.symm (fderiv ℝ F a x), y⟫ =
      ⟪Space.basis.repr.symm (fderiv ℝ F a y), x⟫ := by
  exact woltjer_curl_free_fderiv_symmetric_at_local (hF a) hCurl x y

/-- The smooth Poincaré lemma on an open convex subset of three-space.
The potential is continuously differentiable throughout that subset. -/
theorem woltjer_convex_curl_free_gradient_on (U : Set Point) (hU : IsOpen U)
    (hConvex : Convex ℝ U) (F : Field) (hF : ContDiffOn ℝ 1 F U)
    (hCurl : ∀ x ∈ U, Space.curl F x = 0) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 1 u U ∧ ∀ x ∈ U, Space.grad u x = F x := by
  let covector : Point → Point →L[ℝ] ℝ := fun x =>
    InnerProductSpace.toDual ℝ Point (Space.basis.repr.symm (F x))
  have hcovector : ContDiffOn ℝ 1 covector U :=
    (InnerProductSpace.toDual ℝ Point).contDiff.comp_contDiffOn
      (Space.basis.repr.symm.contDiff.comp_contDiffOn hF)
  have hFD (x : Point) (hx : x ∈ U) : DifferentiableAt ℝ F x :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hcovectorderiv (a : Point) (ha : a ∈ U) (x y : Point) :
      fderiv ℝ covector a x y = ⟪Space.basis.repr.symm (fderiv ℝ F a x), y⟫ := by
    let E : EuclideanSpace ℝ (Fin 3) →L[ℝ] Point :=
      Space.basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let D : Point →L[ℝ] (Point →L[ℝ] ℝ) :=
      (InnerProductSpace.toDual ℝ Point).toContinuousLinearEquiv.toContinuousLinearMap
    have hG := E.hasFDerivAt.comp a (hFD a ha).hasFDerivAt
    have hd := (D.hasFDerivAt.comp a hG).fderiv
    change fderiv ℝ covector a = _ at hd
    rw [hd]
    rfl
  have hSym (a : Point) (ha : a ∈ U) (x y : Point) :
      fderiv ℝ covector a x y = fderiv ℝ covector a y x := by
    rw [hcovectorderiv a ha, hcovectorderiv a ha]
    exact woltjer_curl_free_fderiv_symmetric_at_local (hFD a ha) (hCurl a ha) x y
  obtain ⟨u, hu⟩ := hConvex.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hcovector.differentiableOn one_ne_zero) hSym
  refine ⟨u, ?_, fun x hx => ?_⟩
  · apply contDiffOn_succ_of_fderivWithin (n := 0)
    · exact fun x hx => (hu x hx).differentiableAt.differentiableWithinAt
    · simp
    · exact (hcovector.of_le (by norm_num) : ContDiffOn ℝ 0 covector U).congr
        (fun x hx => (hu x hx).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn x hx))
  · ext i
    rw [Space.grad_apply, Space.deriv, (hu x hx).fderiv]
    simp [covector, InnerProductSpace.toDual_apply_apply, Space.inner_basis, Space.basis_repr_symm_apply]

/-- The smooth Poincaré lemma on an open convex subset of three-space.
The potential is continuously differentiable throughout that subset. -/
theorem woltjer_convex_curl_free_gradient (U : Set Point) (hU : IsOpen U)
    (hConvex : Convex ℝ U) (F : Field) (hF : ContDiff ℝ 1 F)
    (hCurl : ∀ x ∈ U, Space.curl F x = 0) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 1 u U ∧ ∀ x ∈ U, Space.grad u x = F x := by
  exact woltjer_convex_curl_free_gradient_on U hU hConvex F hF.contDiffOn hCurl

/-- Smooth mollification gives a scalar potential on every convex interior
region whose translated kernel supports remain in the original domain. -/
theorem woltjer_weak_curl_free_mollification_gradient (Ω U : Set Point)
    (hΩ : MeasurableSet Ω) (hK : IsCompact (closure Ω))
    (hU : IsOpen U) (hConvex : Convex ℝ U)
    (F : WoltjerDomainL2 Ω) (hF : WoltjerWeakCurlFree Ω F)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hηS : HasCompactSupport η)
    (hInside : ∀ x ∈ U, tsupport (fun y => η (x - y)) ⊆ Ω) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 1 u U ∧
      ∀ x ∈ U, Space.grad u x = ∫ y in Ω, η (x - y) • F y := by
  obtain ⟨hSmooth, hCurl⟩ := woltjer_weak_curl_free_mollification Ω hΩ hK F hF η hη hηS
  exact woltjer_convex_curl_free_gradient U hU hConvex _
    (hSmooth.of_le (by simp)) (fun x hx => hCurl x (hInside x hx))

/-- A scalar potential defined and continuously differentiable on a larger
ball has a globally continuously differentiable representative with the
same gradient on the smaller ball. -/
theorem woltjer_gradient_extend_ball {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (u : Point → ℝ) (hu : ContDiffOn ℝ 1 u (ball (0 : Point) R)) :
    ∃ v : Point → ℝ, ContDiff ℝ 1 v ∧
      ∀ x ∈ ball (0 : Point) r, Space.grad v x = Space.grad u x := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hsR : s < R := by dsimp [s]; linarith
  have hs : 0 < s := hr.trans hrs
  have hDen : 0 < s ^ 2 - r ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hr.le hs.le).mpr hrs)
  let θ (x : Point) := Real.smoothTransition ((s ^ 2 - ‖x‖ ^ 2) / (s ^ 2 - r ^ 2))
  have hθ : ContDiff ℝ 1 θ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  let v (x : Point) := θ x * u x
  have hOne (x : Point) (hx : x ∈ ball (0 : Point) r) : θ x = 1 := by
    have hxn : ‖x‖ < r := mem_ball_zero_iff.mp hx
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hDen).mpr (by
      linarith only [(sq_lt_sq₀ (norm_nonneg x) hr.le).mpr hxn]))
  have hZero (x : Point) (hx : s ≤ ‖x‖) : θ x = 0 := by
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((sq_le_sq₀ hs.le (norm_nonneg x)).mpr hx)) hDen.le)
  refine ⟨v, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ ball (0 : Point) R
    · exact hθ.contDiffAt.mul ((hu x hx).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hxn : R ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
      have hNear : ∀ᶠ y in 𝓝 x, s < ‖y‖ :=
        continuous_norm.continuousAt.eventually (Ioi_mem_nhds (hsR.trans_le hxn))
      have he : v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        hNear.mono fun y hy => by simp [v, hZero y hy.le]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
  · have hEq : v =ᶠ[𝓝 x] u :=
      (show ∀ᶠ y in 𝓝 x, y ∈ ball (0 : Point) r from isOpen_ball.mem_nhds hx).mono
        fun y hy => by simp [v, hOne y hy]
    ext i
    simp only [Space.grad_apply, Space.deriv, hEq.fderiv_eq]

/-- Normalized bump mollification converges in pairing against an integrable
bounded field. An eventual bound on the ratio of the outer and inner
radii gives almost-everywhere convergence on the bounded factor. -/
theorem woltjer_tendsto_mollified_pairing (F G : Field)
    (hF : Integrable F volume) (hG : Integrable G volume)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, ‖G x‖ ≤ M)
    (bump : ℕ → ContDiffBump (0 : Point)) (ratio : ℝ)
    (hBump : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0))
    (hRatio : ∀ᶠ n in atTop, (bump n).rOut ≤ ratio * (bump n).rIn) :
    Tendsto (fun n => ∫ x, ⟪G x, ∫ y, (bump n).normed volume (x - y) • F y⟫)
      atTop (𝓝 (∫ x, ⟪G x, F x⟫)) := by
  let η (n : ℕ) := (bump n).normed (volume : Measure Point)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let Q (n : ℕ) (y : Point) := (η n ⋆[L, volume] G) y
  have hη (n : ℕ) : Integrable (η n) volume := (bump n).integrable_normed
  have hNorm (n : ℕ) (x : Point) : ‖Q n x‖ ≤ M := by
    have hInt : Integrable (fun y => η n y • G (x - y)) volume :=
      (bump n).hasCompactSupport_normed.convolutionExists_left L (bump n).continuous_normed
        hG.locallyIntegrable x
    calc
      _ ≤ ∫ y, ‖η n y • G (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, η n y * M := by
        apply integral_mono hInt.norm ((hη n).mul_const M)
        intro y
        change ‖η n y • G (x - y)‖ ≤ η n y * M
        rw [norm_smul, Real.norm_of_nonneg ((bump n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hBound _) ((bump n).nonneg_normed y)
      _ = M := by
        rw [integral_mul_const, (bump n).integral_normed, one_mul]
  have hPoint : ∀ᵐ x ∂volume, Tendsto (fun n => ⟪Q n x, F x⟫) atTop (𝓝 ⟪G x, F x⟫) := by
    have hQ : ∀ᵐ x ∂(volume : Measure Point), Tendsto (fun n => Q n x) atTop (𝓝 (G x)) :=
      ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hBump hRatio hG.locallyIntegrable
    exact hQ.mono fun _ hx => hx.inner tendsto_const_nhds
  have hT : Tendsto (fun n => ∫ x, ⟪Q n x, F x⟫) atTop (𝓝 (∫ x, ⟪G x, F x⟫)) :=
    tendsto_integral_of_dominated_convergence (fun x => M * ‖F x‖)
      (fun n => ((hη n).aestronglyMeasurable.convolution L hG.aestronglyMeasurable).inner
        hF.aestronglyMeasurable)
      (hF.norm.const_mul M) (fun n => Eventually.of_forall fun x =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hNorm n x) (norm_nonneg _))) hPoint
  refine hT.congr' (Eventually.of_forall fun n => ?_)
  let K (x y : Point) := η n (x - y) • F y
  have hK : Integrable (Function.uncurry K) (volume.prod volume) :=
    hF.convolution_integrand L.flip (hη n)
  have hIG : AEStronglyMeasurable (fun p : Point × Point => G p.1) (volume.prod volume) :=
    hG.aestronglyMeasurable.comp_fst
  have hPair : Integrable (Function.uncurry (fun x y => ⟪G x, K x y⟫)) (volume.prod volume) :=
    (hK.norm.const_mul M).mono' (hIG.inner hK.aestronglyMeasurable)
      (Eventually.of_forall fun p => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hBound p.1) (norm_nonneg _)))
  have hKAt (x : Point) : Integrable (K x) volume :=
    (bump n).hasCompactSupport_normed.convolutionExists_right L.flip hF.locallyIntegrable
      ((bump n).contDiff_normed (n := 0)).continuous x
  have hVAt (y : Point) : Integrable (fun x => η n (y - x) • G x) volume :=
    (bump n).hasCompactSupport_normed.convolutionExists_right L.flip hG.locallyIntegrable
      ((bump n).contDiff_normed (n := 0)).continuous y
  have hSym (x y : Point) : η n (x - y) = η n (y - x) := by
    rw [← neg_sub y x]
    exact (bump n).normed_neg (y - x)
  symm
  calc
    _ = ∫ x, ∫ y, ⟪G x, K x y⟫ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        ((innerSL ℝ (G x)).integral_comp_comm (hKAt x)).symm
    _ = ∫ y, ∫ x, ⟪G x, K x y⟫ := integral_integral_swap hPair
    _ = ∫ y, ⟪Q n y, F y⟫ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      have hQeq : Q n y = ∫ x, η n (y - x) • G x := convolution_lsmul_swap
      change (∫ x, ⟪G x, K x y⟫) = ⟪Q n y, F y⟫
      rw [hQeq, real_inner_comm (F y) _]
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
        ((innerSL ℝ (F y)).integral_comp_comm (hVAt y))
      change ⟪G x, η n (x - y) • F y⟫ = ⟪F y, η n (y - x) • G x⟫
      rw [real_inner_smul_right, real_inner_smul_right, hSym, real_inner_comm (G x) (F y)]

/-- Radial integration gives a globally smooth potential whose gradient
recovers the field on any star-shaped region where its curl vanishes. -/
theorem woltjer_star_shaped_curl_free_gradient (U : Set Point) (p : Point)
    (hStar : StarConvex ℝ p U) (F : Field) (hF : ContDiff ℝ 1 F)
    (hCurl : ∀ x ∈ U, Space.curl F x = 0) :
    ∃ u : Point → ℝ, ContDiff ℝ 1 u ∧ ∀ x ∈ U, Space.grad u x = F x := by
  let G (x : Point) := Space.basis.repr.symm (F x)
  let path (x : Point) (t : ℝ) := p + t • (x - p)
  let f (x : Point) (t : ℝ) := ⟪G (path x t), x - p⟫
  let u (x : Point) := ∫ t in Icc (0 : ℝ) 1, f x t
  have hG : ContDiff ℝ 1 G := Space.basis.repr.symm.contDiff.comp hF
  have hDiff : ∀ a : Point, fderiv ℝ G a =
      (Space.basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp (fderiv ℝ F a) := by
    intro a
    exact ((Space.basis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp a
      ((hF.differentiable one_ne_zero a).hasFDerivAt)).fderiv
  have hf : ContDiff ℝ 1 (Function.uncurry f) := by
    have hPath : ContDiff ℝ 1 (fun q : Point × ℝ => path q.1 q.2) :=
      contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
    exact (hG.comp hPath).inner ℝ (contDiff_fst.sub contDiff_const)
  have hMeasure : (volume : Measure ℝ) (Icc 0 1) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hSmooth : ContDiff ℝ 1 u := hf.parametric_integral isCompact_Icc Subset.rfl hMeasure
  refine ⟨u, hSmooth, fun x hx => ?_⟩
  have hInside (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path x t ∈ U := by
    have h := hStar hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hEq : path x t = (1 - t) • p + t • x := by
      dsimp [path]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hEq]
    exact h
  have hDeriv := hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (u := univ) (x₀ := x) (f := f) univ_mem isCompact_Icc hMeasure Subset.rfl hf.contDiffOn
  have hPartial (t : ℝ) (v : Point) :
      fderiv ℝ (fun y => f y t) x v = ⟪G (path x t), v⟫ +
        t * ⟪fderiv ℝ G (path x t) v, x - p⟫ := by
    have hPath : HasFDerivAt (fun y : Point => path y t) (t • ContinuousLinearMap.id ℝ Point) x :=
      (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
    have hg := (hG.differentiable one_ne_zero (path x t)).hasFDerivAt.comp x hPath
    have h := (hg.inner ℝ ((hasFDerivAt_id x).sub_const p)).fderiv
    change fderiv ℝ (fun y => f y t) x = _ at h
    rw [h]
    simp [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, real_inner_smul_left]
  have hCLM : IntegrableOn (fun t => fderiv ℝ (fun y => f y t) x) (Icc 0 1) := by
    have hCont := (hf.contDiffOn (s := (univ : Set Point) ×ˢ Icc (0 : ℝ) 1)).fderiv_left
      isOpen_univ (n := 0)
    have hSlice := ContinuousOn.uncurry_left (f := fun a t => fderiv ℝ (fun y => f y t) a)
      x (mem_univ x) hCont.continuousOn
    exact hSlice.integrableOn_compact isCompact_Icc
  ext i
  rw [Space.grad_apply, Space.deriv_eq_fderiv_basis, hDeriv.fderiv, ContinuousLinearMap.integral_apply hCLM]
  let g (t : ℝ) := t * ⟪G (path x t), Space.basis i⟫
  have htime (t : ℝ) : HasDerivAt (fun s => path x s) (x - p) t := by
    simpa [path] using (((hasDerivAt_id t).smul_const (x - p))).const_add p
  have hgd (t : ℝ) : HasDerivAt g
      (⟪G (path x t), Space.basis i⟫ + t * ⟪fderiv ℝ G (path x t) (x - p), Space.basis i⟫) t := by
    have hg := (hG.differentiable one_ne_zero (path x t)).hasFDerivAt.comp_hasDerivAt t (htime t)
    have hc : HasDerivAt (fun _ : ℝ => Space.basis i) 0 t := hasDerivAt_const t (Space.basis i)
    have hm := (hasDerivAt_id t).mul (hg.inner ℝ hc)
    change HasDerivAt g _ t at hm
    simpa only [id_eq, Function.comp_apply, inner_zero_right, zero_add, one_mul, add_comm] using hm
  let d (t : ℝ) := fderiv ℝ (fun y => f y t) x (Space.basis i)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d t) t := by
    have hSym := woltjer_curl_free_fderiv_symmetric_at (hF.differentiable one_ne_zero)
      (hCurl _ (hInside t ht)) (Space.basis i) (x - p)
    have hApply (a v : Point) : fderiv ℝ G a v = Space.basis.repr.symm (fderiv ℝ F a v) := by
      rw [hDiff]
      rfl
    simp only [← hApply] at hSym
    change HasDerivAt g (fderiv ℝ (fun y => f y t) x (Space.basis i)) t
    rw [hPartial, hSym]
    exact hgd t
  have hInterval : IntervalIntegrable d volume (0 : ℝ) 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    exact (ContinuousLinearMap.apply ℝ ℝ (Space.basis i)).integrable_comp
      (μ := (volume : Measure ℝ).restrict (Icc 0 1)) hCLM
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa [uIcc_of_le zero_le_one] using ht)) hInterval
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hInt
  change (∫ t in Icc (0 : ℝ) 1, d t) = F x i
  rw [hInt]
  simp [g, G, path, Space.inner_basis]

private theorem levelCut_grad {d : ℕ} {ρ : Space d → ℝ} (hρ : Differentiable ℝ ρ)
    (k : ℝ) (x : Space d) :
    Space.grad (fun y => Real.smoothTransition (k * ρ y - 1)) x =
      (k * deriv Real.smoothTransition (k * ρ x - 1)) • Space.grad ρ x := by
  have hs : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hdρ : HasFDerivAt (fun y => k * ρ y - 1) (k • fderiv ℝ ρ x) x := by
    have hd : HasFDerivAt (fun y => k * ρ y) (k • fderiv ℝ ρ x) x :=
      (hρ x).hasFDerivAt.const_smul k
    exact hd.sub_const 1
  have hF := (hs (k * ρ x - 1)).hasDerivAt.hasFDerivAt.comp x hdρ
  change HasFDerivAt (fun y => Real.smoothTransition (k * ρ y - 1)) _ x at hF
  ext i
  rw [Space.grad_apply, Space.deriv_eq, hF.fderiv]
  simp [Space.grad_apply, Space.deriv, ContinuousLinearMap.smulRight_apply]
  <;> ring

private theorem levelCut_support {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : Space d → ℝ} (hρ : Continuous ρ) {k : ℝ} (hk : 0 < k) (G : Space d → E) :
    tsupport (fun x => Real.smoothTransition (k * ρ x - 1) • G x) ⊆ {x | 0 < ρ x} := by
  have hs : Function.support (fun x => Real.smoothTransition (k * ρ x - 1) • G x) ⊆
      {x | 1 ≤ k * ρ x} := by
    intro x hx
    by_contra h
    have hlt : k * ρ x < 1 := not_le.mp h
    exact hx (by simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le)])
  have hClosed : IsClosed {x | 1 ≤ k * ρ x} :=
    isClosed_le continuous_const (continuous_const.mul hρ)
  exact (closure_minimal hs hClosed).trans fun _ hx =>
    pos_of_mul_pos_right (zero_lt_one.trans_le hx) hk.le

private theorem levelCut_curl {ρ : Point → ℝ} {G : Field} (hρ : Differentiable ℝ ρ)
    (hG : Differentiable ℝ G) (k : ℝ) (x : Point) :
    let θ := fun y => Real.smoothTransition (k * ρ y - 1)
    Space.curl (fun y => θ y • G y) x = θ x • Space.curl G x +
      (k * deriv Real.smoothTransition (k * ρ x - 1)) • (Space.grad ρ x ⨯ₑ₃ G x) := by
  dsimp only
  have hS := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hθ : Differentiable ℝ (fun y => Real.smoothTransition (k * ρ y - 1)) :=
    hS.comp ((hρ.const_mul k).sub_const 1)
  rw [curl_mul_field hθ hG, levelCut_grad hρ]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

private theorem contDiff_grad_local {d : ℕ} {n : ℕ∞ω} {ρ : Space d → ℝ}
    (hρ : ContDiff ℝ (n + 1) ρ) : ContDiff ℝ n (Space.grad ρ) := by
  unfold Space.grad
  apply ContDiff.fun_comp
  · fun_prop
  · exact Space.deriv_contDiff hρ

/-- A regular zero level on the compact closure of the positive set supplies
a metric collar. Move in the normalized downhill direction and use uniform
continuity of the gradient to reach the zero level within linear distance. -/
theorem woltjer_regular_level_metric_collar {d : ℕ} (ρ : Space d → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x, 0 < ρ x → ρ x < δ →
      ∃ y ∈ closure {x | 0 < ρ x}, ρ y = 0 ∧ dist x y ≤ C * ρ x := by
  let K : Set (Space d) := closure {x | 0 < ρ x}
  by_cases hNonempty : K.Nonempty
  swap
  · exact ⟨1, 0, zero_lt_one, le_rfl, fun x hx _ =>
      (hNonempty ⟨x, subset_closure hx⟩).elim⟩
  have hρ' : ContDiff ℝ (0 + 1) ρ := hρ.of_le (by simp)
  have hg : Continuous (Space.grad ρ) := (contDiff_grad_local (n := 0) hρ').continuous
  let size (x : Space d) := max (ρ x) ‖Space.grad ρ x‖
  have hs : Continuous size := hρ.continuous.max hg.norm
  obtain ⟨z, hz, hzMin⟩ := hK.exists_isMinOn hNonempty hs.continuousOn
  let m := size z
  have hNonneg : {x | 0 < ρ x} ⊆ {x | 0 ≤ ρ x} := fun _ hx => (show 0 < ρ _ from hx).le
  have hzNonneg : 0 ≤ ρ z :=
    closure_minimal hNonneg (isClosed_le continuous_const hρ.continuous) hz
  have hm : 0 < m := by
    rcases hzNonneg.eq_or_lt with hzero | hpos
    · exact (norm_pos_iff.mpr (hReg z hz hzero.symm)).trans_le (le_max_right _ _)
    · exact hpos.trans_le (le_max_left _ _)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨ε, hε, hUnif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Space d) (r + 1)).uniformContinuousOn_of_continuous hg.continuousOn)
    (m / 2) (half_pos hm)
  let δ := min m (min 1 ε * m / 3)
  have hδ : 0 < δ := lt_min hm (by positivity)
  refine ⟨δ, 3 / m, hδ, by positivity, fun x hx hxδ => ?_⟩
  have hxK : x ∈ K := subset_closure hx
  have hxm : m ≤ ‖Space.grad ρ x‖ := by
    have hSize : m ≤ size x := (isMinOn_iff.mp hzMin) x hxK
    have hxSmall : ρ x < m := hxδ.trans_le (min_le_left _ _)
    exact (le_max_iff.mp hSize).resolve_left (not_le.mpr hxSmall)
  have hgpos : 0 < ‖Space.grad ρ x‖ := hm.trans_le hxm
  let e := (‖Space.grad ρ x‖⁻¹ : ℝ) • Space.grad ρ x
  let dir := Space.basis.repr.symm e
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgpos.le), inv_mul_cancel₀ hgpos.ne']
  have hd : ‖dir‖ = 1 := Space.basis.repr.symm.norm_map e |>.trans he
  let path (t : ℝ) := x - t • dir
  let g (t : ℝ) := ρ (path t)
  let s := (3 / m) * ρ x
  have hsPos : 0 < s := mul_pos (div_pos (by norm_num) hm) hx
  have hsSmall : s < min 1 ε := by
    have h := hxδ.trans_le (min_le_right m (min 1 ε * m / 3))
    have h' := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp
      (show ρ x < min 1 ε * m / 3 from h)
    calc
      s = (ρ x * 3) / m := by dsimp [s]; ring
      _ < min 1 ε := (div_lt_iff₀ hm).mpr h'
  have hdist (t : ℝ) (ht : 0 ≤ t) : dist (path t) x = t := by
    rw [_root_.dist_eq_norm]
    change ‖x - t • dir - x‖ = t
    have heq : x - t • dir - x = -(t • dir) := by abel
    rw [heq, norm_neg, norm_smul, hd, mul_one, Real.norm_of_nonneg ht]
  have hPath : Continuous path := continuous_const.sub (continuous_id.smul continuous_const)
  have hgc : Continuous g := hρ.continuous.comp hPath
  have hDerivative (t : ℝ) : HasDerivAt g (-⟪Space.grad ρ (path t), e⟫) t := by
    have hPath' : HasDerivAt path (-dir) t := by
      have hp := (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const dir)
      change HasDerivAt path _ t at hp
      simpa only [one_smul, zero_sub] using hp
    have h := ((hρ.differentiable (by simp) (path t)).hasFDerivAt.comp_hasDerivAt t hPath')
    change HasDerivAt g _ t at h
    simpa only [map_neg, ← Space.grad_inner_repr_eq, dir, LinearIsometryEquiv.apply_symm_apply] using h
  have hDrop (t : ℝ) (ht : t ∈ Icc 0 s) : deriv g t ≤ -(m / 2) := by
    have hxR : dist x (0 : Space d) ≤ r := hr hxK
    have htR : path t ∈ closedBall (0 : Space d) (r + 1) := by
      change dist (path t) 0 ≤ r + 1
      have htriangle := dist_triangle (path t) x 0
      rw [hdist t ht.1] at htriangle
      linarith only [htriangle, hxR, ht.2, hsSmall.trans_le (min_le_left _ _)]
    have hNear : dist (Space.grad ρ (path t)) (Space.grad ρ x) < m / 2 :=
      hUnif (path t) htR x (show dist x 0 ≤ r + 1 by linarith)
        (by rw [hdist t ht.1]; exact ht.2.trans_lt (hsSmall.trans_le (min_le_right _ _)))
    have hError : |⟪Space.grad ρ (path t) - Space.grad ρ x, e⟫| < m / 2 := by
      apply (abs_real_inner_le_norm _ _).trans_lt
      simpa only [he, mul_one, _root_.dist_eq_norm] using hNear
    have hBase : ⟪Space.grad ρ x, e⟫ = ‖Space.grad ρ x‖ := by
      dsimp [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hgpos.ne'] <;> ring
    rw [inner_sub_left, hBase] at hError
    rw [(hDerivative t).deriv]
    have hLow := (abs_lt.mp hError).1
    linarith
  have hDecrease (a b : ℝ) (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) (hab : a < b) :
      g b - g a ≤ -(m / 2) * (b - a) := by
    obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope g hab hgc.continuousOn
      (fun t _ => (hDerivative t).differentiableAt.differentiableWithinAt)
    have hc' : c ∈ Icc 0 s := ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
    have h := hDrop c hc'
    rw [hSlope] at h
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp h
  have hgZero : g 0 = ρ x := by simp [g, path]
  have hgs : g s < 0 := by
    have h := hDecrease 0 s ⟨le_rfl, hsPos.le⟩ ⟨hsPos.le, le_rfl⟩ hsPos
    rw [hgZero, sub_zero] at h
    have hScale : -(m / 2) * s = -((3 / 2) * ρ x) := by
      dsimp [s]
      field_simp [hm.ne'] <;> ring
    rw [hScale] at h
    linarith
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hsPos.le hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (g s) (g 0) from ⟨hgs.le, by rw [hgZero]; exact hx.le⟩)
  have htPos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro h
    have h' := ht0
    rw [← h, hgZero] at h'
    exact hx.ne' h'
  have hImage : path '' Ioo 0 t ⊆ {x | 0 < ρ x} := by
    rintro _ ⟨a, ha, rfl⟩
    change 0 < g a
    have h := hDecrease a t ⟨ha.1.le, ha.2.le.trans ht.2⟩ ht ha.2
    rw [ht0, zero_sub] at h
    have : -(m / 2) * (t - a) < 0 := mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ha.2)
    linarith
  have htClosure : t ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo htPos.ne]
    exact ⟨htPos.le, le_rfl⟩
  have hy : path t ∈ K := (closure_mono hImage)
    (image_closure_subset_closure_image hPath ⟨t, htClosure, rfl⟩)
  exact ⟨path t, hy, ht0, by rw [dist_comm, hdist t ht.1]; exact ht.2⟩

private theorem vanishing_le_level_of_collar {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : Space d → ℝ} {W : Space d → E}
    (hW : ContDiff ℝ 1 W) (hK : IsCompact (closure {x | 0 < ρ x}))
    (hVanishing : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → W x = 0)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCollar : ∀ x, 0 < ρ x → ρ x < δ →
      ∃ y ∈ closure {x | 0 < ρ x}, ρ y = 0 ∧ dist x y ≤ C * ρ x) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 < ρ x → ‖W x‖ ≤ M * ρ x := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Space d) r).exists_bound_of_continuousOn
    (hW.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hW.continuous.continuousOn
  refine ⟨max (max 0 L * C) (max 0 A / δ), ?_, fun x hx => ?_⟩
  · exact (mul_nonneg (le_max_left _ _) hC).trans (le_max_left _ _)
  have hxK : x ∈ closure {x | 0 < ρ x} := subset_closure hx
  change ‖W x‖ ≤ _
  by_cases hxδ : ρ x < δ
  · obtain ⟨y, hy, hyρ, hdist⟩ := hCollar x hx hxδ
    have hWy : W y = 0 := hVanishing y hy hyρ
    calc
      ‖W x‖ = ‖W x - W y‖ := by rw [hWy, sub_zero]
      _ ≤ max 0 L * ‖x - y‖ := (convex_closedBall (0 : Space d) r).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hW.differentiable one_ne_zero z)
        (fun z hz => (hL z hz).trans (le_max_right _ _)) (hr hy) (hr hxK)
      _ ≤ (max 0 L * C) * ρ x := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa only [_root_.dist_eq_norm] using hdist) (le_max_left _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le
  · calc
      ‖W x‖ ≤ max 0 A := (hA x hxK).trans (le_max_right _ _)
      _ = (max 0 A / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ (max 0 A / δ) * ρ x :=
        mul_le_mul_of_nonneg_left (le_of_not_gt hxδ) (div_nonneg (le_max_left _ _) hδ.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le

private theorem div_continuous {d : ℕ} {F : Space d → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    Continuous (Space.div F) := by
  unfold Space.div
  exact continuous_finsetSum _ fun i _ =>
    (((contDiff_euclidean.1 hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Interior cutoffs approximate a classical tangent field and its
divergence. The approximate divergences have a uniform bound and their
supports stay in the open domain. The field convergence and bound hold
up to and across the zero level using zero extension. -/
theorem woltjer_regular_level_tangent_cutoff {d : ℕ} (ρ : Space d → ℝ) (F : Space d → EuclideanSpace ℝ (Fin d))
    (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, F x⟫ = 0) :
    ∃ (Q : ℕ → Space d → EuclideanSpace ℝ (Fin d)) (A : ℝ),
      (∀ n, ContDiff ℝ 1 (Q n)) ∧
      (∀ n, tsupport (Q n) ⊆ {x | 0 < ρ x}) ∧
      (∀ n x, ‖Q n x‖ ≤ ‖F x‖) ∧
      (∀ x, Tendsto (fun n => Q n x) atTop
        (𝓝 ({x | 0 < ρ x}.indicator F x))) ∧
      (∀ n x, x ∈ {x | 0 < ρ x} → ‖Space.div (Q n) x‖ ≤ A) ∧
      ∀ x, x ∈ {x | 0 < ρ x} →
        Tendsto (fun n => Space.div (Q n) x) atTop (𝓝 (Space.div F x)) := by
  let Ω : Set (Space d) := {x | 0 < ρ x}
  obtain ⟨δ, C, hδ, hC, hCollar⟩ := woltjer_regular_level_metric_collar ρ hρ hK hReg
  have hρ' : ContDiff ℝ (1 + 1) ρ := hρ.of_le (by simp)
  have hNormal : ContDiff ℝ 1 (fun x => ⟪Space.grad ρ x, F x⟫) :=
    (contDiff_grad_local (n := 1) hρ').inner ℝ hF
  obtain ⟨M, hM, hFactor⟩ :=
    vanishing_le_level_of_collar hNormal hK hTan hδ hC hCollar
  obtain ⟨L, hL, hTransition⟩ := smoothTransition_deriv_bounded
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (div_continuous hF).continuousOn
  let B := max 0 A
  have hBase (x : Space d) (hx : x ∈ Ω) : ‖Space.div F x‖ ≤ B :=
    (hA x (subset_closure hx)).trans (le_max_right _ _)
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  let θ (n : ℕ) (x : Space d) := Real.smoothTransition (k n * ρ x - 1)
  let Q (n : ℕ) : Space d → EuclideanSpace ℝ (Fin d) := fun x => θ n x • F x
  have hθS (n : ℕ) : ContDiff ℝ 1 (θ n) := by
    have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
    have harg : ContDiff ℝ 1 (fun x => k n * ρ x - 1) :=
      (contDiff_const.mul hρ₁).sub contDiff_const
    exact (Real.smoothTransition.contDiff (n := 1)).comp harg
  have hQS (n : ℕ) : ContDiff ℝ 1 (Q n) := (hθS n).smul hF
  have hDiv (n : ℕ) (x : Space d) : Space.div (Q n) x =
      (k n * deriv Real.smoothTransition (k n * ρ x - 1)) * ⟪Space.grad ρ x, F x⟫ +
        θ n x * Space.div F x := by
    change Space.div (fun y => θ n y • F y) x = _
    rw [Space.div_fun_smul (θ n) F ((hθS n).differentiable one_ne_zero)
      (hF.differentiable one_ne_zero), levelCut_grad (hρ.differentiable (by simp)), real_inner_smul_left]
  have hBound (n : ℕ) (x : Space d) (hx : x ∈ Ω) :
      ‖Space.div (Q n) x‖ ≤ 2 * L * M + B := by
    rw [hDiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hDeep : 2 < k n * ρ x
      · rw [smoothTransition_deriv_zero (show 1 < k n * ρ x - 1 by linarith),
          mul_zero, zero_mul, norm_zero]
        positivity
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk n).le, Real.norm_eq_abs (deriv _ _)]
        calc
          _ ≤ (k n * L) * (M * ρ x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hTransition _) (hk n).le)
              (hFactor x hx) (norm_nonneg _) (mul_nonneg (hk n).le hL)
          _ = (k n * ρ x) * (L * M) := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using
              (mul_le_mul_of_nonneg_right (le_of_not_gt hDeep) (mul_nonneg hL hM))
    · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_mul (Real.smoothTransition.le_one _) (hBase x hx)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hDivLim (x : Space d) (hx : x ∈ Ω) :
      Tendsto (fun n => Space.div (Q n) x) atTop (𝓝 (Space.div F x)) := by
    have hx' : 0 < ρ x := hx
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hNk : (N : ℝ) < k n := by dsimp [k]; linarith
    have hDeep := (div_lt_iff₀ hx').mp (hN.trans hNk)
    have hOne : θ n x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hDiv, hOne, smoothTransition_deriv_zero (show 1 < k n * ρ x - 1 by linarith),
      mul_zero, zero_mul, zero_add, one_mul]
  refine ⟨Q, 2 * L * M + B, hQS, fun n => levelCut_support hρ.continuous (hk n) F,
    ?_, ?_, hBound, hDivLim⟩
  · intro n x
    rw [show Q n x = θ n x • F x by rfl, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · intro x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      have hx' : 0 < ρ x := hx
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hNk : (N : ℝ) < k n := by dsimp [k]; linarith
      have hDeep := (div_lt_iff₀ hx').mp (hN.trans hNk)
      have hOne : θ n x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [Q, hOne]
    · rw [indicator_of_notMem hx]
      have hx' : ρ x ≤ 0 := le_of_not_gt hx
      refine tendsto_const_nhds.congr (fun n => ?_)
      have hθ : θ n x = 0 := Real.smoothTransition.zero_of_nonpos
        (by have hm := mul_nonpos_of_nonneg_of_nonpos (hk n).le hx'; linarith)
      simp [Q, hθ]

/-- A tangent field on a bounded regular level domain has zero integrated
divergence. The dimension is arbitrary and the proof uses interior cutoffs. -/
theorem woltjer_regular_level_tangent_divergence_integral_zero {d : ℕ} (ρ : Space d → ℝ) (F : Space d → EuclideanSpace ℝ (Fin d))
    (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, F x⟫ = 0) :
    (∫ x in {x | 0 < ρ x}, Space.div F x) = 0 := by
  let Ω : Set (Space d) := {x | 0 < ρ x}
  let μ := (volume : Measure (Space d)).restrict Ω
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure (Space d)).restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  have hAE : ∀ᵐ x ∂μ, x ∈ Ω :=
    ae_restrict_mem (isOpen_lt continuous_const hρ.continuous).measurableSet
  obtain ⟨Q, A, hQS, hSupp, _, _, hBound, hDivLim⟩ :=
    woltjer_regular_level_tangent_cutoff ρ F hρ hF hK hReg hTan
  have hLimit := tendsto_integral_of_dominated_convergence (fun _ : Space d => A)
    (μ := μ) (F := fun n => Space.div (Q n)) (f := Space.div F)
    (fun n => (div_continuous (hQS n)).aestronglyMeasurable) (integrable_const _)
    (fun n => hAE.mono (hBound n)) (hAE.mono hDivLim)
  have hZero : Tendsto (fun n => ∫ x in Ω, Space.div (Q n) x) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (woltjer_integral_div_zero_of_interior_support hK (hQS n) (hSupp n)).symm)
  exact tendsto_nhds_unique hLimit hZero


/-- Classical solenoidality and boundary tangency on a regular level domain
give weak divergence zero after extension by zero. -/
theorem woltjer_regular_level_solenoidal_gradient_pairing (ρ : Point → ℝ) (B : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ 1 B)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (φ : Point → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x in {x | 0 < ρ x}, ⟪Space.grad φ x, B x⟫) = 0 := by
  let Ω : Set Point := {x | 0 < ρ x}
  let F : Field := fun x => φ x • B x
  have hF : ContDiff ℝ 1 F := hφ.smul hB
  have hTanF (x : Point) (hx : x ∈ closure Ω) (hxρ : ρ x = 0) :
      ⟪Space.grad ρ x, F x⟫ = 0 := by
    change ⟪Space.grad ρ x, φ x • B x⟫ = 0
    rw [real_inner_smul_right, hTan x hx hxρ, mul_zero]
  have hIdent (x : Point) (hx : x ∈ Ω) : Space.div F x = ⟪Space.grad φ x, B x⟫ := by
    change Space.div (fun x => φ x • B x) x = _
    rw [Space.div_fun_smul φ B (hφ.differentiable one_ne_zero) (hB.differentiable one_ne_zero),
      hDiv x hx, mul_zero, add_zero]
  calc
    _ = ∫ x in Ω, Space.div F x :=
      setIntegral_congr_fun (isOpen_lt continuous_const hρ.continuous).measurableSet fun x hx =>
        (hIdent x hx).symm
    _ = 0 := woltjer_regular_level_tangent_divergence_integral_zero ρ F hρ hF hK hReg hTanF

/-- The gradient pairing also vanishes for a bounded scalar potential
smooth only inside the domain, whenever that pairing is integrable. -/
theorem woltjer_regular_level_bounded_potential_pairing (ρ : Point → ℝ) (B : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hB : ContDiff ℝ 1 B)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (φ : Point → ℝ) (hφ : ContDiffOn ℝ 1 φ {x | 0 < ρ x})
    (P : ℝ) (hP : 0 ≤ P) (hφb : ∀ x, 0 < ρ x → ‖φ x‖ ≤ P)
    (hInt : IntegrableOn (fun x => ⟪Space.grad φ x, B x⟫) {x | 0 < ρ x}) :
    (∫ x in {x | 0 < ρ x}, ⟪Space.grad φ x, B x⟫) = 0 := by
  let Ω : Set Point := {x | 0 < ρ x}
  let μ := (volume : Measure Point).restrict Ω
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  have hAE : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  obtain ⟨δ, C, hδ, hC, hCollar⟩ := woltjer_regular_level_metric_collar ρ hρ hK hReg
  have hρ' : ContDiff ℝ (1 + 1) ρ := hρ.of_le (by simp)
  have hNormal : ContDiff ℝ 1 (fun x => ⟪Space.grad ρ x, B x⟫) :=
    (Space.contDiff_grad hρ').inner ℝ hB
  obtain ⟨M, hM, hFactor⟩ :=
    vanishing_le_level_of_collar hNormal hK hTan hδ hC hCollar
  obtain ⟨L, hL, hTransition⟩ := smoothTransition_deriv_bounded
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  let θ (n : ℕ) (x : Point) := Real.smoothTransition (k n * ρ x - 1)
  let ψ (n : ℕ) (x : Point) := θ n x * φ x
  have hθS (n : ℕ) : ContDiff ℝ 1 (θ n) := by
    have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
    have harg : ContDiff ℝ 1 (fun x => k n * ρ x - 1) :=
      (contDiff_const.mul hρ₁).sub contDiff_const
    exact (Real.smoothTransition.contDiff (n := 1)).comp harg
  have hθSupp (n : ℕ) : tsupport (θ n) ⊆ Ω := by
    simpa only [smul_eq_mul, mul_one, θ] using
      (levelCut_support hρ.continuous (hk n) (fun _ => (1 : ℝ)))
  have hψ (n : ℕ) : ContDiff ℝ 1 (ψ n) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ Ω
    · exact (hθS n).contDiffAt.mul ((hφ x hx).contDiffAt (hΩ.mem_nhds hx))
    · have hx' : x ∈ (tsupport (θ n))ᶜ := fun h => hx (hθSupp n h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact (show ∀ᶠ y in 𝓝 x, y ∈ (tsupport (θ n))ᶜ from
        (isClosed_tsupport (θ n)).isOpen_compl.mem_nhds hx').mono fun y hy => by
        simp only [ψ, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hGrad (n : ℕ) (x : Point) (hx : x ∈ Ω) :
      Space.grad (ψ n) x = θ n x • Space.grad φ x + φ x • Space.grad (θ n) x := by
    have hxφ := ((hφ x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    ext i
    change fderiv ℝ (fun y => θ n y * φ y) x (Space.basis i) = _
    rw [fderiv_fun_mul ((hθS n).differentiable one_ne_zero x) hxφ]
    simp [Space.grad_apply, Space.deriv, mul_comm]
  let D (n : ℕ) (x : Point) :=
    (k n * deriv Real.smoothTransition (k n * ρ x - 1)) * ⟪Space.grad ρ x, B x⟫
  have hPair (n : ℕ) (x : Point) (hx : x ∈ Ω) :
      ⟪Space.grad (ψ n) x, B x⟫ = θ n x * ⟪Space.grad φ x, B x⟫ + φ x * D n x := by
    rw [hGrad n x hx, levelCut_grad (hρ.differentiable (by simp)), inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have hD (n : ℕ) (x : Point) (hx : x ∈ Ω) : ‖D n x‖ ≤ 2 * L * M := by
    by_cases hDeep : 2 < k n * ρ x
    · simp only [D, smoothTransition_deriv_zero (show 1 < k n * ρ x - 1 by linarith),
        mul_zero, zero_mul, norm_zero]
      positivity
    · change ‖(k n * deriv Real.smoothTransition (k n * ρ x - 1)) *
        ⟪Space.grad ρ x, B x⟫‖ ≤ _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk n).le, Real.norm_eq_abs (deriv _ _)]
      calc
        _ ≤ (k n * L) * (M * ρ x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hTransition _) (hk n).le)
            (hFactor x hx) (norm_nonneg _) (mul_nonneg (hk n).le hL)
        _ = (k n * ρ x) * (L * M) := by ring
        _ ≤ _ := by
          simpa only [mul_assoc] using
            (mul_le_mul_of_nonneg_right (le_of_not_gt hDeep) (mul_nonneg hL hM))
  have hBound (n : ℕ) : ∀ᵐ x ∂μ, ‖⟪Space.grad (ψ n) x, B x⟫‖ ≤
      ‖⟪Space.grad φ x, B x⟫‖ + P * (2 * L * M) := by
    filter_upwards [hAE] with x hx
    rw [hPair n x hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg _)).trans_eq (one_mul _)
    · rw [norm_mul]
      exact mul_le_mul (hφb x hx) (hD n x hx) (norm_nonneg _) hP
  have hPoint : ∀ᵐ x ∂μ, Tendsto (fun n => ⟪Space.grad (ψ n) x, B x⟫) atTop
      (𝓝 ⟪Space.grad φ x, B x⟫) := by
    filter_upwards [hAE] with x hx
    have hx' : 0 < ρ x := hx
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hNk : (N : ℝ) < k n := by dsimp [k]; linarith
    have hDeep := (div_lt_iff₀ hx').mp (hN.trans hNk)
    have hOne : θ n x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hPair n x hx, hOne]
    simp [D, smoothTransition_deriv_zero (show 1 < k n * ρ x - 1 by linarith)]
  have hLimit := tendsto_integral_of_dominated_convergence
    (fun x : Point => ‖⟪Space.grad φ x, B x⟫‖ + P * (2 * L * M))
    (μ := μ) (F := fun n x => ⟪Space.grad (ψ n) x, B x⟫)
    (f := fun x => ⟪Space.grad φ x, B x⟫)
    (fun n => ((Space.contDiff_grad (hψ n) : ContDiff ℝ 0 (Space.grad (ψ n))).continuous.inner
      hB.continuous).aestronglyMeasurable)
    (hInt.norm.add (integrable_const _)) hBound hPoint
  have hZero (n : ℕ) : (∫ x in Ω, ⟪Space.grad (ψ n) x, B x⟫) = 0 :=
    woltjer_regular_level_solenoidal_gradient_pairing ρ B hρ hB hK hReg hTan hDiv (ψ n) (hψ n)
  exact tendsto_nhds_unique hLimit
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hZero n).symm))

private theorem l2_tendsto_of_bounded_eventually_eq {Ω : Set Point}
    [IsFiniteMeasure (volume.restrict Ω)] {f : ℕ → Field} {g : Field}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (M : ℝ) (hM : ∀ n, ∀ᵐ x ∂volume.restrict Ω, ‖f n x - g x‖ ≤ M)
    (heq : ∀ᵐ x ∂volume.restrict Ω, ∀ᶠ n in atTop, f n x = g x)
    (Fn : ℕ → WoltjerDomainL2 Ω) (G : WoltjerDomainL2 Ω)
    (hFn : ∀ n, (Fn n : Field) =ᵐ[volume.restrict Ω] f n)
    (hG : (G : Field) =ᵐ[volume.restrict Ω] g) : Tendsto Fn atTop (𝓝 G) := by
  let err (n : ℕ) (x : Point) := ‖f n x - g x‖ ^ 2
  have hInt : Tendsto (fun n => ∫ x in Ω, err n x) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ : Point => M ^ 2)
        (μ := volume.restrict Ω) (F := err) (f := fun _ => 0)
        (fun n => (((hf n).sub hg).norm.pow 2).aestronglyMeasurable)
        (integrable_const _) (fun n => (hM n).mono fun x hx => by
          change ‖‖f n x - g x‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
        (heq.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun n hn => by simp [err, hn]))
  have hSq (n : ℕ) : ‖Fn n - G‖ ^ 2 = ∫ x in Ω, err n x := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (Fn n) G, hFn n, hG] with x hsub hfn hg
    rw [hsub, Pi.sub_apply, hfn, hg, real_inner_self_eq_norm_sq]
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (show Tendsto (fun n => ‖Fn n - G‖ ^ 2) atTop (𝓝 (0 : ℝ)) from by
      simp_rw [hSq]; exact hInt)
  simpa [Function.comp_def, _root_.dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using h

/-- A smooth potential normal to the boundary of a positive level set with
a metric collar has admissible curl and satisfies the zero-extension curl law. -/
theorem woltjer_level_set_boundary_curl (ρ : Point → ℝ) (G : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hG : ContDiff ℝ ∞ G)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ⨯ₑ₃ G x = 0)
    (δ C : ℝ) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hCollar : ∀ x, 0 < ρ x → ρ x < δ →
      ∃ y ∈ closure {x | 0 < ρ x}, ρ y = 0 ∧ dist x y ≤ C * ρ x)
    (V D : WoltjerDomainL2 {x | 0 < ρ x})
    (hV : (V : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] G)
    (hD : (D : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] Space.curl G) :
    D ∈ woltjerDomainCurlSpace {x | 0 < ρ x} ∧ WoltjerZeroExtensionCurl {x | 0 < ρ x} V D := by
  let Ω : Set Point := {x | 0 < ρ x}
  let μ := (volume : Measure Point).restrict Ω
  have hOpen : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  have hAE : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem hOpen.measurableSet
  have bounded (f : Field) (hf : Continuous f) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Ω, ‖f x‖ ≤ A := by
    obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max 0 a, le_max_left _ _, fun x hx => (ha x (subset_closure hx)).trans (le_max_right _ _)⟩
  have to_mem (f : Field) (hf : Continuous f) {A : ℝ}
      (hA : ∀ x ∈ Ω, ‖f x‖ ≤ A) : MemLp f 2 μ :=
    MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable A (hAE.mono hA)
  have hρ' : ContDiff ℝ (1 + 1) ρ := hρ.of_le (by simp)
  have hCrossSmooth : ContDiff ℝ 1 (fun x => Space.grad ρ x ⨯ₑ₃ G x) :=
    Space.contDiff_cross (Space.contDiff_grad hρ') (hG.of_le (by simp))
  obtain ⟨M, hM, hCross⟩ :=
    vanishing_le_level_of_collar hCrossSmooth hK hTan hδ hC hCollar
  obtain ⟨L, hL, hTransition⟩ := smoothTransition_deriv_bounded
  let k (n : ℕ) : ℝ := (n : ℝ) + 1
  have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
  let θ (n : ℕ) (x : Point) := Real.smoothTransition (k n * ρ x - 1)
  let F (n : ℕ) : Field := fun x => θ n x • G x
  have hθ (n : ℕ) (x : Point) : 0 ≤ θ n x ∧ θ n x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hFS (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    have harg : ContDiff ℝ ∞ (fun x => k n * ρ x - 1) :=
      (contDiff_const.mul hρ).sub contDiff_const
    have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have hθS : ContDiff ℝ ∞ (θ n) := hSmooth.comp harg
    exact hθS.smul hG
  have hSupport (n : ℕ) : tsupport (F n) ⊆ Ω :=
    levelCut_support hρ.continuous (hk n) G
  have hCurl (n : ℕ) (x : Point) : Space.curl (F n) x = θ n x • Space.curl G x +
      (k n * deriv Real.smoothTransition (k n * ρ x - 1)) • (Space.grad ρ x ⨯ₑ₃ G x) :=
    levelCut_curl (hρ.differentiable (by simp)) (hG.differentiable (by simp)) (k n) x
  have hGcont : Continuous (Space.curl G) := curl_continuous (hG.of_le (by simp))
  have hFcont (n : ℕ) : Continuous (Space.curl (F n)) := curl_continuous ((hFS n).of_le (by simp))
  obtain ⟨A, hA, hGBound⟩ := bounded G hG.continuous
  obtain ⟨B, hB, hCurlBound⟩ := bounded (Space.curl G) hGcont
  have hFBound (n : ℕ) (x : Point) (hx : x ∈ Ω) : ‖F n x‖ ≤ A := by
    change ‖θ n x • G x‖ ≤ A
    rw [norm_smul, Real.norm_of_nonneg (hθ n x).1]
    exact (mul_le_mul (hθ n x).2 (hGBound x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hDifferentiatedBound (n : ℕ) (x : Point) (hx : x ∈ Ω) :
      ‖(k n * deriv Real.smoothTransition (k n * ρ x - 1)) • (Space.grad ρ x ⨯ₑ₃ G x)‖ ≤ 2 * L * M := by
    by_cases hDeep : 2 < k n * ρ x
    · rw [smoothTransition_deriv_zero (show 1 < k n * ρ x - 1 by linarith), mul_zero, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk n).le]
      calc
        _ ≤ (k n * L) * (M * ρ x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hTransition _) (hk n).le)
            (hCross x hx) (norm_nonneg _) (mul_nonneg (hk n).le hL)
        _ = (k n * ρ x) * (L * M) := by ring
        _ ≤ _ := by
          simpa only [mul_assoc] using
            (mul_le_mul_of_nonneg_right (le_of_not_gt hDeep) (mul_nonneg hL hM))
  have hZBound (n : ℕ) (x : Point) (hx : x ∈ Ω) : ‖Space.curl (F n) x‖ ≤ B + 2 * L * M := by
    rw [hCurl]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (hDifferentiatedBound n x hx)
    rw [norm_smul, Real.norm_of_nonneg (hθ n x).1]
    exact (mul_le_mul (hθ n x).2 (hCurlBound x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hDeep (x : Point) (hx : x ∈ Ω) : ∀ᶠ n in atTop, 2 < k n * ρ x := by
    have hx' : 0 < ρ x := hx
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hNk : (N : ℝ) < k n := by dsimp [k]; linarith
    exact (div_lt_iff₀ hx').mp (hN.trans hNk)
  have hOne (n : ℕ) (x : Point) (hx : 2 < k n * ρ x) : θ n x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hFmem (n : ℕ) := to_mem (F n) (hFS n).continuous (hFBound n)
  have hZmem (n : ℕ) := to_mem (Space.curl (F n)) (hFcont n) (hZBound n)
  let Vn (n : ℕ) : WoltjerDomainL2 Ω := (hFmem n).toLp (F n)
  let Dn (n : ℕ) : WoltjerDomainL2 Ω := (hZmem n).toLp (Space.curl (F n))
  have hVn (n : ℕ) : (Vn n : Field) =ᵐ[μ] F n := (hFmem n).coeFn_toLp
  have hDn (n : ℕ) : (Dn n : Field) =ᵐ[μ] Space.curl (F n) := (hZmem n).coeFn_toLp
  have hVlimit : Tendsto Vn atTop (𝓝 V) := by
    apply l2_tendsto_of_bounded_eventually_eq (fun n => (hFS n).continuous) hG.continuous (A + A)
      (fun n => hAE.mono fun x hx => (norm_sub_le _ _).trans
        (add_le_add (hFBound n x hx) (hGBound x hx))) _ Vn V hVn hV
    exact hAE.mono fun x hx => (hDeep x hx).mono fun n hn => by simp [F, hOne n x hn]
  have hDlimit : Tendsto Dn atTop (𝓝 D) := by
    apply l2_tendsto_of_bounded_eventually_eq hFcont hGcont (B + 2 * L * M + B)
      (fun n => hAE.mono fun x hx => (norm_sub_le _ _).trans
        (add_le_add (hZBound n x hx) (hCurlBound x hx))) _ Dn D hDn hD
    exact hAE.mono fun x hx => (hDeep x hx).mono fun n hn => by
      rw [hCurl, hOne n x hn, smoothTransition_deriv_zero (show 1 < k n * ρ x - 1 by linarith), one_smul, mul_zero,
        zero_smul, add_zero]
  have hEach (n : ℕ) : Dn n ∈ woltjerDomainCurlSpace Ω :=
    (woltjerTestCurlSpan Ω).le_orthogonal_orthogonal
      (Submodule.subset_span ⟨⟨F n, hFS n, hSupport n⟩, hDn n⟩)
  have hClosed : IsClosed (woltjerDomainCurlSpace Ω : Set (WoltjerDomainL2 Ω)) :=
    (woltjerTestCurlSpan Ω)ᗮ.isClosed_orthogonal
  refine ⟨hClosed.mem_of_tendsto hDlimit (Eventually.of_forall hEach), ?_⟩
  intro a ha
  have hac := curl_continuous ha
  obtain ⟨_, _, hab⟩ := bounded a ha.continuous
  obtain ⟨_, _, hacb⟩ := bounded (Space.curl a) hac
  let haMem := to_mem a ha.continuous hab
  let hacMem := to_mem (Space.curl a) hac hacb
  let al := haMem.toLp a
  let acl := hacMem.toLp (Space.curl a)
  have pairing (f g : Field) (p q : WoltjerDomainL2 Ω)
      (hp : (p : Field) =ᵐ[μ] f) (hq : (q : Field) =ᵐ[μ] g) :
      ⟪p, q⟫ = ∫ x in Ω, ⟪f x, g x⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp, hq] with x hx hy
    rw [hx, hy]
  have hPair (n : ℕ) : ⟪acl, Vn n⟫ = ⟪al, Dn n⟫ := by
    rw [pairing _ _ _ _ hacMem.coeFn_toLp (hVn n), pairing _ _ _ _ haMem.coeFn_toLp (hDn n)]
    exact (woltjer_curl_pair_on_domain hK ha ((hFS n).of_le (by simp)) (hSupport n)).symm
  have hPairLimit : ⟪acl, V⟫ = ⟪al, D⟫ :=
    tendsto_nhds_unique ((tendsto_const_nhds (x := acl)).inner hVlimit)
      (((tendsto_const_nhds (x := al)).inner hDlimit).congr' (Eventually.of_forall (fun n => (hPair n).symm)))
  have hId : (acl : Field) =ᵐ[μ] Space.curl a := hacMem.coeFn_toLp
  have hId' : (al : Field) =ᵐ[μ] a := haMem.coeFn_toLp
  calc
    _ = ⟪acl, V⟫ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hId.mono fun x hx => congrArg (fun y : EuclideanSpace ℝ (Fin 3) =>
        ⟪y, V x⟫) hx.symm)
    _ = ⟪al, D⟫ := hPairLimit
    _ = _ := by
      rw [L2.inner_def]
      exact integral_congr_ae (hId'.mono fun x hx => congrArg (fun y : EuclideanSpace ℝ (Fin 3) =>
        ⟪y, D x⟫) hx)

/-- A smooth boundary-normal potential gives a square-integrable initial
field in the admissible curl space. The Biot–Savart helicity of that field
is the ordinary potential-curl pairing. -/
theorem woltjer_regular_level_helicity_of_potential (ρ : Point → ℝ) (A : Field)
    (hρ : ContDiff ℝ ∞ ρ) (hA : ContDiff ℝ ∞ A)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ⨯ₑ₃ A x = 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    ∃ B : woltjerDomainCurlSpace Ω,
      ((B : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] Space.curl A ∧
        woltjerBoundedHelicity Ω B = ∫ x in Ω, ⟪A x, Space.curl A x⟫ := by
  let Ω : Set Point := {x | 0 < ρ x}
  let μ := (volume : Measure Point).restrict Ω
  let S := woltjerDomainCurlSpace Ω
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  obtain ⟨δ, C, hδ, hC, hCollar⟩ := woltjer_regular_level_metric_collar ρ hρ hK hReg
  have mem {F : Field} (hF : Continuous F) : MemLp F 2 μ := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    exact MemLp.of_bound hF.stronglyMeasurable.aestronglyMeasurable M
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => hM x (subset_closure hx))
  let mA := mem hA.continuous
  let mB := mem (curl_continuous (hA.of_le (by simp)))
  let Al : WoltjerDomainL2 Ω := mA.toLp A
  let Bl : WoltjerDomainL2 Ω := mB.toLp (Space.curl A)
  obtain ⟨hB, hZero⟩ := woltjer_level_set_boundary_curl ρ A hρ hA hK hTan δ C hδ hC hCollar
    Al Bl mA.coeFn_toLp mB.coeFn_toLp
  let B : S := ⟨Bl, hB⟩
  obtain ⟨r, hr, hrBound⟩ := hK.isBounded.exists_pos_norm_lt
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hSub : Ω ⊆ ball (0 : Point) (R : ℝ) := fun _ hx =>
    mem_ball_zero_iff.mpr (hrBound _ (subset_closure hx))
  obtain ⟨T, _, hTS, _, hRealizes⟩ := woltjer_biotSavart_compact_l2 Ω hΩ.measurableSet R hSub
  have hProj := woltjer_projected_zero_extension_curl Ω hK T hTS (fun f => (hRealizes f).2)
    Al B hZero
  refine ⟨B, mB.coeFn_toLp, ?_⟩
  calc
    _ = ⟪T Bl, Bl⟫ := by
      rw [woltjerBoundedHelicity, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hRealizes Bl).2] with x hx
      rw [hx]
    _ = ⟪woltjerDomainCompression Ω T B, B⟫ :=
      ((woltjer_domain_compression_pairing Ω T).2 B B).symm
    _ = ⟪Al, Bl⟫ := by
      rw [hProj]
      exact S.inner_orthogonalProjectionOnto_eq_of_mem_right B Al
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [mA.coeFn_toLp, mB.coeFn_toLp] with x ha hb
      rw [ha, hb]

/-- A smooth potential with an exact tangential trace can be gauge corrected
by subtracting a gradient. The initial field and its Biot–Savart helicity
can then be computed using the corrected potential. -/
theorem woltjer_regular_level_helicity_of_exact_trace (ρ : Point → ℝ)
    (A : Field) (χ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hA : ContDiff ℝ ∞ A) (hχ : ContDiff ℝ ∞ χ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hTrace : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      Space.grad ρ x ⨯ₑ₃ A x = Space.grad ρ x ⨯ₑ₃ Space.grad χ x) :
    let Ω : Set Point := {x | 0 < ρ x}
    ∃ B : woltjerDomainCurlSpace Ω,
      ((B : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] Space.curl A ∧
        woltjerBoundedHelicity Ω B = ∫ x in Ω, ⟪A x - Space.grad χ x, Space.curl A x⟫ := by
  let F := A - Space.grad χ
  have hGrad : ContDiff ℝ ∞ (Space.grad χ) := Space.contDiff_grad hχ
  have hF : ContDiff ℝ ∞ F := hA.sub hGrad
  have hCurl : Space.curl F = Space.curl A := by
    change Space.curl (A - Space.grad χ) = _
    rw [Space.curl_sub A (Space.grad χ) (hA.differentiable (by simp)) (hGrad.differentiable (by simp)),
      Space.curl_of_grad_eq_zero χ (hχ.of_le (by simp)), sub_zero]
  have hNormal (x : Point) (hx : x ∈ closure {x | 0 < ρ x}) (hZero : ρ x = 0) :
      Space.grad ρ x ⨯ₑ₃ F x = 0 := by
    have hTrace' := hTrace x hx hZero
    change Space.grad ρ x ⨯ₑ₃ (A x - Space.grad χ x) = 0
    have hLinear : Space.grad ρ x ⨯ₑ₃ (A x - Space.grad χ x) =
        (Space.grad ρ x ⨯ₑ₃ A x) - (Space.grad ρ x ⨯ₑ₃ Space.grad χ x) := by
      ext i
      fin_cases i <;> simp [cross_apply] <;> ring
    rw [hLinear, hTrace', sub_self]
  simpa only [hCurl, F, Pi.sub_apply] using
    woltjer_regular_level_helicity_of_potential ρ F hρ hF hK hReg hNormal

/-- Every nonempty regular positive level set with compact closure has
admissible magnetic fields at every signed Biot–Savart helicity. -/
theorem woltjer_regular_level_signed_helicity (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hNonempty : {x | 0 < ρ x}.Nonempty) (h : ℝ) :
    ∃ B : woltjerDomainCurlSpace {x | 0 < ρ x},
      woltjerBoundedHelicity {x | 0 < ρ x} B = h := by
  let Ω : Set Point := {x | 0 < ρ x}
  have hI : IntegrableOn (fun x : Point => ρ x ^ 2) Ω :=
    ((hρ.continuous.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hPos : 0 < ∫ x in Ω, ρ x ^ 2 := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (ρ x)) hI).mpr
    have hSupport : Function.support (fun x : Point => ρ x ^ 2) ∩ Ω = Ω := by
      refine inter_eq_right.mpr fun _ hx => ?_
      exact (pow_pos hx 2).ne'
    rw [hSupport]
    exact (isOpen_lt continuous_const hρ.continuous).measure_pos volume hNonempty
  let s := h / (∫ x in Ω, ρ x ^ 2)
  let G : Field := fun x => WithLp.toLp 2 ![0, s * x 0, 1]
  let A : Field := fun x => ρ x • G x
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_euclidean.2
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.mul (Space.eval_contDiff (n := ∞) 0)
    · exact contDiff_const
  have hA : ContDiff ℝ ∞ A := hρ.smul hG
  have hTan (x : Point) (_ : x ∈ closure Ω) (hx : ρ x = 0) :
      Space.grad ρ x ⨯ₑ₃ A x = 0 := by
    simp [A, hx, cross_apply]
  have hPartial (i : Fin 3) (x : Point) :
      ∂[i] (fun y : Point => s * y 0) x = if i = 0 then s else 0 := by
    have hCoord : HasFDerivAt (fun y : Point => y 0) (Space.coordCLM 0) x := by
      convert (Space.coordCLM 0).hasFDerivAt (x := x) using 1
      funext y
      simp [Space.coordCLM_apply, Space.coord_apply]
    have hDer : HasFDerivAt (fun y : Point => s * y 0) (s • Space.coordCLM 0) x :=
      hCoord.const_smul s
    rw [Space.deriv_eq, hDer.fderiv]
    by_cases hi : i = 0 <;> simp [hi, Space.coordCLM_apply, Space.coord_apply, Space.basis_apply, eq_comm]
  have hCurlG (x : Point) : Space.curl G x = WithLp.toLp 2 ![0, 0, s] := by
    ext i
    fin_cases i
    · change ∂[1] (fun _ : Point => (1 : ℝ)) x - ∂[2] (fun y : Point => s * y 0) x = 0
      rw [Space.deriv_const, hPartial]
      simp
    · change ∂[2] (fun _ : Point => (0 : ℝ)) x - ∂[0] (fun _ : Point => (1 : ℝ)) x = 0
      simp [Space.deriv_const]
    · change ∂[0] (fun y : Point => s * y 0) x - ∂[1] (fun _ : Point => (0 : ℝ)) x = s
      rw [Space.deriv_const, hPartial]
      simp
  have hDensity (x : Point) : ⟪A x, Space.curl A x⟫ = s * ρ x ^ 2 := by
    change ⟪ρ x • G x, Space.curl (fun y => ρ y • G y) x⟫ = _
    rw [curl_mul_field (hρ.differentiable (by simp)) (hG.differentiable (by simp)), inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, Space.inner_cross_self,
      mul_zero, add_zero, hCurlG]
    have hUnit : ⟪G x, WithLp.toLp 2 ![0, 0, s]⟫ = s := by
      simp [G, PiLp.inner_apply, Fin.sum_univ_three]
    rw [hUnit]
    ring
  obtain ⟨B, _, hH⟩ := woltjer_regular_level_helicity_of_potential ρ A hρ hA hK hReg hTan
  refine ⟨B, ?_⟩
  rw [hH]
  simp_rw [hDensity]
  rw [integral_const_mul]
  exact div_mul_cancel₀ h hPos.ne'

end Coelestis.Plasma
