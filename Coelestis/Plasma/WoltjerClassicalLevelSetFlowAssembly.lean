import Coelestis.Plasma.WoltjerLevelSetCurl
import Coelestis.Plasma.WoltjerTimeDifferentiation

/-!
# PL-12 · Classical induction on a regular defining-function domain

For smooth ideal fields tangent to a regular compact boundary, the
electromotive field is normal. The quantitative collar of the defining
function makes its curl admissible and gives the weak zero-extension law.
The strong (L²) magnetic evolution stays in the admissible curl space
when the initial field is in it, and conserves helicity. At nonzero initial
helicity the attained minimum bounds the squared norm of the trajectory.

A potential with exact tangential trace gives an explicit admissible
initial field. The geometric characterization of the flux sector by
cut fluxes is separate. Every nonzero signed helicity has an attained
minimum with the weak Beltrami identity.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open Filter Matrix MeasureTheory Metric Set Space
open scoped ContDiff RealInnerProductSpace NNReal

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

private theorem normal_cross_of_tangent {n v B : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪n, v⟫ = 0) (hB : ⟪n, B⟫ = 0) : n ⨯ₑ₃ (v ⨯ₑ₃ B) = 0 := by
  have hv' : (n : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) = 0 := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hv
  have hB' : (n : Fin 3 → ℝ) ⬝ᵥ (B : Fin 3 → ℝ) = 0 := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hB
  change (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ((n : Fin 3 → ℝ) ⨯₃ ((v : Fin 3 → ℝ) ⨯₃ (B : Fin 3 → ℝ))) = 0
  rw [cross_cross_eq_smul_sub_smul', hB', dotProduct_comm _ (n : Fin 3 → ℝ), hv']
  simp

private theorem curl_time_spatial_continuous (F : ℝ → Field)
    (hF : ContDiff ℝ ∞ (fun p : ℝ × Point => F p.1 p.2)) :
    Continuous (fun p : ℝ × Point => Space.curl (F p.1) p.2) := by
  have hPart (i j : Fin 3) :
      ContDiff ℝ 0 (fun p : ℝ × Point => ∂[i] (fun y => F p.1 y j) p.2) := by
    let f (p : ℝ × Point) := F p.1 p.2 j
    have hf : ContDiff ℝ ∞ f := contDiff_euclidean.1 hF j
    have hEq (p : ℝ × Point) :
        ∂[i] (fun y => F p.1 y j) p.2 = fderiv ℝ f p (0, Space.basis i) := by
      have hc : HasFDerivAt (fun _ : Point => p.1) (0 : Point →L[ℝ] ℝ) p.2 :=
        hasFDerivAt_const p.1 p.2
      have hPair := hc.prodMk (hasFDerivAt_id p.2)
      have h := ((hf.differentiable (by simp) p).hasFDerivAt.comp p.2 hPair).fderiv
      change fderiv ℝ (fun y => F p.1 y j) p.2 = _ at h
      rw [Space.deriv, h, ContinuousLinearMap.comp_apply]
      rfl
    simp_rw [hEq]
    exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact (show ContDiff ℝ 0 (fun p : ℝ × Point => Space.curl (F p.1) p.2) from
    contDiff_euclidean.2 fun i => (hPart (i + 1) (i + 2)).sub (hPart (i + 2) (i + 1))).continuous

/-- A smooth tangent ideal trajectory with an admissible initial field
conserves its helicity and has an attained fixed-helicity energy minimum.
At zero helicity, the zero field realizes the minimum. -/
theorem woltjer_classical_regular_level_induction_energy_all_helicities (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (v B : ℝ → Field)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Point => v p.1 p.2))
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Point => B p.1 p.2))
    (hTangent : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      ⟪Space.grad ρ x, v t x⟫ = 0 ∧ ⟪Space.grad ρ x, B t x⟫ = 0)
    (hInduction : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x},
      HasDerivAt (fun u => B u x) (Space.curl (fun y => v t y ⨯ₑ₃ B t y) x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (U₀ : WoltjerDomainL2 {x | 0 < ρ x})
    (hInitial : (U₀ : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B t₀)
    (hB₀Mem : U₀ ∈ woltjerDomainCurlSpace {x | 0 < ρ x}) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
        ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
          (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
          ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  let Ω : Set Point := {x | 0 < ρ x}
  let Q := closure Ω
  let H := WoltjerDomainL2 Ω
  let S := woltjerDomainCurlSpace Ω
  let μ := (volume : Measure Point).restrict Ω
  have hOpen : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  have hSub : Ω ⊆ Q := subset_closure
  obtain ⟨δ, C, hδ, hC, hCollar⟩ := woltjer_regular_level_metric_collar ρ hρ hCompact hReg
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict Ω) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hSub).trans_lt hCompact.measure_lt_top⟩
  have hAE : ∀ᵐ x ∂μ, x ∈ Q :=
    (ae_restrict_mem hOpen.measurableSet).mono fun _ hx => hSub hx
  let emf (t : ℝ) (x : Point) := v t x ⨯ₑ₃ B t x
  have hEmfSmooth : ContDiff ℝ ∞ (fun p : ℝ × Point => emf p.1 p.2) := Space.contDiff_cross hv hB
  have hESlice (t : ℝ) : ContDiff ℝ ∞ (emf t) :=
    hEmfSmooth.comp (contDiff_const.prodMk contDiff_id)
  have hBSlice (t : ℝ) : Continuous (B t) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).continuous
  obtain ⟨U, V, hU, hV, hStrong⟩ := woltjer_l2_time_derivative μ Q hCompact hAE I hI
    B (fun t => Space.curl (emf t)) hBSlice (curl_time_spatial_continuous emf hEmfSmooth) hInduction
  have hEmfMem (t : ℝ) : MemLp (emf t) 2 μ := by
    obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn (hESlice t).continuous.continuousOn
    exact MemLp.of_bound (hESlice t).continuous.stronglyMeasurable.aestronglyMeasurable M
      (hAE.mono fun x hx => hM x hx)
  let G (t : ℝ) : H := (hEmfMem t).toLp (emf t)
  have hG (t : ℝ) : (G t : Field) =ᵐ[μ] emf t := (hEmfMem t).coeFn_toLp
  have hBoundary (t : ℝ) (ht : t ∈ I) :
      V t ∈ S ∧ WoltjerZeroExtensionCurl Ω (G t) (V t) := by
    refine woltjer_level_set_boundary_curl ρ (emf t) hρ (hESlice t) hCompact
      (fun x hx hzero => ?_) δ C hδ hC hCollar (G t) (V t) (hG t) (hV t)
    exact normal_cross_of_tangent (hTangent t ht x hx hzero).1 (hTangent t ht x hx hzero).2
  have hVMem (t : ℝ) (ht : t ∈ I) : V t ∈ S := (hBoundary t ht).1
  have hInitU : U t₀ = U₀ := Lp.ext ((hU t₀).trans hInitial.symm)
  letI : CompleteSpace S := (woltjerTestCurlSpan Ω).orthogonal.isClosed_orthogonal.completeSpace_coe
  letI : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let J : H →L[ℝ] H := S.starProjection - ContinuousLinearMap.id ℝ H
  have hJ (x : H) (hx : x ∈ S) : J x = 0 := by
    simp only [J, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      S.starProjection_eq_self_iff.mpr hx, sub_self]
  have hZero (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun u => J (U u)) 0 t := by
    have h := J.hasFDerivAt.comp_hasDerivAt t (hStrong t ht)
    change HasDerivAt (fun u => J (U u)) (J (V t)) t at h
    rwa [hJ (V t) (hVMem t ht)] at h
  have hUMem (t : ℝ) (ht : t ∈ I) : U t ∈ S := by
    have hConst := hI.is_const_of_deriv_eq_zero hConnected
      (fun s hs => (hZero s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hZero s hs).deriv) ht ht₀
    have hJZero : J (U t) = 0 := hConst.trans (by rw [hInitU]; exact hJ U₀ hB₀Mem)
    exact S.starProjection_eq_self_iff.mp (sub_eq_zero.mp hJZero)
  let A (t : ℝ) : S := S.orthogonalProjectionOnto (U t)
  let D (t : ℝ) : S := S.orthogonalProjectionOnto (V t)
  have hAVal (t : ℝ) (ht : t ∈ I) : (A t : H) = U t :=
    S.starProjection_eq_self_iff.mpr (hUMem t ht)
  have hDVal (t : ℝ) (ht : t ∈ I) : (D t : H) = V t :=
    S.starProjection_eq_self_iff.mpr (hVMem t ht)
  have hA0 : (A t₀ : H) = U₀ := (hAVal t₀ ht₀).trans hInitU
  have hARep (t : ℝ) (ht : t ∈ I) : ((A t : H) : Field) =ᵐ[μ] B t := by
    rw [hAVal t ht]
    exact hU t
  have hADeriv (t : ℝ) (ht : t ∈ I) : HasDerivAt A (D t) t :=
    S.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt t (hStrong t ht)
  have hEvol (t : ℝ) (ht : t ∈ I) : WoltjerZeroExtensionCurl Ω (G t) (D t) := by
    rw [hDVal t ht]
    exact (hBoundary t ht).2
  have hCross (t : ℝ) (ht : t ∈ I) : (G t : Field) =ᵐ[μ] fun x => v t x ⨯ₑ₃ (A t : H) x := by
    filter_upwards [hG t, hARep t ht] with x hg ha
    rw [hg, ha]
  obtain ⟨r, hr, hrBound⟩ := hCompact.isBounded.exists_pos_norm_lt
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hBall : Ω ⊆ ball (0 : Point) (R : ℝ) := fun _ hx =>
    mem_ball_zero_iff.mpr (hrBound _ (hSub hx))
  refine ⟨A, D, hA0, hARep, hADeriv, ?_⟩
  by_cases hZeroA : woltjerBoundedHelicity Ω (A t₀) = 0
  · have hZeroInitial : woltjerBoundedHelicity Ω U₀ = 0 := by simpa only [hA0] using hZeroA
    refine ⟨0, ?_, ?_, fun t ht => ?_⟩
    · rw [hZeroInitial]
      change woltjerBoundedHelicity Ω (0 : H) = 0
      rw [woltjerBoundedHelicity, ← integral_zero Point ℝ (μ := μ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin 3)) (p := 2) (μ := μ)] with x hx
      simp only [hx, Pi.zero_apply, inner_zero_right]
    · intro C _
      simpa using sq_nonneg ‖C‖
    · have hHel := woltjer_bounded_domain_induction_helicity Ω hOpen R hBall I hI hConnected
        A D G v hADeriv hEvol hCross ht₀ ht
      exact ⟨by simpa only [hA0] using hHel, by simpa using sq_nonneg ‖A t‖⟩
  · obtain ⟨M, hM, hMin, hE⟩ := woltjer_bounded_domain_induction_energy Ω hOpen R hBall I hI
      hConnected A D G v hADeriv hEvol hCross ht₀ hZeroA
    refine ⟨M, ?_, ?_, ?_⟩
    · simpa only [hA0] using hM
    · simpa only [hA0] using hMin
    · simpa only [hA0] using hE

/-- A smooth tangent ideal trajectory with initial field in the admissible
curl space conserves its nonzero initial helicity and has an attained energy
lower bound on a regular bounded defining-function domain. -/
theorem woltjer_classical_regular_level_induction_energy (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (v B : ℝ → Field)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Point => v p.1 p.2))
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Point => B p.1 p.2))
    (hTangent : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      ⟪Space.grad ρ x, v t x⟫ = 0 ∧ ⟪Space.grad ρ x, B t x⟫ = 0)
    (hInduction : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x},
      HasDerivAt (fun u => B u x) (Space.curl (fun y => v t y ⨯ₑ₃ B t y) x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (U₀ : WoltjerDomainL2 {x | 0 < ρ x})
    (hInitial : (U₀ : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B t₀)
    (hB₀Mem : U₀ ∈ woltjerDomainCurlSpace {x | 0 < ρ x})
    (hNonzero : woltjerBoundedHelicity {x | 0 < ρ x} U₀ ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
        ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
          (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
          ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  exact woltjer_classical_regular_level_induction_energy_all_helicities ρ hρ hCompact hReg
    I hI hConnected v B hv hB hTangent hInduction ht₀ U₀ hInitial hB₀Mem

/-- The initial curl-space condition follows when the classical initial
field has a smooth potential with exact tangential trace on the boundary. -/
theorem woltjer_classical_regular_level_induction_energy_of_exact_trace (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (I : Set ℝ) (hI : IsOpen I) (hConnected : IsPreconnected I)
    (v B : ℝ → Field)
    (hv : ContDiff ℝ ∞ (fun p : ℝ × Point => v p.1 p.2))
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Point => B p.1 p.2))
    (hTangent : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      ⟪Space.grad ρ x, v t x⟫ = 0 ∧ ⟪Space.grad ρ x, B t x⟫ = 0)
    (hInduction : ∀ t ∈ I, ∀ x ∈ closure {x | 0 < ρ x},
      HasDerivAt (fun u => B u x) (Space.curl (fun y => v t y ⨯ₑ₃ B t y) x) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (U₀ : WoltjerDomainL2 {x | 0 < ρ x})
    (hInitial : (U₀ : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B t₀)
    (P : Field) (χ : Point → ℝ)
    (hP : ContDiff ℝ ∞ P) (hχ : ContDiff ℝ ∞ χ)
    (hTrace : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 →
      Space.grad ρ x ⨯ₑ₃ P x = Space.grad ρ x ⨯ₑ₃ Space.grad χ x)
    (hCurlInitial : ∀ x, 0 < ρ x → Space.curl P x = B t₀ x)
    (hNonzero : woltjerBoundedHelicity {x | 0 < ρ x} U₀ ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let S := woltjerDomainCurlSpace Ω
    let h := woltjerBoundedHelicity Ω U₀
    ∃ A D : ℝ → S, (A t₀ : WoltjerDomainL2 Ω) = U₀ ∧
      (∀ t ∈ I, ((A t : WoltjerDomainL2 Ω) : Field) =ᵐ[volume.restrict Ω] B t) ∧
      (∀ t ∈ I, HasDerivAt A (D t) t) ∧
        ∃ M : S, woltjerBoundedHelicity Ω M = h ∧
          (∀ C : S, woltjerBoundedHelicity Ω C = h → ‖M‖ ^ 2 ≤ ‖C‖ ^ 2) ∧
          ∀ t ∈ I, woltjerBoundedHelicity Ω (A t) = h ∧ ‖M‖ ^ 2 ≤ ‖A t‖ ^ 2 := by
  let Ω : Set Point := {x | 0 < ρ x}
  have hOpen : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  obtain ⟨A, hA, _⟩ := woltjer_regular_level_helicity_of_exact_trace ρ P χ hρ hP hχ hCompact hReg hTrace
  have hEqual : (A : WoltjerDomainL2 Ω) = U₀ := by
    apply Lp.ext
    filter_upwards [hA, hInitial, ae_restrict_mem hOpen.measurableSet] with x ha hb hx
    rw [ha, hb, hCurlInitial x hx]
  have hMem : U₀ ∈ woltjerDomainCurlSpace Ω := by
    rw [← hEqual]
    exact A.property
  exact woltjer_classical_regular_level_induction_energy ρ hρ hCompact hReg I hI hConnected
    v B hv hB hTangent hInduction ht₀ U₀ hInitial hMem hNonzero

/-- Every nonzero signed helicity on a nonempty regular defining-function
domain has an attained energy minimum. All minimizers satisfy the weak
Beltrami equation. -/
theorem woltjer_regular_level_weak_minimum (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ)
    (hCompact : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (hNonempty : {x | 0 < ρ x}.Nonempty) (h : ℝ) (hh : h ≠ 0) :
    let Ω : Set Point := {x | 0 < ρ x}
    let IsMinimum := fun B : woltjerDomainCurlSpace Ω =>
      woltjerBoundedHelicity Ω B = h ∧
        ∀ C : woltjerDomainCurlSpace Ω, woltjerBoundedHelicity Ω C = h → ‖B‖ ^ 2 ≤ ‖C‖ ^ 2
    (∃ B, IsMinimum B) ∧
      ∀ B, IsMinimum B → ∀ φ : WoltjerDomainTest Ω,
        (∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, Space.curl (φ : Field) x⟫) =
          (‖B‖ ^ 2 / h) * ∫ x in Ω, ⟪(B : WoltjerDomainL2 Ω) x, (φ : Field) x⟫ := by
  let Ω : Set Point := {x | 0 < ρ x}
  have hOpen : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  obtain ⟨r, hr, hrBound⟩ := hCompact.isBounded.exists_pos_norm_lt
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hSub : Ω ⊆ ball (0 : Point) (R : ℝ) := fun _ hx =>
    mem_ball_zero_iff.mpr (hrBound _ (subset_closure hx))
  exact woltjer_bounded_domain_weak_minimum Ω hOpen R hSub h hh
    (woltjer_regular_level_signed_helicity ρ hρ hCompact hReg hNonempty h)

end Coelestis.Plasma
