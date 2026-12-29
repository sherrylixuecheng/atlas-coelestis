import Coelestis.SolidElectronic.WannierHilbertLocalization
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# BS-15 · Resolvent continuation on a common graph domain

An unbounded fiber is represented by a bounded map from its graph
domain into the ambient Hilbert space. Local inversion uses a fixed
bounded inverse at a reference point. For a compact contour, the same
argument takes place in the Banach algebra of continuous operator
families on the circle.

For the gapped spectral projection in the analytic Bloch construction,
see Brouder et al., https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex MeasureTheory Metric Set Topology
open scoped Classical Interval InnerProduct

namespace Coelestis.SolidElectronic

/-- Bounded invertibility between the two Banach spaces of a graph-domain
operator. This does not assert that the fiber acts boundedly on the
ambient Hilbert space. -/
def WannierGraphInvertible {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : D →L[ℂ] E) : Prop :=
  ∃ B : E →L[ℂ] D, B ∘L A = 1 ∧ A ∘L B = 1

/-- Total inverse, used on the set of boundedly invertible graph maps. -/
noncomputable def wannierGraphInverse {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A : D →L[ℂ] E) : E →L[ℂ] D :=
  if h : WannierGraphInvertible A then Classical.choose h else 0

/-- The graph-domain Riesz integral, valued in bounded endomorphisms of
the ambient space. -/
noncomputable def wannierGraphRiesz {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H : D →L[ℂ] E) (c : ℂ) (R : ℝ) : E →L[ℂ] E :=
  (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ w in C(c, R), J ∘L wannierGraphInverse (w • J - H))

private lemma graphInverse_spec {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : D →L[ℂ] E} (hA : WannierGraphInvertible A) :
    wannierGraphInverse A ∘L A = 1 ∧ A ∘L wannierGraphInverse A = 1 := by
  simpa only [wannierGraphInverse, dif_pos hA] using Classical.choose_spec hA

private lemma graphInverse_eq {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : D →L[ℂ] E} {B : E →L[ℂ] D}
    (hBA : B ∘L A = 1) (hAB : A ∘L B = 1) : wannierGraphInverse A = B := by
  have h := (graphInverse_spec ⟨B, hBA, hAB⟩).1
  calc
    _ = wannierGraphInverse A ∘L (A ∘L B) := by rw [hAB] <;> rfl
    _ = _ := by rw [← ContinuousLinearMap.comp_assoc, h] <;> rfl

private lemma graphInverse_chart {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (A A₀ : D →L[ℂ] E) (R₀ : E →L[ℂ] D)
    (h₀ : R₀ ∘L A₀ = 1) (hU : IsUnit (A ∘L R₀)) :
    WannierGraphInvertible A ∧
      wannierGraphInverse A = R₀ ∘L Ring.inverse (A ∘L R₀) := by
  let U := A ∘L R₀
  let B := R₀ ∘L Ring.inverse U
  have hA : U ∘L A₀ = A := by
    dsimp only [U]
    rw [ContinuousLinearMap.comp_assoc, h₀] <;> rfl
  have hBA : B ∘L A = 1 := by
    have he : Ring.inverse U ∘L U = 1 := Ring.inverse_mul_cancel U hU
    calc
      B ∘L A = R₀ ∘L ((Ring.inverse U ∘L U) ∘L A₀) := by
        simp only [B, ← hA, ContinuousLinearMap.comp_assoc]
      _ = 1 := by rw [he, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, h₀]
  have hAB : A ∘L B = 1 := by
    change A ∘L (R₀ ∘L Ring.inverse U) = 1
    rw [← ContinuousLinearMap.comp_assoc]
    exact Ring.mul_inverse_cancel U hU
  exact ⟨⟨B, hBA, hAB⟩, graphInverse_eq hBA hAB⟩

/-- The bounded inverse is analytic on the invertible graph maps. -/
theorem wannier_graph_inverse_analyticAt {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A₀ : D →L[ℂ] E) (h₀ : WannierGraphInvertible A₀) :
    AnalyticAt ℂ wannierGraphInverse A₀ := by
  obtain ⟨R₀, hL, hR⟩ := h₀
  let L : (D →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E D E).flip R₀
  let C : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] D) := ContinuousLinearMap.compL ℂ E E D R₀
  have hL₀ : L A₀ = 1 := hR
  have hU : IsUnit (L A₀) := by rw [hL₀]; exact isUnit_one
  have hInv : AnalyticAt ℂ Ring.inverse (L A₀) := by
    simpa only [IsUnit.unit_spec] using
      (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) hU.unit)
  have he : AnalyticAt ℂ (fun A => C (Ring.inverse (L A))) A₀ :=
    (C.analyticAt _).comp (hInv.comp (L.analyticAt A₀))
  apply he.congr
  have hu : ∀ᶠ A in 𝓝 A₀, IsUnit (L A) :=
    L.continuous.continuousAt (Units.isOpen.mem_nhds hU)
  filter_upwards [hu] with A hA
  exact (graphInverse_chart A A₀ R₀ hL hA).2.symm

private noncomputable def graphContourIntegralL {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F]
    (c : ℂ) {R : ℝ} (hR : 0 < R) : C(↥(sphere c R), F) →L[ℂ] F := by
  letI : CompactSpace ↥(sphere c R) := isCompact_iff_compactSpace.mp (isCompact_sphere c R)
  let q (θ : ℝ) : ↥(sphere c R) := ⟨circleMap c R θ, circleMap_mem_sphere c hR.le θ⟩
  let f (g : C(↥(sphere c R), F)) (θ : ℝ) := deriv (circleMap c R) θ • g (q θ)
  have hq : Continuous q := (continuous_circleMap c R).subtype_mk _
  have hc (g : C(↥(sphere c R), F)) : Continuous (f g) := by
    simp only [f, deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).smul (g.continuous.comp hq)
  let L : C(↥(sphere c R), F) →ₗ[ℂ] F :=
    { toFun := fun g => ∫ θ in 0..(2 * Real.pi), f g θ
      map_add' := fun g h => by
        simpa only [f, ContinuousMap.add_apply, smul_add] using
          intervalIntegral.integral_add ((hc g).intervalIntegrable 0 (2 * Real.pi))
            ((hc h).intervalIntegrable 0 (2 * Real.pi))
      map_smul' := fun a g => by
        have he : f (a • g) = fun θ => a • f g θ := by
          funext θ
          exact smul_comm (deriv (circleMap c R) θ) a (g (q θ))
        simp only [he, intervalIntegral.integral_smul, RingHom.id_apply] }
  apply L.mkContinuous (R * (2 * Real.pi))
  intro g
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f g) (a := 0) (b := 2 * Real.pi) (C := R * ‖g‖) (fun θ _ => by
      rw [show f g θ = _ from rfl, norm_smul, deriv_circleMap, norm_mul, norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (q θ)) hR.le)
  change ‖∫ θ in 0..(2 * Real.pi), f g θ‖ ≤ (R * (2 * Real.pi)) * ‖g‖
  simpa only [sub_zero, abs_of_pos Real.two_pi_pos, mul_right_comm R ‖g‖] using h

private lemma graphContourIntegralL_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F]
    (c : ℂ) {R : ℝ} (hR : 0 < R) (g : C(↥(sphere c R), F)) :
    graphContourIntegralL c hR g =
      ∫ θ : ℝ in 0..(2 * Real.pi), deriv (circleMap c R) θ •
        g ⟨circleMap c R θ, circleMap_mem_sphere c hR.le θ⟩ := rfl

private noncomputable def graphChartPerturbationL {D E K : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace K] [CompactSpace K]
    (R₀ : C(K, E →L[ℂ] D)) : (D →L[ℂ] E) →L[ℂ] C(K, E →L[ℂ] E) := by
  refine
    { toFun := fun A => ⟨fun w => A ∘L R₀ w, continuous_const.clm_comp R₀.continuous⟩
      map_add' := fun A B => by ext w x; rfl
      map_smul' := fun a A => by ext w x; rfl
      cont := ?_ }
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.clm_comp (R₀.continuous.comp continuous_snd)

private lemma graphContour_chart_analytic {G E K : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace K] [CompactSpace K]
    (U : G → C(K, E →L[ℂ] E)) (H₀ : G)
    (hU : AnalyticAt ℂ U H₀) (hu : IsUnit (U H₀))
    (M : C(K, E →L[ℂ] E)) (L : C(K, E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E))
    (a : ℂ) : AnalyticAt ℂ (fun H => a • L (M * Ring.inverse (U H))) H₀ := by
  have hInv : AnalyticAt ℂ Ring.inverse (U H₀) := by
    simpa only [IsUnit.unit_spec] using
      (analyticAt_inverse (𝕜 := ℂ) (A := C(K, E →L[ℂ] E)) hu.unit)
  let mulM := ContinuousLinearMap.mul ℂ C(K, E →L[ℂ] E) M
  have hMul : AnalyticAt ℂ mulM (Ring.inverse (U H₀)) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(K, E →L[ℂ] E))
      (F := C(K, E →L[ℂ] E)) mulM _
  have hInvU : AnalyticAt ℂ (fun H : G => Ring.inverse (U H)) H₀ :=
    hInv.comp (f := U) hU
  have hProd : AnalyticAt ℂ (fun H => M * Ring.inverse (U H)) H₀ :=
    hMul.comp (f := fun H : G => Ring.inverse (U H)) hInvU
  have hL : AnalyticAt ℂ L (M * Ring.inverse (U H₀)) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(K, E →L[ℂ] E))
      (F := E →L[ℂ] E) L _
  have hOut : AnalyticAt ℂ (fun H : G => L (M * Ring.inverse (U H))) H₀ :=
    hL.comp (f := fun H : G => M * Ring.inverse (U H)) hProd
  exact (analyticAt_const (v := a)).smul hOut

private lemma graphContour_chart_apply {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (M B : C(↥(sphere c R), E →L[ℂ] E))
    (hApply : ∀ w : ↥(sphere c R),
      M w ∘L B w = J ∘L wannierGraphInverse (w.val • J - H)) :
    (2 * (Real.pi : ℂ) * I)⁻¹ • graphContourIntegralL c hR (M * B) =
      wannierGraphRiesz J H c R := by
  letI : NormedSpace ℝ (E →L[ℂ] E) := NormedSpace.complexToReal
  rw [graphContourIntegralL_apply, wannierGraphRiesz, circleIntegral]
  apply congrArg (fun A : E →L[ℂ] E => (2 * (Real.pi : ℂ) * I)⁻¹ • A)
  apply intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 2 * Real.pi)
  intro θ _
  let w : ↥(sphere c R) := ⟨circleMap c R θ, circleMap_mem_sphere c hR.le θ⟩
  change deriv (circleMap c R) θ • (M * B) w =
    deriv (circleMap c R) θ • (J ∘L wannierGraphInverse (w.val • J - H))
  exact congrArg (fun L : E →L[ℂ] E => deriv (circleMap c R) θ • L) (hApply w)

private lemma graphChart_add_analytic {G E K : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace K] [CompactSpace K]
    (L : G →L[ℂ] C(K, E →L[ℂ] E)) (H₀ : G) :
    AnalyticAt ℂ (fun H => (1 : C(K, E →L[ℂ] E)) + L (H₀ - H)) H₀ := by
  have hSub : AnalyticAt ℂ (fun H : G => H₀ - H) H₀ := analyticAt_const.sub analyticAt_id
  have hL : AnalyticAt ℂ L (H₀ - H₀) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := G) (F := C(K, E →L[ℂ] E)) L _
  exact analyticAt_const.add (hL.comp hSub)

set_option synthInstance.maxHeartbeats 80000 in
private lemma graphInverse_evaluate_chart {D E K : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace K] [CompactSpace K]
    (A A₀ : D →L[ℂ] E) (R₀ : E →L[ℂ] D) (h₀ : R₀ ∘L A₀ = 1)
    (U : C(K, E →L[ℂ] E)) (w : K) (hEq : U w = A ∘L R₀) (hU : IsUnit U) :
    WannierGraphInvertible A ∧ wannierGraphInverse A = R₀ ∘L (Ring.inverse U) w := by
  let ev := FunLike.evalMonoidHom C(K, E →L[ℂ] E) w
  have hEval : IsUnit (A ∘L R₀) := by
    rw [← hEq]
    exact hU.map ev
  have hInv : (Ring.inverse U) w = Ring.inverse (U w) := hU.map_ringInverse ev
  rw [hInv, hEq]
  exact graphInverse_chart A A₀ R₀ h₀ hEval

private lemma graphContour_chart_eventually {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H₀ : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (U : (D →L[ℂ] E) → C(↥(sphere c R), E →L[ℂ] E))
    (M : C(↥(sphere c R), E →L[ℂ] E))
    (hU : letI : CompactSpace ↥(sphere c R) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere c R)
      AnalyticAt ℂ U H₀)
    (hUnit : IsUnit (U H₀)) (hu : ∀ᶠ H in 𝓝 H₀, IsUnit (U H))
    (hM : ∀ (H : D →L[ℂ] E), IsUnit (U H) → ∀ w : ↥(sphere c R),
      M w ∘L (Ring.inverse (U H)) w = J ∘L wannierGraphInverse (w.val • J - H)) :
    AnalyticAt ℂ (fun H => wannierGraphRiesz J H c R) H₀ := by
  letI : CompactSpace ↥(sphere c R) := isCompact_iff_compactSpace.mp (isCompact_sphere c R)
  let C := graphContourIntegralL (F := E →L[ℂ] E) c hR
  have hC : AnalyticAt ℂ (fun H : D →L[ℂ] E =>
      (2 * (Real.pi : ℂ) * I)⁻¹ • C (M * Ring.inverse (U H))) H₀ :=
    graphContour_chart_analytic U H₀ hU hUnit M C ((2 * (Real.pi : ℂ) * I)⁻¹)
  refine hC.congr (hu.mono fun H h => ?_)
  exact graphContour_chart_apply J H c hR M (Ring.inverse (U H)) (hM H h)

private lemma graphChart_eventually_unit {X A : Type*}
    [TopologicalSpace X] [NormedRing A] [HasSummableGeomSeries A]
    (U : X → A) (x : X) (hU : ContinuousAt U x) (hOne : U x = 1) :
    ∀ᶠ y in 𝓝 x, IsUnit (U y) := by
  have hx : U x ∈ ball (1 : A) 1 := hOne.symm ▸ mem_ball_self zero_lt_one
  have hn : ∀ᶠ y in 𝓝 x, U y ∈ ball (1 : A) 1 :=
    hU.eventually_mem (isOpen_ball.mem_nhds hx)
  refine hn.mono fun y hy => ?_
  have hb : ‖1 - U y‖ < 1 := mem_ball_iff_norm'.mp hy
  have hu : IsUnit (1 - (1 - U y)) := (Units.oneSub (1 - U y) hb).isUnit
  rwa [sub_sub_cancel] at hu

set_option maxHeartbeats 500000 in
private lemma graphRiesz_local_chart {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H₀ : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (h₀ : ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H₀)) :
    (∀ᶠ H in 𝓝 H₀, ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H)) ∧
      AnalyticAt ℂ (fun H => wannierGraphRiesz J H c R) H₀ := by
  let K := ↥(sphere c R)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere c R)
  let A₀ (w : ℂ) := w • J - H₀
  have hA₀ (w : ℂ) : AnalyticAt ℂ A₀ w :=
    (analyticAt_id.smul analyticAt_const).sub analyticAt_const
  let R₀ : C(K, E →L[ℂ] D) :=
    ⟨fun w => wannierGraphInverse (A₀ w.val), continuous_iff_continuousAt.mpr fun w =>
      ((wannier_graph_inverse_analyticAt (A₀ w.val) (h₀ w.val w.property)).comp (hA₀ w.val)).continuousAt.comp
        continuous_subtype_val.continuousAt⟩
  have hLeft (w : K) : R₀ w ∘L A₀ w = 1 := (graphInverse_spec (h₀ w.val w.property)).1
  have hRight (w : K) : A₀ w ∘L R₀ w = 1 := (graphInverse_spec (h₀ w.val w.property)).2
  let L := graphChartPerturbationL R₀
  let U (H : D →L[ℂ] E) : C(K, E →L[ℂ] E) := 1 + L (H₀ - H)
  have hEq (H : D →L[ℂ] E) (w : K) : U H w = (w.val • J - H) ∘L R₀ w := by
    change (1 + L (H₀ - H)) w = _
    rw [ContinuousMap.add_apply, ContinuousMap.one_apply]
    change 1 + (H₀ - H) ∘L R₀ w = (w.val • J - H) ∘L R₀ w
    rw [← hRight w, ← ContinuousLinearMap.add_comp]
    have he : A₀ w + (H₀ - H) = w.val • J - H := by
      dsimp only [A₀]
      abel
    exact congrArg (fun A : D →L[ℂ] E => A ∘L R₀ w) he
  have hU₀ : U H₀ = 1 := by
    apply ContinuousMap.ext
    intro w
    change U H₀ w = (1 : E →L[ℂ] E)
    exact (hEq H₀ w).trans (hRight w)
  have hU : AnalyticAt ℂ U H₀ := graphChart_add_analytic L H₀
  have hUnit : IsUnit (U H₀) := hU₀.symm ▸ isUnit_one
  clear_value U R₀
  have hu : ∀ᶠ H in 𝓝 H₀, IsUnit (U H) :=
    graphChart_eventually_unit U H₀ hU.continuousAt hU₀
  have hGraph (H : D →L[ℂ] E) (h : IsUnit (U H)) (w : K) :
      WannierGraphInvertible (w.val • J - H) ∧
        wannierGraphInverse (w.val • J - H) = R₀ w ∘L (Ring.inverse (U H)) w :=
    graphInverse_evaluate_chart (w.val • J - H) (A₀ w) (R₀ w) (hLeft w) (U H) w (hEq H w) h
  have hNear : ∀ᶠ H in 𝓝 H₀, ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H) :=
    hu.mono (fun H h w hw => (hGraph H h ⟨w, hw⟩).1)
  let M : C(K, E →L[ℂ] E) := ⟨fun w => J ∘L R₀ w, continuous_const.clm_comp R₀.continuous⟩
  have hM (H : D →L[ℂ] E) (h : IsUnit (U H)) (w : K) :
      M w ∘L (Ring.inverse (U H)) w = J ∘L wannierGraphInverse (w.val • J - H) := by
    change (J ∘L R₀ w) ∘L (Ring.inverse (U H)) w = _
    rw [(hGraph H h w).2, ContinuousLinearMap.comp_assoc]
  exact ⟨hNear, graphContour_chart_eventually J H₀ c hR U M hU hUnit hu hM⟩

/-- The analytic Riesz integral is defined on an open set of graph maps
whose resolvent sets contain the whole circle. -/
theorem wannier_graph_riesz_analytic {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    let S := {H : D →L[ℂ] E | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H)}
    IsOpen S ∧ AnalyticOnNhd ℂ (fun H => wannierGraphRiesz J H c R) S := by
  refine ⟨isOpen_iff_mem_nhds.mpr fun H hH => (graphRiesz_local_chart J H c hR hH).1, ?_⟩
  exact fun H hH => (graphRiesz_local_chart J H c hR hH).2

private lemma graph_riesz_scalar_circle (c eig : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : eig ∉ sphere c R) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ w in C(c, R), (w - eig)⁻¹) =
      if eig ∈ ball c R then 1 else 0 := by
  by_cases h : eig ∈ ball c R
  · rw [if_pos h, circleIntegral.integral_sub_inv_of_mem_ball h]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
  · rw [if_neg h]
    have hOutside : eig ∉ closedBall c R := by
      intro heig
      have hLe : dist eig c ≤ R := mem_closedBall.mp heig
      rcases lt_or_eq_of_le hLe with hlt | heq
      · exact h (mem_ball.mpr hlt)
      · exact hGap (mem_sphere.mpr heq)
    have hDiff : DifferentiableOn ℂ (fun w : ℂ => (w - eig)⁻¹) (closedBall c R) :=
      (differentiableOn_id.sub (differentiableOn_const eig)).inv fun w hw =>
        sub_ne_zero.mpr fun he => hOutside (he ▸ hw)
    rw [(hDiff.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]

/-- With a complete orthonormal eigenbasis in the common graph domain,
the Riesz integral is the orthogonal projection onto the eigenvectors
inside the circle. A finite enclosed set gives its fiber rank. -/
theorem wannier_graph_riesz_hilbert_eigencluster {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (C : Finset ι) (hC : ∀ i, i ∈ C ↔ (eig i : ℂ) ∈ ball c R) :
    let Q := wannierGraphRiesz J H c R
    Q * Q = Q ∧ IsSelfAdjoint Q ∧
      Q.toLinearMap.range = Submodule.span ℂ (range (fun i : C => b i)) ∧
      Module.finrank ℂ Q.toLinearMap.range = C.card := by
  let Q := wannierGraphRiesz J H c R
  let W := Submodule.span ℂ (range (fun i : C => b i))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hGap (i : ι) : (eig i : ℂ) ∉ sphere c R := by
    intro hi
    let A := (eig i : ℂ) • J - H
    have he : A (u i) = 0 := by
      change (eig i : ℂ) • J (u i) - H (u i) = 0
      rw [hJ, hEig, sub_self]
    have hInv := (graphInverse_spec (hRes _ hi)).1
    have hu : u i = 0 := by
      have hu' := congrArg (fun F : D →L[ℂ] D => F (u i)) hInv
      change wannierGraphInverse A (A (u i)) = u i at hu'
      simpa only [he, map_zero] using hu'.symm
    have hb : b i = 0 := by rw [← hJ, hu, map_zero]
    exact (b.orthonormal.ne_zero i) hb
  let resolv (w : ℂ) := J ∘L wannierGraphInverse (w • J - H)
  have hAnal (w : ℂ) (hw : w ∈ sphere c R) : AnalyticAt ℂ resolv w := by
    have hA : AnalyticAt ℂ (fun y : ℂ => y • J - H) w :=
      (analyticAt_id.smul analyticAt_const).sub analyticAt_const
    have h := (wannier_graph_inverse_analyticAt (w • J - H) (hRes w hw)).comp
      (f := fun y : ℂ => y • J - H) hA
    exact ((ContinuousLinearMap.compL ℂ E D E J).analyticAt _).comp h
  have hCont : ContinuousOn resolv (sphere c R) := fun w hw => (hAnal w hw).continuousAt.continuousWithinAt
  have hInt : CircleIntegrable resolv c R := hCont.circleIntegrable hR.le
  have hAction (i : ι) (w : ℂ) (hw : w ∈ sphere c R) :
      resolv w (b i) = (w - (eig i : ℂ))⁻¹ • b i := by
    let A := w • J - H
    let d := w - (eig i : ℂ)
    have hNonzero : d ≠ 0 := sub_ne_zero.mpr fun he => hGap i (he ▸ hw)
    have hA : A (d⁻¹ • u i) = b i := by
      rw [map_smul]
      change d⁻¹ • (w • J (u i) - H (u i)) = b i
      rw [hJ, hEig, ← sub_smul, ← show d = w - (eig i : ℂ) from rfl,
        smul_smul, inv_mul_cancel₀ hNonzero, one_smul]
    have hLeft := (graphInverse_spec (hRes w hw)).1
    have hInv : wannierGraphInverse A (b i) = d⁻¹ • u i := by
      rw [← hA]
      exact congrArg (fun F : D →L[ℂ] D => F (d⁻¹ • u i)) hLeft
    change J (wannierGraphInverse A (b i)) = _
    rw [hInv, map_smul, hJ]
  have hQ (i : ι) : Q (b i) = if i ∈ C then b i else 0 := by
    let L : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (b i)
    have hLin : L (∮ w in C(c, R), resolv w) =
        ∮ w in C(c, R), resolv w (b i) := by
      simp only [circleIntegral]
      rw [← L.intervalIntegral_comp_comm hInt.out]
      simp only [map_smul, L, ContinuousLinearMap.apply_apply]
    change (2 * (Real.pi : ℂ) * I)⁻¹ • L (∮ w in C(c, R), resolv w) = _
    rw [hLin, circleIntegral.integral_congr hR.le (fun w hw => hAction i w hw), circleIntegral.integral_smul_const,
      smul_smul, graph_riesz_scalar_circle c (eig i : ℂ) hR (hGap i), ← hC]
    split_ifs <;> simp
  have hW (i : ι) : W.starProjection (b i) = if i ∈ C then b i else 0 := by
    by_cases hi : i ∈ C
    · rw [if_pos hi]
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [if_neg hi]
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero W.zero_mem
      have hKer : W ≤ (innerSL ℂ (b i)).toLinearMap.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        change inner ℂ (b i) (b j) = 0
        exact b.orthonormal.inner_eq_zero fun he => hi (he.symm ▸ j.property)
      intro y hy
      have he := LinearMap.mem_ker.mp (hKer hy)
      change inner ℂ (b i) y = 0 at he
      simpa only [sub_zero] using he
  have hQW : Q = W.starProjection := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
    rintro _ ⟨i, rfl⟩
    exact (hQ i).trans (hW i).symm
  change Q * Q = Q ∧ IsSelfAdjoint Q ∧ Q.toLinearMap.range = W ∧
    Module.finrank ℂ Q.toLinearMap.range = C.card
  rw [hQW]
  have hWR : W.starProjection.toLinearMap.range = W := Submodule.range_starProjection W
  refine ⟨W.isIdempotentElem_starProjection, isSelfAdjoint_starProjection W, hWR, ?_⟩
  rw [hWR]
  have hInd : LinearIndependent ℂ (fun i : C => b i) := b.orthonormal.linearIndependent.comp _ Subtype.coe_injective
  simpa only [W, Fintype.card_coe] using finrank_span_eq_card hInd

/-- A periodic analytic family on a common graph domain has the
Hilbert-space localization criterion for a finite enclosed eigencluster,
provided the real fibers have a complete orthonormal eigenbasis. -/
theorem wannier_graph_hamiltonian_localization_criterion {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ H s)
    (hPer : ∀ z k, H (Function.update z k (z k + 2 * Real.pi)) = H z)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ sphere c R,
      WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun k => (x k : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (C : (Fin 3 → ℝ) → Finset ι)
    (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R)
    (hRank : ∀ x, (C x).card = r + 1) :
    let Q (z : Fin 3 → ℂ) := wannierGraphRiesz J (H z) c R
    let t := s ∩ {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  let Q (z : Fin 3 → ℂ) := wannierGraphRiesz J (H z) c R
  let U := {A : D →L[ℂ] E | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - A)}
  let t := s ∩ H ⁻¹' U
  obtain ⟨hU, hRiesz⟩ := wannier_graph_riesz_analytic (D := D) (E := E) J c hR
  have ht : IsOpen t := hHol.continuousOn.isOpen_inter_preimage hs hU
  have hQ : AnalyticOnNhd ℂ Q t := fun z hz => (hRiesz (H z) hz.2).comp (hHol z hz.1)
  have hTreal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ t := ⟨hReal x, hRes x⟩
  have hQper (z : Fin 3 → ℂ) (k : Fin 3) :
      Q (Function.update z k (z k + 2 * Real.pi)) = Q z := by
    simp only [Q, hPer]
  have hFiber (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1 := by
    have he := wannier_graph_riesz_hilbert_eigencluster J (H (fun j => (x j : ℂ)))
      c hR (hRes x) (b x) (u x) (eig x) (hJ x) (hEig x) (C x) (hC x)
    exact ⟨he.1, he.2.1, he.2.2.2.trans (hRank x)⟩
  obtain ⟨W, hW, β, _, hEquiv⟩ :=
    wannier_hilbert_localization_finite_flux_criterion Q t ht hTreal hQ hQper hFiber
  exact ⟨ht, hQ, W, hW, β, hEquiv⟩

/-- A given analytic Bloch trivialization converts a covariant projector
to a strictly periodic one. If the trivialization is unitary on real
momenta, the transformed fibers are orthogonal and retain their rank. -/
theorem wannier_covariant_projector_localization_criterion {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (P U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (τ : Fin 3 → (E →L[ℂ] E)ˣ)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : AnalyticOnNhd ℂ P s) (hU : AnalyticOnNhd ℂ U s)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      star (U z) = Ring.inverse (U z))
    (hCov : ∀ z k,
      P (Function.update z k (z k + 2 * Real.pi)) =
        (τ k : E →L[ℂ] E) * P z * (↑((τ k)⁻¹) : E →L[ℂ] E))
    (hTriv : ∀ z k,
      U (Function.update z k (z k + 2 * Real.pi)) * (τ k : E →L[ℂ] E) = U z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧
        Module.finrank ℂ (P z).toLinearMap.range = r + 1) :
    let Q (z : Fin 3 → ℂ) := U z * P z * Ring.inverse (U z)
    (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q s) := by
  let Q (z : Fin 3 → ℂ) := U z * P z * Ring.inverse (U z)
  have hInv : AnalyticOnNhd ℂ (fun z => Ring.inverse (U z)) s := by
    intro z hz
    have h : AnalyticAt ℂ Ring.inverse (U z) := by
      simpa only [IsUnit.unit_spec] using
        (analyticAt_inverse (𝕜 := ℂ) (A := E →L[ℂ] E) (hUnit z).unit)
    exact h.comp (hU z hz)
  have hQ : AnalyticOnNhd ℂ Q s := fun z hz => ((hU z hz).mul (hP z hz)).mul (hInv z hz)
  have hQper (z : Fin 3 → ℂ) (k : Fin 3) :
      Q (Function.update z k (z k + 2 * Real.pi)) = Q z := by
    let w := Function.update z k (z k + 2 * Real.pi)
    let a : E →L[ℂ] E := τ k
    let b : E →L[ℂ] E := ↑((τ k)⁻¹)
    have hba : b * a = 1 := (τ k).inv_val
    have hU' : U w * a = U z := hTriv z k
    have hR : U w * (a * Ring.inverse (U z)) = 1 := by
      rw [← mul_assoc, hU', Ring.mul_inverse_cancel _ (hUnit z)]
    have hInv' : Ring.inverse (U w) = a * Ring.inverse (U z) := by
      have he := congrArg (fun L => Ring.inverse (U w) * L) hR
      rw [← mul_assoc, Ring.inverse_mul_cancel _ (hUnit w), one_mul, mul_one] at he
      exact he.symm
    have hCov' : P w = a * P z * b := hCov z k
    change U w * P w * Ring.inverse (U w) = U z * P z * Ring.inverse (U z)
    rw [hCov', hInv']
    calc
      _ = (U w * a) * P z * ((b * a) * Ring.inverse (U z)) := by noncomm_ring
      _ = _ := by rw [hU', hba, one_mul]
  have hData (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1 := by
    let z : Fin 3 → ℂ := fun j => x j
    let A := U z * P z
    let B := P z * Ring.inverse (U z)
    have hIdem : P z * P z = P z := (hFiber x).1
    have hAB : A ∘L B = Q z := by
      change (U z * P z) * (P z * Ring.inverse (U z)) = _
      calc
        _ = U z * (P z * P z) * Ring.inverse (U z) := by noncomm_ring
        _ = _ := by rw [hIdem] <;> rfl
    have hBA : B ∘L A = P z := by
      change (P z * Ring.inverse (U z)) * (U z * P z) = _
      calc
        _ = P z * (Ring.inverse (U z) * U z) * P z := by noncomm_ring
        _ = _ := by rw [Ring.inverse_mul_cancel _ (hUnit z), mul_one, hIdem]
    have hAP : A ∘L P z = A := by
      change (U z * P z) * P z = U z * P z
      rw [mul_assoc, hIdem]
    have hQQ : Q z * Q z = Q z := by
      rw [← hAB]
      change (A ∘L B) ∘L (A ∘L B) = A ∘L B
      rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc B A B,
        hBA, ← ContinuousLinearMap.comp_assoc, hAP]
    have hHerm : IsSelfAdjoint (Q z) := by
      have hStarU : star (U z) = Ring.inverse (U z) := hUnitary x
      have hStarI : star (Ring.inverse (U z)) = U z := by
        rw [← hStarU, star_star]
      have hStarP : star (P z) = P z := (hFiber x).2.1.star_eq
      change star (U z * P z * Ring.inverse (U z)) = _
      simp only [star_mul, hStarU, hStarI, hStarP, mul_assoc, Q]
    have hRank := wannier_compressed_ranges_finrank_eq (P z) (Q z) A B hIdem hQQ hBA hAB
    exact ⟨hQQ, hHerm, hRank.symm.trans (hFiber x).2.2⟩
  obtain ⟨W, hW, β, _, hEquiv⟩ :=
    wannier_hilbert_localization_finite_flux_criterion Q s hs hReal hQ hQper hData
  exact ⟨hQper, W, hW, β, hEquiv⟩

private lemma graphTransport_spec {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A A' : D →L[ℂ] E) (S : D ≃L[ℂ] D) (T : E ≃L[ℂ] E)
    (hA : ∀ x, A' (S x) = T (A x)) (h : WannierGraphInvertible A) :
    let B := T.arrowCongr S (wannierGraphInverse A)
    B ∘L A' = 1 ∧ A' ∘L B = 1 := by
  let B := T.arrowCongr S (wannierGraphInverse A)
  refine ⟨?_, ?_⟩
  · ext x
    have hx := hA (S.symm x)
    rw [S.apply_symm_apply] at hx
    have hL := DFunLike.congr_fun (graphInverse_spec h).1 (S.symm x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at hL
    change S (wannierGraphInverse A (T.symm (A' x))) = x
    rw [hx, T.symm_apply_apply, hL, S.apply_symm_apply]
  · ext x
    have hR := DFunLike.congr_fun (graphInverse_spec h).2 (T.symm x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] at hR
    change A' (S (wannierGraphInverse A (T.symm x))) = x
    rw [hA, hR, T.apply_symm_apply]

/-- The Riesz integral intertwines graph-domain and ambient changes of
coordinates. The total inverse convention also preserves this identity
where a graph map on the contour is singular. -/
theorem wannier_graph_riesz_covariance {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (J H H' : D →L[ℂ] E) (S : D ≃L[ℂ] D) (T : E ≃L[ℂ] E)
    (hJ : ∀ x, J (S x) = T (J x)) (hH : ∀ x, H' (S x) = T (H x))
    (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    wannierGraphRiesz J H' c R = T.arrowCongr T (wannierGraphRiesz J H c R) := by
  let A (w : ℂ) := w • J - H
  let A' (w : ℂ) := w • J - H'
  have hA (w : ℂ) (x : D) : A' w (S x) = T (A w x) := by
    simp only [A, A', ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      hJ, hH, map_sub, map_smul]
  have hInv (w : ℂ) :
      wannierGraphInverse (A' w) = T.arrowCongr S (wannierGraphInverse (A w)) := by
    by_cases h : WannierGraphInvertible (A w)
    · have he := graphTransport_spec (A w) (A' w) S T (hA w) h
      exact graphInverse_eq he.1 he.2
    · have h' : ¬WannierGraphInvertible (A' w) := by
        intro hp
        have hSymm (x : D) : A w (S.symm x) = T.symm (A' w x) := by
          have hx := hA w (S.symm x)
          rw [S.apply_symm_apply] at hx
          rw [hx, T.symm_apply_apply]
        have he := graphTransport_spec (A' w) (A w) S.symm T.symm hSymm hp
        exact h ⟨_, he.1, he.2⟩
      simp only [wannierGraphInverse, dif_neg h, dif_neg h', map_zero]
  let F (w : ℂ) := J ∘L wannierGraphInverse (A w)
  let L := T.arrowCongr T
  have hF : EqOn (fun w => J ∘L wannierGraphInverse (A' w)) (fun w => L (F w))
      (sphere c R) := by
    intro w _
    change J ∘L wannierGraphInverse (A' w) = L (F w)
    rw [hInv w]
    ext x
    exact hJ (wannierGraphInverse (A w) (T.symm x))
  have hIntegral :
      (∮ w in C(c, R), L (F w)) = L (∮ w in C(c, R), F w) := by
    rw [circleIntegral_def_Icc, circleIntegral_def_Icc]
    letI : NormedSpace ℝ (E →L[ℂ] E) := NormedSpace.complexToReal
    have hEq : (fun θ : ℝ => deriv (circleMap c R) θ • L (F (circleMap c R θ))) =
        (fun θ : ℝ => L (deriv (circleMap c R) θ • F (circleMap c R θ))) := by
      funext θ
      exact (map_smul L (deriv (circleMap c R) θ) (F (circleMap c R θ))).symm
    rw [hEq]
    exact L.integral_comp_comm
      (μ := (volume : Measure ℝ).restrict (Icc 0 (2 * Real.pi)))
      (fun θ : ℝ => deriv (circleMap c R) θ • F (circleMap c R θ))
  change (2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ w in C(c, R), J ∘L wannierGraphInverse (A' w)) =
    L ((2 * (Real.pi : ℂ) * I)⁻¹ • (∮ w in C(c, R), F w))
  rw [circleIntegral.integral_congr hR hF, hIntegral, map_smul]

/-- For a covariant analytic Hamiltonian on a common graph domain, a
given analytic Bloch trivialization that is unitary on real momentum
yields the compressed-flux criterion for localization of the enclosed
eigencluster in that periodic trivialization. -/
theorem wannier_covariant_graph_hamiltonian_localization_criterion {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (J : D →L[ℂ] E) (H : (Fin 3 → ℂ) → D →L[ℂ] E)
    (S : Fin 3 → D ≃L[ℂ] D) (T : Fin 3 → E ≃L[ℂ] E)
    (hInc : ∀ k x, J (S k x) = T k (J x))
    (hHCov : ∀ z k x,
      H (Function.update z k (z k + 2 * Real.pi)) (S k x) = T k (H z x))
    (U : (Fin 3 → ℂ) → E →L[ℂ] E)
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ H s) (hU : AnalyticOnNhd ℂ U s)
    (hUnit : ∀ z, IsUnit (U z))
    (hUnitary : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      star (U z) = Ring.inverse (U z))
    (hTriv : ∀ z k, U (Function.update z k (z k + 2 * Real.pi)) *
      (T k).toContinuousLinearMap = U z)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hRes : ∀ (x : Fin 3 → ℝ), ∀ w ∈ sphere c R,
      WannierGraphInvertible (w • J - H (fun i => (x i : ℂ))))
    (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ E) (u : (Fin 3 → ℝ) → ι → D)
    (eig : (Fin 3 → ℝ) → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i)
    (hEig : ∀ x i, H (fun k => (x k : ℂ)) (u x i) = (eig x i : ℂ) • b x i)
    (C : (Fin 3 → ℝ) → Finset ι)
    (hC : ∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R)
    (hRank : ∀ x, (C x).card = r + 1) :
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := s ∩ {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ β : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W,
        (WannierThreeFaceFluxZero
          (fun p => wannierHilbertCompressedMatrix W β (Q (wannierGappedMomentum p))) ↔
          WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  let P (z : Fin 3 → ℂ) := wannierGraphRiesz J (H z) c R
  let V := {A : D →L[ℂ] E | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - A)}
  let t := s ∩ H ⁻¹' V
  obtain ⟨hV, hRiesz⟩ := wannier_graph_riesz_analytic (D := D) (E := E) J c hR
  have ht : IsOpen t := hHol.continuousOn.isOpen_inter_preimage hs hV
  have hP : AnalyticOnNhd ℂ P t := fun z hz => (hRiesz (H z) hz.2).comp (hHol z hz.1)
  have hTreal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ t := ⟨hReal x, hRes x⟩
  let τ (k : Fin 3) : (E →L[ℂ] E)ˣ := (T k).toUnit
  have hFiber (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      P z * P z = P z ∧ IsSelfAdjoint (P z) ∧ Module.finrank ℂ (P z).toLinearMap.range = r + 1 := by
    have he := wannier_graph_riesz_hilbert_eigencluster J (H (fun j => (x j : ℂ)))
      c hR (hRes x) (b x) (u x) (eig x) (hJ x) (hEig x) (C x) (hC x)
    exact ⟨he.1, he.2.1, he.2.2.2.trans (hRank x)⟩
  exact ⟨ht, wannier_covariant_projector_localization_criterion P U τ t ht hTreal hP
    (hU.mono inter_subset_left) hUnit hUnitary
    (fun z k => by
      let z' := Function.update z k (z k + 2 * Real.pi)
      exact wannier_graph_riesz_covariance J (H z) (H z') (S k) (T k)
        (hInc k) (hHCov z k) c hR.le)
    (fun z k => hTriv z k) hFiber⟩

end Coelestis.SolidElectronic
