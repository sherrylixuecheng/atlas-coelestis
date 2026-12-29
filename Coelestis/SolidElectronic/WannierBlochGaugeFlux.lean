import Coelestis.SolidElectronic.WannierIntrinsicLocalization
import Coelestis.SolidElectronic.WannierHilbertFiniteReduction

/-!
# BS-15 · Bloch gauge and intrinsic face flux

The occupied curvature has the same face integral before and after a
Bloch trivialization whose reciprocal transformations are constant on
the fibers. A common finite realization produces the same compressed
projector in both gauges. Twisted periodicity cancels in the trace of
the connection difference, so its curl has zero cell integral.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (4)–(6),
doi:10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory Set
open scoped Topology ContDiff Classical

noncomputable section

private lemma gaugeRealOperatorComp {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] :
    IsBoundedBilinearMap ℝ
      (fun p : (V →L[ℂ] W) × (U →L[ℂ] V) => p.1.comp p.2) := by
  have h := isBoundedBilinearMap_comp (𝕜 := ℂ) (E := U) (F := V) (G := W)
  exact ⟨h.add_left, fun r f g => h.smul_left (r : ℂ) f g,
    h.add_right, fun r f g => h.smul_right (r : ℂ) f g, h.bound⟩

/-- Composition of complex continuous linear maps is smooth in real face
coordinates when the two operator families are smooth. -/
lemma wannier_operator_comp_contDiff {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : ℝ × ℝ → V →L[ℂ] W} {B : ℝ × ℝ → U →L[ℂ] V}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    ContDiff ℝ 2 (fun k => (A k).comp (B k)) :=
  (gaugeRealOperatorComp (U := U) (V := V) (W := W)).contDiff.comp (hA.prodMk hB)

private lemma gaugeOperatorComp_partial {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A : ℝ × ℝ → V →L[ℂ] W) (B : ℝ × ℝ → U →L[ℂ] V)
    (x v : ℝ × ℝ) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun k => (A k).comp (B k)) x v =
      (fderiv ℝ A x v).comp (B x) + (A x).comp (fderiv ℝ B x v) := by
  have h := (gaugeRealOperatorComp (U := U) (V := V) (W := W)).hasFDerivAt (A x, B x)
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] U →L[ℂ] W => L v)
    ((h.comp x (hA.hasFDerivAt.prodMk hB.hasFDerivAt)).fderiv)
  simpa [Function.comp_def, IsBoundedBilinearMap.deriv_apply, add_comm] using he

private def gaugeTraceL {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] : (W →L[ℂ] W) →L[ℝ] ℝ :=
  Complex.imCLM.comp
    (((LinearMap.trace ℂ W).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap.restrictScalars ℝ)

private lemma gaugeConnection_smooth {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (v : ℝ × ℝ) :
    ContDiff ℝ 1 (wannierCompressionConnectionDifference A B v) := by
  have hDv := (hB.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := v))
  have hComp := gaugeRealOperatorComp.contDiff.comp
    ((hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).prodMk hDv)
  exact gaugeTraceL.contDiff.comp hComp

private lemma gaugeConnection_periodic {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hB : ContDiff ℝ 2 B) (v t : ℝ × ℝ) (S T : E →L[ℂ] E)
    (hST : S.comp T = 1)
    (hAper : ∀ x, A (x + t) = (A x).comp S) (hBper : ∀ x, B (x + t) = T.comp (B x)) :
    Function.Periodic (wannierCompressionConnectionDifference A B v) t := by
  intro x
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := B) (x := x) t
  rw [funext hBper] at hd
  have hDiff : DifferentiableAt ℝ B x := hB.differentiable (by norm_num) x
  have hD : fderiv ℝ B (x + t) v = T.comp (fderiv ℝ B x v) := by
    rw [← hd, gaugeOperatorComp_partial (fun _ => T) B x v (differentiableAt_const T) hDiff]
    simp
  unfold wannierCompressionConnectionDifference
  rw [hAper, hD, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc S,
    hST, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private lemma twisted_compression_flux {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P : ℝ × ℝ → E →L[ℂ] E) (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ k, (B k).comp (A k) = P k)
    (hAP : ∀ k, (A k).comp (P k) = A k) (hPB : ∀ k, (P k).comp (B k) = B k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range)
    (hPer : ∀ v t, t = (1, 0) ∨ t = (0, 1) →
      Function.Periodic (wannierCompressionConnectionDifference A B v) t) :
    let Q (k : ℝ × ℝ) := (A k).comp (B k)
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) k) =
      ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
        gaugeTraceL (Q k * (fderiv ℝ Q k (1, 0) * fderiv ℝ Q k (0, 1) -
          fderiv ℝ Q k (0, 1) * fderiv ℝ Q k (1, 0))) := by
  intro Q
  let I := Icc ((0, 0) : ℝ × ℝ) (1, 1)
  let U := wannierHilbertTraceCurvature P (1, 0) (0, 1)
  let V (k : ℝ × ℝ) := gaugeTraceL (Q k *
    (fderiv ℝ Q k (1, 0) * fderiv ℝ Q k (0, 1) -
      fderiv ℝ Q k (0, 1) * fderiv ℝ Q k (1, 0)))
  let Ax := wannierCompressionConnectionDifference A B (1, 0)
  let Ay := wannierCompressionConnectionDifference A B (0, 1)
  have hQ : ContDiff ℝ 2 Q := wannier_operator_comp_contDiff hA hB
  have hEq : U = fun k => V k + berryConnectionCurl Ax Ay k := by
    funext k
    have h := wannier_hilbert_curvature_transport P A B hA hB hBA hAP hPB hFinite k
    change U k - V k = berryConnectionCurl Ax Ay k at h
    linarith only [h]
  have hAx := gaugeConnection_smooth A B hA hB (1, 0)
  have hAy := gaugeConnection_smooth A B hA hB (0, 1)
  have hFlux : (∫ k in I, berryConnectionCurl Ax Ay k) = 0 := by
    apply berry_connection_periodic_flux_zero _ _ _ _ ⟨zero_le_one, zero_le_one⟩ hAx hAy
    · intro y
      simpa [Ay] using (hPer (0, 1) (1, 0) (Or.inl rfl) (0, y)).symm
    · intro x
      simpa [Ax] using (hPer (1, 0) (0, 1) (Or.inr rfl) (x, 0)).symm
  have hV : IntegrableOn V I := by
    have hD (v : ℝ × ℝ) : Continuous (fun k => fderiv ℝ Q k v) :=
      (ContinuousLinearMap.apply ℝ (W →L[ℂ] W) v).continuous.comp
        ((hQ.fderiv_right (m := 1) (by norm_num)).continuous)
    have hInner : Continuous V := gaugeTraceL.continuous.comp
      (hQ.continuous.mul (((hD (1, 0)).mul (hD (0, 1))).sub ((hD (0, 1)).mul (hD (1, 0)))))
    exact hInner.continuousOn.integrableOn_compact isCompact_Icc
  have hCurl : IntegrableOn (berryConnectionCurl Ax Ay) I := by
    have hPartial (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ) :
        Continuous (fun k => fderiv ℝ f k v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((hf.fderiv_right (m := 0) (by norm_num)).continuous)
    exact ((hPartial Ay hAy (1, 0)).sub (hPartial Ax hAx (0, 1))).continuousOn.integrableOn_compact
      isCompact_Icc
  change (∫ k in I, U k) = ∫ k in I, V k
  rw [hEq, integral_add hV hCurl, hFlux, add_zero]

/-- Intrinsic curvature flux is invariant under a reciprocal change of
Bloch gauge with constant gluing maps. The same finite compression of the
periodic projector realizes both occupied bundles on the face. -/
theorem wannier_bloch_gauge_face_flux_of_compression {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P Q : ℝ × ℝ → E →L[ℂ] E)
    (U V : ℝ × ℝ → E →L[ℂ] E)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hInv : ∀ x, (U x).comp (V x) = 1 ∧ (V x).comp (U x) = 1)
    (hGauge : ∀ x, P x = (V x).comp ((Q x).comp (U x)))
    (hTwist : ∀ t, t = (1, 0) ∨ t = (0, 1) → ∃ S T : E →L[ℂ] E,
      S.comp T = 1 ∧ (∀ x, U (x + t) = (U x).comp S) ∧ (∀ x, V (x + t) = T.comp (V x)))
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ x, (B x).comp (A x) = Q x)
    (hAQ : ∀ x, (A x).comp (Q x) = A x) (hQB : ∀ x, (Q x).comp (B x) = B x)
    (hAPer : ∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic A t)
    (hBPer : ∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic B t)
    (hFinP : ∀ x, FiniteDimensional ℂ (P x).toLinearMap.range)
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    (∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) x) =
      ∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature Q (1, 0) (0, 1) x := by
  let A' (x : ℝ × ℝ) := (A x).comp (U x)
  let B' (x : ℝ × ℝ) := (V x).comp (B x)
  have hA' : ContDiff ℝ 2 A' := wannier_operator_comp_contDiff hA hU
  have hB' : ContDiff ℝ 2 B' := wannier_operator_comp_contDiff hV hB
  have hBA' (x : ℝ × ℝ) : (B' x).comp (A' x) = P x := by
    simp only [A', B', hGauge, ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (B x), hBA]
  have hAP' (x : ℝ × ℝ) : (A' x).comp (P x) = A' x := by
    change (A x ∘L U x) ∘L P x = A x ∘L U x
    rw [hGauge, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (U x),
      (hInv x).1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ← ContinuousLinearMap.comp_assoc (A x), hAQ]
  have hPB' (x : ℝ × ℝ) : (P x).comp (B' x) = B' x := by
    change P x ∘L (V x ∘L B x) = V x ∘L B x
    rw [hGauge]
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (U x), (hInv x).1, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp, hQB]
  have hSame (x : ℝ × ℝ) : (A' x).comp (B' x) = (A x).comp (B x) := by
    simp only [A', B', ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc (U x), (hInv x).1, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  have hConnP (v t : ℝ × ℝ) (ht : t = (1, 0) ∨ t = (0, 1)) :
      Function.Periodic (wannierCompressionConnectionDifference A' B' v) t := by
    obtain ⟨S,T,hST,hUS,hVT⟩ := hTwist t ht
    apply gaugeConnection_periodic A' B' hB' v t S T hST
    · intro x
      simp only [A', hAPer t ht x, hUS, ContinuousLinearMap.comp_assoc]
    · intro x
      simp only [B', hBPer t ht x, hVT, ContinuousLinearMap.comp_assoc]
  have hConnQ (v t : ℝ × ℝ) (ht : t = (1, 0) ∨ t = (0, 1)) :
      Function.Periodic (wannierCompressionConnectionDifference A B v) t := by
    apply gaugeConnection_periodic A B hB v t 1 1 (by simp [ContinuousLinearMap.one_def])
    · intro x
      simpa [ContinuousLinearMap.one_def] using hAPer t ht x
    · intro x
      simpa [ContinuousLinearMap.one_def] using hBPer t ht x
  have hP := twisted_compression_flux P A' B' hA' hB' hBA' hAP' hPB' hFinP hConnP
  have hQ := twisted_compression_flux Q A B hA hB hBA hAQ hQB hFinQ hConnQ
  rw [funext hSame] at hP
  exact hP.trans hQ.symm

private lemma bloch_gauge_fiber_maps {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : Submodule ℂ E) [FiniteDimensional ℂ W] (P : E →L[ℂ] E)
    (hIdem : P * P = P) (hDefect : ‖P * (1 - W.starProjection) * P‖ < 1) :
    let A := W.orthogonalProjectionOnto ∘L P
    let B := wannierHilbertInverseCompression W P
    B ∘L A = P ∧ A ∘L P = A ∧ P ∘L B = B := by
  let π := W.starProjection
  let T := 1 - P * (1 - π) * P
  let C := Ring.inverse T
  let A := W.orthogonalProjectionOnto ∘L P
  let B := wannierHilbertInverseCompression W P
  have hUnit : IsUnit T := (Units.oneSub _ hDefect).isUnit
  have hTP : T * P = P * π * P := by
    calc
      T * P = P - (P * (1 - π)) * (P * P) := by dsimp only [T]; noncomm_ring
      _ = _ := by rw [hIdem, mul_sub, mul_one, sub_mul, hIdem]; abel
  have hPT : P * T = P * π * P := by
    calc
      P * T = P - (P * P) * (1 - π) * P := by dsimp only [T]; noncomm_ring
      _ = _ := by rw [hIdem, mul_sub, mul_one, sub_mul, hIdem]; abel
  have hPC : P * C = C * P := by
    calc
      _ = C * (T * (P * C)) := (Ring.inverse_mul_cancel_left T (P * C) hUnit).symm
      _ = C * ((T * P) * C) := by rw [mul_assoc]
      _ = C * ((P * T) * C) := by rw [hTP, hPT]
      _ = _ := by rw [mul_assoc P, Ring.mul_inverse_cancel T hUnit, mul_one]
  have hBA : B ∘L A = P := by
    change (C ∘L (P ∘L W.subtypeL)) ∘L (W.orthogonalProjectionOnto ∘L P) = P
    have hComp : (P ∘L W.subtypeL) ∘L (W.orthogonalProjectionOnto ∘L P) = T * P := by
      rw [hTP]
      simp only [π, Submodule.starProjection, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [ContinuousLinearMap.comp_assoc C, hComp, ← ContinuousLinearMap.mul_def]
    exact Ring.inverse_mul_cancel_left T P hUnit
  have hAP : A ∘L P = A := by
    change (W.orthogonalProjectionOnto ∘L P) ∘L P = W.orthogonalProjectionOnto ∘L P
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def, hIdem]
  have hPB : P ∘L B = B := by
    change P ∘L (C ∘L (P ∘L W.subtypeL)) = C ∘L (P ∘L W.subtypeL)
    calc
      _ = (P * C * P) ∘L W.subtypeL := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (C * P * P) ∘L W.subtypeL := by rw [hPC]
      _ = _ := by
        rw [mul_assoc, hIdem]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  exact ⟨hBA, hAP, hPB⟩

/-- A smooth periodic finite-rank Hilbert projector admits smooth periodic
finite compression maps, with an orthogonal projector on their target. -/
theorem wannier_periodic_hilbert_face_compression {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Q : ℝ × ℝ → E →L[ℂ] E) (hQ : ContDiff ℝ 2 Q)
    (hIdem : ∀ x, Q x * Q x = Q x) (hHerm : ∀ x, IsSelfAdjoint (Q x))
    (hQx : Function.Periodic Q (1, 0)) (hQy : Function.Periodic Q (0, 1))
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    ∃ (W : Submodule ℂ E) (hW : FiniteDimensional ℂ W),
      letI := hW
      ∃ (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E),
        ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧
        (∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic A t) ∧
        (∀ t, t = (1, 0) ∨ t = (0, 1) → Function.Periodic B t) ∧
        ∀ x, (B x).comp (A x) = Q x ∧ (A x).comp (Q x) = A x ∧
          (Q x).comp (B x) = B x ∧ IsSelfAdjoint ((A x).comp (B x)) := by
  let K := Icc ((0, 0) : ℝ × ℝ) (1, 1)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨W, hW, _, _, _, _, _, _, _, hDefect, _⟩ :=
    wannier_compact_hilbert_projector_finite_reduction
      (fun k : K => Q k) (hQ.continuous.comp continuous_subtype_val)
      (fun k => hIdem k) (fun k => hHerm k) (fun k => hFinQ k)
  letI : FiniteDimensional ℂ W := hW
  have hD (x : ℝ × ℝ) : ‖Q x * (1 - W.starProjection) * Q x‖ < 1 := by
    let n : ℤ := ⌊x.1⌋
    let m : ℤ := ⌊x.2⌋
    let y : ℝ × ℝ := (x.1 - n, x.2 - m)
    have hy : y ∈ K := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact sub_nonneg.mpr (Int.floor_le x.1)
      · exact sub_nonneg.mpr (Int.floor_le x.2)
      · change x.1 - (⌊x.1⌋ : ℝ) ≤ 1
        linarith only [Int.lt_floor_add_one x.1]
      · change x.2 - (⌊x.2⌋ : ℝ) ≤ 1
        linarith only [Int.lt_floor_add_one x.2]
    have hX : y + (n • ((1, 0) : ℝ × ℝ) + m • ((0, 1) : ℝ × ℝ)) = x := by
      apply Prod.ext <;> simp [y, zsmul_eq_mul] <;> ring
    have hEq := ((hQx.zsmul n).add_period (hQy.zsmul m)) y
    rw [hX] at hEq
    rw [hEq]
    exact hDefect ⟨y, hy⟩
  let D (x : ℝ × ℝ) := Q x * (1 - W.starProjection) * Q x
  let A (x : ℝ × ℝ) := W.orthogonalProjectionOnto ∘L Q x
  let B (x : ℝ × ℝ) := wannierHilbertInverseCompression W (Q x)
  have hA : ContDiff ℝ 2 A :=
    wannier_operator_comp_contDiff (contDiff_const (c := W.orthogonalProjectionOnto)) hQ
  have hI : ContDiff ℝ 2 (fun x => Ring.inverse (1 - D x)) := by
    have hCD : ContDiff ℝ 2 D := (hQ.mul contDiff_const).mul hQ
    have hSub : ContDiff ℝ 2 (fun x => 1 - D x) := contDiff_const.sub hCD
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hUnit : IsUnit (1 - D x) := (Units.oneSub _ (hD x)).isUnit
    have he : ContDiffAt ℝ 2 Ring.inverse (1 - D x) := by
      simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ hUnit.unit
    exact he.comp x hSub.contDiffAt
  have hPart : ContDiff ℝ 2 (fun x => Q x ∘L W.subtypeL) :=
    wannier_operator_comp_contDiff hQ (contDiff_const (c := W.subtypeL))
  have hB : ContDiff ℝ 2 B := wannier_operator_comp_contDiff hI hPart
  have hData (x : ℝ × ℝ) := bloch_gauge_fiber_maps W (Q x) (hIdem x) (hD x)
  have hPer (t : ℝ × ℝ) (ht : t = (1, 0) ∨ t = (0, 1)) : Function.Periodic Q t := by
    rcases ht with h | h
    · simpa [h] using hQx
    · simpa [h] using hQy
  refine ⟨W, hW, A, B, hA, hB,
    (fun t ht x => congrArg (fun S => W.orthogonalProjectionOnto ∘L S) (hPer t ht x)),
    (fun t ht x => congrArg (wannierHilbertInverseCompression W) (hPer t ht x)), ?_⟩
  intro x
  refine ⟨(hData x).1, (hData x).2.1, (hData x).2.2, ?_⟩
  let I := Ring.inverse (1 - D x)
  have hT : IsSelfAdjoint (1 - D x) := by
    change star (1 - D x) = 1 - D x
    simp only [D, star_sub, star_one, star_mul, (hHerm x).star_eq,
      (isSelfAdjoint_starProjection W).star_eq, mul_assoc]
  have hIAdj : ContinuousLinearMap.adjoint I = I := hT.ringInverse.adjoint_eq
  have hAAdj : ContinuousLinearMap.adjoint (A x) = Q x ∘L W.subtypeL := by
    simp only [A, ContinuousLinearMap.adjoint_comp, (hHerm x).adjoint_eq,
      W.adjoint_orthogonalProjectionOnto]
  have hBComp : B x = I ∘L ContinuousLinearMap.adjoint (A x) := by
    rw [hAAdj]
    rfl
  change ContinuousLinearMap.adjoint ((A x).comp (B x)) = (A x).comp (B x)
  simp only [hBComp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    hIAdj, ContinuousLinearMap.comp_assoc]

/-- A smooth reciprocal Bloch gauge preserves the integrated occupied trace
curvature on a unit-period face. A common finite compression is constructed
from norm continuity and finite rank of the periodic orthogonal projectors. -/
theorem wannier_bloch_gauge_face_flux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q : ℝ × ℝ → E →L[ℂ] E) (U V : ℝ × ℝ → E →L[ℂ] E)
    (hQ : ContDiff ℝ 2 Q) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hInv : ∀ x, (U x).comp (V x) = 1 ∧ (V x).comp (U x) = 1)
    (hGauge : ∀ x, P x = (V x).comp ((Q x).comp (U x)))
    (hTwist : ∀ t, t = (1, 0) ∨ t = (0, 1) → ∃ S T : E →L[ℂ] E,
      S.comp T = 1 ∧ (∀ x, U (x + t) = (U x).comp S) ∧ (∀ x, V (x + t) = T.comp (V x)))
    (hIdem : ∀ x, Q x * Q x = Q x) (hHerm : ∀ x, IsSelfAdjoint (Q x))
    (hQx : Function.Periodic Q (1, 0)) (hQy : Function.Periodic Q (0, 1))
    (hFinP : ∀ x, FiniteDimensional ℂ (P x).toLinearMap.range)
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    (∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) x) =
      ∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature Q (1, 0) (0, 1) x := by
  obtain ⟨W, hW, A, B, hA, hB, hAPer, hBPer, hData⟩ :=
    wannier_periodic_hilbert_face_compression Q hQ hIdem hHerm hQx hQy hFinQ
  letI : FiniteDimensional ℂ W := hW
  exact wannier_bloch_gauge_face_flux_of_compression P Q U V hU hV hInv hGauge hTwist
    A B hA hB (fun x => (hData x).1) (fun x => (hData x).2.1) (fun x => (hData x).2.2.1)
    hAPer hBPer hFinP hFinQ

/-- The face-flux equality for the usual Bloch-phase interface: an invertible
phase, the conjugated periodic projector, and a reciprocal translation that
the phase trivializes. Smoothness and covariance of the inverse follow. -/
theorem wannier_bloch_phase_face_flux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (P Q U : ℝ × ℝ → E →L[ℂ] E)
    (hQ : ContDiff ℝ 2 Q) (hU : ContDiff ℝ 2 U)
    (hUnit : ∀ x, IsUnit (U x))
    (hGauge : ∀ x, Q x = U x * P x * Ring.inverse (U x))
    (hTriv : ∀ t, t = (1, 0) ∨ t = (0, 1) → ∃ T : E ≃L[ℂ] E,
      ∀ x, U (x + t) * T.toContinuousLinearMap = U x)
    (hIdem : ∀ x, Q x * Q x = Q x) (hHerm : ∀ x, IsSelfAdjoint (Q x))
    (hQx : Function.Periodic Q (1, 0)) (hQy : Function.Periodic Q (0, 1))
    (hFinQ : ∀ x, FiniteDimensional ℂ (Q x).toLinearMap.range) :
    (∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) x) =
      ∫ x in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature Q (1, 0) (0, 1) x := by
  let V (x : ℝ × ℝ) := Ring.inverse (U x)
  have hV : ContDiff ℝ 2 V := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have h : ContDiffAt ℝ 2 Ring.inverse (U x) := by
      simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse ℝ (hUnit x).unit
    exact h.comp x hU.contDiffAt
  have hInv (x : ℝ × ℝ) : U x * V x = 1 ∧ V x * U x = 1 :=
    ⟨Ring.mul_inverse_cancel _ (hUnit x), Ring.inverse_mul_cancel _ (hUnit x)⟩
  have hP (x : ℝ × ℝ) : P x = V x * (Q x * U x) := by
    rw [hGauge]
    calc
      _ = (V x * U x) * P x * (V x * U x) := by rw [(hInv x).2, one_mul, mul_one]
      _ = _ := by dsimp only [V]; noncomm_ring
  have hFinP (x : ℝ × ℝ) : FiniteDimensional ℂ (P x).toLinearMap.range := by
    letI : FiniteDimensional ℂ (Q x).toLinearMap.range := hFinQ x
    have he : (P x).toLinearMap.range = (Q x).toLinearMap.range.map (V x).toLinearMap := by
      ext y
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨Q x (U x f), ⟨U x f, rfl⟩, (DFunLike.congr_fun (hP x) f).symm⟩
      · rintro ⟨g, ⟨f, rfl⟩, rfl⟩
        refine ⟨V x f, ?_⟩
        have hi : U x (V x f) = f := DFunLike.congr_fun (hInv x).1 f
        change P x (V x f) = V x (Q x f)
        exact (DFunLike.congr_fun (hP x) (V x f)).trans (by
          change V x (Q x (U x (V x f))) = V x (Q x f)
          rw [hi])
    rw [he]
    infer_instance
  apply wannier_bloch_gauge_face_flux P Q U V hQ hU hV hInv hP
    _ hIdem hHerm hQx hQy hFinP hFinQ
  intro t ht
  obtain ⟨T, hT⟩ := hTriv t ht
  let S := T.symm.toContinuousLinearMap
  let C := T.toContinuousLinearMap
  have hSC : S * C = 1 := by
    apply ContinuousLinearMap.ext
    exact T.symm_apply_apply
  have hCS : C * S = 1 := by
    apply ContinuousLinearMap.ext
    exact T.apply_symm_apply
  refine ⟨S, C, hSC, ?_, ?_⟩
  · intro x
    change U (x + t) = U x * S
    rw [← hT x, mul_assoc, hCS, mul_one]
  · intro x
    change V (x + t) = C * V x
    have hp : U (x + t) * (C * V x) = 1 := by rw [← mul_assoc, hT, (hInv x).1]
    calc
      V (x + t) = V (x + t) * (U (x + t) * (C * V x)) := by rw [hp, mul_one]
      _ = _ := by rw [← mul_assoc, (hInv (x + t)).2, one_mul]

end

end Coelestis.SolidElectronic
