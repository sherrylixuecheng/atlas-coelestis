import Coelestis.SolidElectronic.WannierHilbertLocalization
import Mathlib.LinearAlgebra.Trace

/-!
# BS-15 · Intrinsic curvature of a finite-rank Hilbert projector

The trace is taken on the occupied range, so the ambient Hilbert space need not
be finite dimensional. The curvature comparison uses the trace of the connection
difference for mutually inverse maps on the occupied ranges.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*,
Phys. Rev. Lett. 98 (2007), 046402, equations (4)–(6),
doi:10.1103/PhysRevLett.98.046402 (arXiv:cond-mat/0606726).
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

/-- Trace of the ambient operator after compression to the occupied range by the
projector itself. For an orthogonal projector this is the occupied trace of
the operator in an orthonormal frame. -/
def wannierOccupiedTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P C : E →L[ℂ] E) : ℂ :=
  LinearMap.trace ℂ P.toLinearMap.range
    (P.toLinearMap.rangeRestrict.comp (C.toLinearMap.comp P.toLinearMap.range.subtype))

/-- Intrinsic real curvature, expressed as the imaginary part of the occupied
trace of the commutator of the Cartesian derivatives. -/
def wannierHilbertTraceCurvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : X → E →L[ℂ] E) (u v x : X) : ℝ :=
  (wannierOccupiedTrace (P x)
    (fderiv ℝ P x u * fderiv ℝ P x v - fderiv ℝ P x v * fderiv ℝ P x u)).im

/-- Trace of the connection change determined by the fiber maps. -/
def wannierCompressionConnectionDifference {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E) (v x : ℝ × ℝ) : ℝ :=
  (LinearMap.trace ℂ W ((A x).comp (fderiv ℝ B x v)).toLinearMap).im

/-- Cyclicity identifies the intrinsic trace with the ambient trace in a
finite-dimensional realization of the occupied range. -/
theorem wannier_occupied_trace_transport {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P C : E →L[ℂ] E) [FiniteDimensional ℂ P.toLinearMap.range]
    (A : E →L[ℂ] W) (B : W →L[ℂ] E)
    (hBA : B.comp A = P) (hAP : A.comp P = A) (hPB : P.comp B = B) :
    wannierOccupiedTrace P C = LinearMap.trace ℂ W (A.comp (C.comp B)).toLinearMap := by
  let i := P.toLinearMap.range.subtype
  let p := P.toLinearMap.rangeRestrict
  let a := A.toLinearMap.comp i
  let b := p.comp B.toLinearMap
  let c := p.comp (C.toLinearMap.comp i)
  have hba : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, hx⟩ := z.property
    apply Subtype.ext
    have h₁ (y : E) : B (A y) = P y := congrArg (fun f : E →L[ℂ] E => f y) hBA
    have h₂ (y : E) : A (P y) = A y := congrArg (fun f : E →L[ℂ] W => f y) hAP
    change P (B (A (z : E))) = (z : E)
    have hFix : P (z : E) = (z : E) := by
      rw [← hx]
      change P (P x) = P x
      calc
        _ = B (A (P x)) := (h₁ _).symm
        _ = B (A x) := congrArg B (h₂ x)
        _ = _ := h₁ x
    simp only [h₁, hFix]
  have hc : a.comp (c.comp b) = (A.comp (C.comp B)).toLinearMap := by
    apply LinearMap.ext
    intro y
    have h₁ (x : E) : A (P x) = A x := congrArg (fun f : E →L[ℂ] W => f x) hAP
    have h₂ (w : W) : P (B w) = B w := congrArg (fun f : W →L[ℂ] E => f w) hPB
    change A (P (C (P (B y)))) = A (C (B y))
    rw [h₁, h₂]
  change LinearMap.trace ℂ _ c = _
  calc
    _ = LinearMap.trace ℂ _ ((c.comp b).comp a) := by
      rw [LinearMap.comp_assoc, hba, LinearMap.comp_id]
    _ = LinearMap.trace ℂ W (a.comp (c.comp b)) := LinearMap.trace_comp_comm' a (c.comp b)
    _ = _ := by rw [hc]

private def operatorTrace {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (D : W →L[ℂ] W) : ℂ :=
  LinearMap.trace ℂ W D.toLinearMap

private lemma operatorTrace_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (X Y : W →L[ℂ] W) : operatorTrace (X + Y) = operatorTrace X + operatorTrace Y := by
  change LinearMap.trace ℂ W (X.toLinearMap + Y.toLinearMap) = _
  exact map_add (LinearMap.trace ℂ W) _ _

private lemma operatorTrace_sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (X Y : W →L[ℂ] W) : operatorTrace (X - Y) = operatorTrace X - operatorTrace Y := by
  change LinearMap.trace ℂ W (X.toLinearMap - Y.toLinearMap) = _
  exact map_sub (LinearMap.trace ℂ W) _ _

private lemma operatorTrace_cycle {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (X Y : W →L[ℂ] W) : operatorTrace (X * Y) = operatorTrace (Y * X) :=
  LinearMap.trace_mul_comm ℂ X.toLinearMap Y.toLinearMap

private lemma projectorTraceBlock {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (Q Mx My Nx Ny : W →L[ℂ] W)
    (hMx : Mx * Q = Mx) (hMy : My * Q = My)
    (hNx : Q * Nx = Nx) (hNy : Q * Ny = Ny)
    (hx : Q * (Mx + Nx) * Q = 0) (hy : Q * (My + Ny) * Q = 0) :
    operatorTrace (Q * ((Mx + Nx) * (My + Ny) - (My + Ny) * (Mx + Nx))) =
      operatorTrace (Nx * My - Ny * Mx) := by
  have hx' : Nx * Q = -(Q * Mx) := by
    rw [mul_add, add_mul, mul_assoc Q Mx Q, hMx, hNx] at hx
    exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hx)
  have hy' : Ny * Q = -(Q * My) := by
    rw [mul_add, add_mul, mul_assoc Q My Q, hMy, hNy] at hy
    exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hy)
  have hXY : Q * (Mx + Nx) * (My + Ny) =
      Nx * My + (Q * Mx) * (Q * My) := by
    calc
      _ = Q * (Mx + Nx) * (1 - Q) * (My + Ny) := by
        rw [mul_sub, mul_one, hx, sub_zero]
      _ = (Nx - Nx * Q) * (My + Ny) := by
        rw [mul_add Q, hNx, add_mul, mul_sub (Q * Mx) 1 Q, mul_sub Nx 1 Q,
          mul_one, mul_one, mul_assoc Q Mx Q, hMx, sub_self, zero_add]
      _ = _ := by
        rw [mul_add, sub_mul, sub_mul, mul_assoc Nx Q Ny, hNy, sub_self, add_zero, hx', neg_mul,
          sub_neg_eq_add, ← mul_assoc (Q * Mx) Q My, mul_assoc Q Mx Q, hMx]
  have hYX : Q * (My + Ny) * (Mx + Nx) =
      Ny * Mx + (Q * My) * (Q * Mx) := by
    calc
      _ = Q * (My + Ny) * (1 - Q) * (Mx + Nx) := by
        rw [mul_sub, mul_one, hy, sub_zero]
      _ = (Ny - Ny * Q) * (Mx + Nx) := by
        rw [mul_add Q, hNy, add_mul, mul_sub (Q * My) 1 Q, mul_sub Ny 1 Q,
          mul_one, mul_one, mul_assoc Q My Q, hMy, sub_self, zero_add]
      _ = _ := by
        rw [mul_add, sub_mul, sub_mul, mul_assoc Ny Q Nx, hNx, sub_self, add_zero, hy', neg_mul,
          sub_neg_eq_add, ← mul_assoc (Q * My) Q Mx, mul_assoc Q My Q, hMy]
  rw [mul_sub, ← mul_assoc Q (Mx + Nx) (My + Ny), hXY,
    ← mul_assoc Q (My + Ny) (Mx + Nx), hYX, operatorTrace_sub, operatorTrace_sub]
  simp only [operatorTrace_add]
  rw [operatorTrace_cycle (Q * Mx) (Q * My)]
  ring

private lemma realOperatorComp {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] :
    IsBoundedBilinearMap ℝ
      (fun p : (V →L[ℂ] W) × (U →L[ℂ] V) => p.1.comp p.2) := by
  have h := isBoundedBilinearMap_comp (𝕜 := ℂ) (E := U) (F := V) (G := W)
  exact ⟨h.add_left, fun r f g => h.smul_left (r : ℂ) f g,
    h.add_right, fun r f g => h.smul_right (r : ℂ) f g, h.bound⟩

private lemma operatorComp_partial {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A : ℝ × ℝ → V →L[ℂ] W) (B : ℝ × ℝ → U →L[ℂ] V)
    (x v : ℝ × ℝ) (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun k => (A k).comp (B k)) x v =
      (fderiv ℝ A x v).comp (B x) + (A x).comp (fderiv ℝ B x v) := by
  have h := (realOperatorComp (U := U) (V := V) (W := W)).hasFDerivAt (A x, B x)
  have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] U →L[ℂ] W => L v)
    ((h.comp x (hA.hasFDerivAt.prodMk hB.hasFDerivAt)).fderiv)
  simpa [Function.comp_def, IsBoundedBilinearMap.deriv_apply, add_comm] using he

private def operatorTraceL {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] : (W →L[ℂ] W) →L[ℝ] ℝ :=
  Complex.imCLM.comp
    (((LinearMap.trace ℂ W).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap.restrictScalars ℝ)

private lemma connectionDifference_smooth {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (v : ℝ × ℝ) :
    ContDiff ℝ 1 (wannierCompressionConnectionDifference A B v) := by
  have hDv := (hB.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiff_const (c := v))
  have hComp := (realOperatorComp (U := W) (V := E) (W := W)).contDiff.comp
    ((hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).prodMk hDv)
  exact operatorTraceL.contDiff.comp hComp

private lemma connectionDifference_curl {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (x : ℝ × ℝ) :
    berryConnectionCurl (wannierCompressionConnectionDifference A B (1, 0))
        (wannierCompressionConnectionDifference A B (0, 1)) x =
      (operatorTrace ((fderiv ℝ A x (1, 0)).comp (fderiv ℝ B x (0, 1)) -
        (fderiv ℝ A x (0, 1)).comp (fderiv ℝ B x (1, 0)))).im := by
  let D (v k : ℝ × ℝ) := fderiv ℝ B k v
  have hD (v : ℝ × ℝ) : DifferentiableAt ℝ (D v) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ B) x :=
      (hB.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt one_ne_zero
    exact hd.clm_apply (differentiableAt_const v)
  have hMixed (v w : ℝ × ℝ) : fderiv ℝ (D v) x w = fderiv ℝ (fderiv ℝ B) x w v := by
    have hd := (hB.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt
      (x := x) one_ne_zero
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] W →L[ℂ] E => L w)
      (((ContinuousLinearMap.apply ℝ (W →L[ℂ] E) v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)
  have hSame : fderiv ℝ (D (0, 1)) x (1, 0) = fderiv ℝ (D (1, 0)) x (0, 1) := by
    rw [hMixed, hMixed]
    exact (hB.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hA' := hA.differentiable (by norm_num) x
  have hP (v w : ℝ × ℝ) :
      fderiv ℝ (wannierCompressionConnectionDifference A B v) x w =
        operatorTraceL ((fderiv ℝ A x w).comp (D v x) +
          (A x).comp (fderiv ℝ (D v) x w)) := by
    have hComp := ((realOperatorComp (U := W) (V := E) (W := W)).hasFDerivAt
      (A x, D v x)).comp x (hA'.hasFDerivAt.prodMk (hD v).hasFDerivAt)
    change fderiv ℝ (fun k => operatorTraceL ((A k).comp (D v k))) x w = _
    have hd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L w)
      ((operatorTraceL.hasFDerivAt.comp x hComp).fderiv)
    simpa [Function.comp_def, IsBoundedBilinearMap.deriv_apply, add_comm] using hd
  rw [berryConnectionCurl, hP, hP, hSame, map_add, map_add, add_sub_add_right_eq_sub,
    ← map_sub] <;> rfl

/-- The ordinary operator trace curvature of the finite realization differs from
the intrinsic occupied trace curvature by an exact form. The hypotheses specify
the two smooth, inverse fiber maps on the two projector ranges. -/
theorem wannier_hilbert_curvature_transport {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (P : ℝ × ℝ → E →L[ℂ] E) (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ k, (B k).comp (A k) = P k)
    (hAP : ∀ k, (A k).comp (P k) = A k) (hPB : ∀ k, (P k).comp (B k) = B k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range) (x : ℝ × ℝ) :
    let Q (k : ℝ × ℝ) := (A k).comp (B k)
    let S := fderiv ℝ Q x (1, 0)
    let T := fderiv ℝ Q x (0, 1)
    wannierHilbertTraceCurvature P (1, 0) (0, 1) x -
      (LinearMap.trace ℂ W (Q x * (S * T - T * S)).toLinearMap).im =
      berryConnectionCurl (wannierCompressionConnectionDifference A B (1, 0))
        (wannierCompressionConnectionDifference A B (0, 1)) x := by
  intro Q S T
  let X : ℝ × ℝ := (1, 0)
  let Y : ℝ × ℝ := (0, 1)
  let DA := fderiv ℝ A x
  let DB := fderiv ℝ B x
  let DP := fderiv ℝ P x
  let M (v : ℝ × ℝ) := (DA v).comp (B x)
  let N (v : ℝ × ℝ) := (A x).comp (DB v)
  let R := Q x
  have hA' := hA.differentiable (by norm_num) x
  have hB' := hB.differentiable (by norm_num) x
  have hP' : DifferentiableAt ℝ P x := by
    rw [← funext hBA]
    have hp : DifferentiableAt ℝ
        (fun p : (W →L[ℂ] E) × (E →L[ℂ] W) => p.1 ∘L p.2) (B x, A x) :=
      (realOperatorComp (U := E) (V := W) (W := E)).differentiableAt (B x, A x)
    exact hp.comp x (hB'.prodMk hA')
  have hQ' : DifferentiableAt ℝ Q x := by
    have hq : DifferentiableAt ℝ
        (fun p : (E →L[ℂ] W) × (W →L[ℂ] E) => p.1 ∘L p.2) (A x, B x) :=
      (realOperatorComp (U := W) (V := E) (W := W)).differentiableAt (A x, B x)
    exact hq.comp x (hA'.prodMk hB')
  have hDQ (v : ℝ × ℝ) : fderiv ℝ Q x v = M v + N v :=
    operatorComp_partial A B x v hA' hB'
  have hQId (k : ℝ × ℝ) : (Q k).comp (Q k) = Q k := by
    change ((A k).comp (B k)).comp ((A k).comp (B k)) = _
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (B k),
      hBA k, ← ContinuousLinearMap.comp_assoc (A k), hAP k]
  have hPP : P x * P x = P x := by
    change (P x).comp (P x) = P x
    calc
      _ = ((B x).comp (A x)).comp (P x) :=
        congrArg (fun D : E →L[ℂ] E => D.comp (P x)) (hBA x).symm
      _ = (B x).comp (A x) := by rw [ContinuousLinearMap.comp_assoc, hAP x]
      _ = _ := hBA x
  have hRId : R * R = R := hQId x
  have hTang (v : ℝ × ℝ) : R * (M v + N v) * R = 0 := by
    have e := operatorComp_partial Q Q x v hQ' hQ'
    rw [funext hQId, hDQ] at e
    change M v + N v = (M v + N v) * R + R * (M v + N v) at e
    have e' := congrArg (fun C : W →L[ℂ] W => R * C * R) e
    have h1 : R * ((M v + N v) * R) * R = R * (M v + N v) * R := by
      simp only [mul_assoc, hRId]
    have h2 : R * (R * (M v + N v)) * R = R * (M v + N v) * R := by
      rw [← mul_assoc R R, hRId]
    rw [mul_add R ((M v + N v) * R) (R * (M v + N v)),
      add_mul (R * ((M v + N v) * R)) (R * (R * (M v + N v))) R, h1, h2] at e'
    exact add_right_cancel (e'.symm.trans (zero_add _).symm)
  have hM (v : ℝ × ℝ) : M v * R = M v := by
    change ((DA v).comp (B x)).comp ((A x).comp (B x)) = _
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (B x), hBA x, hPB x]
  have hN (v : ℝ × ℝ) : R * N v = N v := by
    change ((A x).comp (B x)).comp ((A x).comp (DB v)) = _
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (B x), hBA x,
      ← ContinuousLinearMap.comp_assoc (A x), hAP x]
  have hLeft (v : ℝ × ℝ) : (A x).comp (DP v) = (DA v).comp (1 - P x) := by
    have e := operatorComp_partial A P x v hA' hP'
    rw [funext hAP] at e
    rw [ContinuousLinearMap.comp_sub]
    change (A x).comp (DP v) = DA v - (DA v).comp (P x)
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact e.symm)
  have hRight (v : ℝ × ℝ) : (DP v).comp (B x) = (1 - P x).comp (DB v) := by
    have e := operatorComp_partial P B x v hP' hB'
    rw [funext hPB] at e
    rw [ContinuousLinearMap.sub_comp]
    change (DP v).comp (B x) = DB v - (P x).comp (DB v)
    exact eq_sub_iff_add_eq.mpr e.symm
  have hComplement : (1 - P x) * (1 - P x) = 1 - P x := by
    calc
      _ = 1 - P x - P x + P x * P x := by noncomm_ring
      _ = _ := by rw [hPP]; abel
  have hProducts (v w : ℝ × ℝ) :
      (A x).comp ((DP v * DP w).comp (B x)) =
        (DA v).comp (DB w) - M v * N w := by
    calc
      _ = ((A x).comp (DP v)).comp ((DP w).comp (B x)) := rfl
      _ = (DA v).comp (((1 - P x) * (1 - P x)).comp (DB w)) := by
        rw [hLeft, hRight] <;> rfl
      _ = _ := by
        rw [hComplement, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
        change (DA v).comp (DB w) - (DA v).comp ((P x).comp (DB w)) = _
        rw [← hBA x] <;> rfl
  letI := hFinite x
  have hPTrace : wannierOccupiedTrace (P x) (DP X * DP Y - DP Y * DP X) =
      operatorTrace ((DA X).comp (DB Y) - (DA Y).comp (DB X)) -
        operatorTrace (M X * N Y - M Y * N X) := by
    rw [wannier_occupied_trace_transport _ _ (A x) (B x) (hBA x) (hAP x) (hPB x)]
    change operatorTrace ((A x).comp ((DP X * DP Y - DP Y * DP X).comp (B x))) = _
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hProducts, hProducts]
    repeat rw [operatorTrace_sub]
    ring
  have hQTrace := projectorTraceBlock R (M X) (M Y) (N X) (N Y)
    (hM X) (hM Y) (hN X) (hN Y) (hTang X) (hTang Y)
  rw [operatorTrace_sub, operatorTrace_cycle (N X) (M Y),
    operatorTrace_cycle (N Y) (M X)] at hQTrace
  change (wannierOccupiedTrace (P x) (DP X * DP Y - DP Y * DP X)).im -
    (operatorTrace (R * (fderiv ℝ Q x X * fderiv ℝ Q x Y -
      fderiv ℝ Q x Y * fderiv ℝ Q x X))).im = _
  simp only [hDQ, hQTrace, hPTrace, operatorTrace_sub, Complex.sub_im,
    connectionDifference_curl A B hA hB x]
  ring

private lemma connectionDifference_periodic {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (v t : ℝ × ℝ) (hA : Function.Periodic A t) (hB : Function.Periodic B t) :
    Function.Periodic (wannierCompressionConnectionDifference A B v) t := by
  intro x
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := B) (x := x) t
  rw [funext hB] at hd
  simp only [wannierCompressionConnectionDifference, hA x, ← hd]

private lemma matrix_curvature_operator_trace {W ι : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ W)
    (Q : ℝ × ℝ → W →L[ℂ] W) (hQ : Differentiable ℝ Q) (x v w : ℝ × ℝ) :
    wannierProjectorTraceCurvature (fun k => LinearMap.toMatrixOrthonormal b (Q k).toLinearMap)
        v w x =
      (operatorTrace (Q x * (fderiv ℝ Q x v * fderiv ℝ Q x w -
        fderiv ℝ Q x w * fderiv ℝ Q x v))).im := by
  let m (D : W →L[ℂ] W) := LinearMap.toMatrixOrthonormal b D.toLinearMap
  have hm (u : ℝ × ℝ) :
      wannierProjectorDerivative (fun k => m (Q k)) x u = m (fderiv ℝ Q x u) := by
    ext i j
    let L : (W →L[ℂ] W) →L[ℝ] ℂ :=
      ((innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ W (b j))).restrictScalars ℝ
    have he (D : W →L[ℂ] W) : m D i j = L D :=
      LinearMap.toMatrixOrthonormal_apply_apply b D.toLinearMap i j
    change fderiv ℝ (fun k => m (Q k) i j) x u = m (fderiv ℝ Q x u) i j
    simp only [he]
    have h := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℂ => f u)
      ((L.hasFDerivAt.comp x (hQ x).hasFDerivAt).fderiv)
    exact h
  change wannierProjectorTraceCurvature (fun k => m (Q k)) v w x = _
  rw [wannierProjectorTraceCurvature, hm, hm]
  let V := fderiv ℝ Q x v
  let U := fderiv ℝ Q x w
  change (Matrix.trace (m (Q x) * (m V * m U - m U * m V))).im =
    (operatorTrace (Q x * (V * U - U * V))).im
  have hTrace : operatorTrace (Q x * (V * U - U * V)) =
      Matrix.trace (m (Q x * (V * U - U * V))) :=
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis _
  have hMat : m (Q x * (V * U - U * V)) =
      m (Q x) * (m V * m U - m U * m V) := by
    change LinearMap.toMatrixOrthonormal b
      ((Q x).toLinearMap * (V.toLinearMap * U.toLinearMap - U.toLinearMap * V.toLinearMap)) = _
    rw [map_mul, map_sub, map_mul, map_mul] <;> rfl
  rw [hTrace, hMat]

/-- On the unit two-torus, a smooth finite realization by periodic fiber
maps preserves the full numerical curvature flux. This applies to a face
of a periodic three-dimensional projector. -/
theorem wannier_hilbert_periodic_flux_transport {E W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ W)
    (P : ℝ × ℝ → E →L[ℂ] E) (A : ℝ × ℝ → E →L[ℂ] W) (B : ℝ × ℝ → W →L[ℂ] E)
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B)
    (hBA : ∀ k, (B k).comp (A k) = P k)
    (hAP : ∀ k, (A k).comp (P k) = A k) (hPB : ∀ k, (P k).comp (B k) = B k)
    (hFinite : ∀ k, FiniteDimensional ℂ (P k).toLinearMap.range)
    (hAx : Function.Periodic A (1, 0)) (hAy : Function.Periodic A (0, 1))
    (hBx : Function.Periodic B (1, 0)) (hBy : Function.Periodic B (0, 1)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierHilbertTraceCurvature P (1, 0) (0, 1) k) =
      ∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
        wannierProjectorTraceCurvature
          (fun p => LinearMap.toMatrixOrthonormal b ((A p).comp (B p)).toLinearMap)
          (1, 0) (0, 1) k := by
  let Q (k : ℝ × ℝ) := (A k).comp (B k)
  let I := Icc ((0, 0) : ℝ × ℝ) (1, 1)
  let U := wannierHilbertTraceCurvature P (1, 0) (0, 1)
  let V (k : ℝ × ℝ) := (operatorTrace (Q k *
    (fderiv ℝ Q k (1, 0) * fderiv ℝ Q k (0, 1) -
      fderiv ℝ Q k (0, 1) * fderiv ℝ Q k (1, 0)))).im
  let Ax := wannierCompressionConnectionDifference A B (1, 0)
  let Ay := wannierCompressionConnectionDifference A B (0, 1)
  have hQ : ContDiff ℝ 2 Q :=
    (realOperatorComp (U := W) (V := E) (W := W)).contDiff.comp (hA.prodMk hB)
  have hEq : U = fun k => V k + berryConnectionCurl Ax Ay k := by
    funext k
    have h := wannier_hilbert_curvature_transport P A B hA hB hBA hAP hPB hFinite k
    change U k - V k = berryConnectionCurl Ax Ay k at h
    linarith only [h]
  have hAx' := connectionDifference_smooth A B hA hB (1, 0)
  have hAy' := connectionDifference_smooth A B hA hB (0, 1)
  have hFlux : (∫ k in I, berryConnectionCurl Ax Ay k) = 0 := by
    apply berry_connection_periodic_flux_zero _ _ _ _ ⟨zero_le_one, zero_le_one⟩
      hAx' hAy'
    · intro y
      have h := connectionDifference_periodic A B (0, 1) (1, 0) hAx hBx (0, y)
      simpa [Ay] using h.symm
    · intro x
      have h := connectionDifference_periodic A B (1, 0) (0, 1) hAy hBy (x, 0)
      simpa [Ax] using h.symm
  have hV : IntegrableOn V I := by
    have hD (v : ℝ × ℝ) : Continuous (fun k => fderiv ℝ Q k v) :=
      (ContinuousLinearMap.apply ℝ (W →L[ℂ] W) v).continuous.comp
        ((hQ.fderiv_right (m := 1) (by norm_num)).continuous)
    have hInner : Continuous V := operatorTraceL.continuous.comp
      (hQ.continuous.mul (((hD (1, 0)).mul (hD (0, 1))).sub ((hD (0, 1)).mul (hD (1, 0)))))
    exact hInner.continuousOn.integrableOn_compact isCompact_Icc
  have hCurl : IntegrableOn (berryConnectionCurl Ax Ay) I := by
    have hPartial (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (v : ℝ × ℝ) :
        Continuous (fun k => fderiv ℝ f k v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((hf.fderiv_right (m := 0) (by norm_num)).continuous)
    exact ((hPartial Ay hAy' (1, 0)).sub (hPartial Ax hAx' (0, 1))).continuousOn.integrableOn_compact
      isCompact_Icc
  change (∫ k in I, U k) = _
  rw [hEq, integral_add hV hCurl, hFlux, add_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k =>
    (matrix_curvature_operator_trace b Q (hQ.differentiable (by norm_num)) k (1, 0) (0, 1)).symm)

end

end Coelestis.SolidElectronic
