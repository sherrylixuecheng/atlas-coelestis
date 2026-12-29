import Coelestis.SolidElectronic.WannierContinuousChernObstruction
import Coelestis.SolidElectronic.WannierTimeReversalFlux

/-!
# BS-15 · Trace curvature of a composite Bloch frame

The columns of a rectangular matrix U form an orthonormal frame for the
occupied projector P = U Uᴴ. Differentiated orthonormality gives
Uᴴ ∂U + (∂U)ᴴ U = 0. The trace of P times the commutator of its
derivatives then equals the trace of the antisymmetrized product of
the frame derivatives, because the frame-connection commutator has
zero trace. For a C² frame on a two-dimensional momentum cell this
is the curl of the trace Berry connection. A frame matching on
opposite edges therefore forces zero integrated projector curvature.

The orbital and occupied dimensions are finite and arbitrary. Constructing
a frame from zero Chern numbers and deriving exponential localization
from a continuum Hamiltonian are separate steps.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace Coelestis.SolidElectronic

/-- The trace of the projector derivative commutator is the antisymmetric
trace of the frame derivatives. -/
theorem wannier_composite_projector_trace {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (U V W : Matrix n r ℂ) (hIso : Uᴴ * U = 1)
    (hV : Vᴴ * U + Uᴴ * V = 0) (hW : Wᴴ * U + Uᴴ * W = 0) :
    Matrix.trace ((U * Uᴴ) *
      ((V * Uᴴ + U * Vᴴ) * (W * Uᴴ + U * Wᴴ) -
        (W * Uᴴ + U * Wᴴ) * (V * Uᴴ + U * Vᴴ))) =
      Matrix.trace (Vᴴ * W - Wᴴ * V) := by
  let D (T : Matrix n r ℂ) := T * Uᴴ + U * Tᴴ
  have hLeft (T : Matrix n r ℂ) : Uᴴ * D T = Tᴴ + (Uᴴ * T) * Uᴴ := by
    dsimp [D]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIso, Matrix.one_mul, add_comm]
  have hRight (T : Matrix n r ℂ) (hT : Tᴴ * U + Uᴴ * T = 0) :
      D T * U = T - U * (Uᴴ * T) := by
    have hh : Tᴴ * U = -(Uᴴ * T) := eq_neg_of_add_eq_zero_left hT
    dsimp [D]
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hIso, Matrix.mul_one, hh,
      Matrix.mul_neg, sub_eq_add_neg]
  have hPair (S T : Matrix n r ℂ)
      (hS : Sᴴ * U + Uᴴ * S = 0) (hT : Tᴴ * U + Uᴴ * T = 0) :
      (Uᴴ * (D S * D T)) * U = Sᴴ * T + (Uᴴ * S) * (Uᴴ * T) := by
    have hKill : (Sᴴ + (Uᴴ * S) * Uᴴ) * U = 0 := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hIso, Matrix.mul_one, hS]
    calc
      _ = (Uᴴ * D S) * (D T * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hLeft, hRight T hT, Matrix.mul_sub, ← Matrix.mul_assoc _ U, hKill, Matrix.zero_mul,
          sub_zero, Matrix.add_mul, Matrix.mul_assoc]
  change Matrix.trace ((U * Uᴴ) * (D V * D W - D W * D V)) = _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm U, Matrix.mul_sub, Matrix.sub_mul,
    hPair V W hV hW, hPair W V hW hV, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_mul_comm (Uᴴ * V) (Uᴴ * W)]
  ring

local notation "P₂" => ℝ × ℝ

private noncomputable def framePartial {n r : Type*} (U : P₂ → Matrix n r ℂ)
    (k v : P₂) : Matrix n r ℂ := Matrix.of fun i j => fderiv ℝ (fun q => U q i j) k v

private theorem wannier_directional_mul (f g : P₂ → ℂ) (k v : P₂)
    (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    fderiv ℝ (fun q => f q * g q) k v =
      fderiv ℝ f k v * g k + f k * fderiv ℝ g k v := by
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem wannier_directional_conj (f : P₂ → ℂ) (k v : P₂)
    (hf : DifferentiableAt ℝ f k) :
    fderiv ℝ (fun q => conj (f q)) k v = conj (fderiv ℝ f k v) :=
  congrArg (fun A : P₂ →L[ℝ] ℂ => A v)
    ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp k hf.hasFDerivAt).fderiv)

private theorem wannier_frame_derivative_mul {n r s : Type*} [Fintype r]
    (A : P₂ → Matrix n r ℂ) (B : P₂ → Matrix r s ℂ) (k v : P₂)
    (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q => B q i j) k) :
    framePartial (fun q => A q * B q) k v =
      framePartial A k v * B k + A k * framePartial B k v := by
  ext i j
  change fderiv ℝ (fun q => ∑ m, A q i m * B q m j) k v =
    (∑ m, fderiv ℝ (fun q => A q i m) k v * B k m j) +
      ∑ m, A k i m * fderiv ℝ (fun q => B q m j) k v
  let f (m : r) (q : P₂) := A q i m * B q m j
  have hf : ∀ m ∈ (Finset.univ : Finset r), DifferentiableAt ℝ (f m) k :=
    fun m _ => (hA i m).mul (hB m j)
  change fderiv ℝ (fun q => ∑ m, f m q) k v = _
  rw [fderiv_fun_sum hf, sum_apply]
  unfold f
  simp_rw [wannier_directional_mul _ _ k v (hA i _) (hB _ j), Finset.sum_add_distrib]

private theorem wannier_frame_derivative_adjoint {n r : Type*} (A : P₂ → Matrix n r ℂ)
    (k v : P₂) (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k) :
    framePartial (fun q => (A q)ᴴ) k v = (framePartial A k v)ᴴ := by
  ext i j
  exact wannier_directional_conj (fun q => A q j i) k v (hA j i)

private theorem wannier_frame_adjoint_differentiable {n r : Type*} (A : P₂ → Matrix n r ℂ)
    (k : P₂) (hA : ∀ i j, DifferentiableAt ℝ (fun q => A q i j) k) :
    ∀ i j, DifferentiableAt ℝ (fun q => (A q)ᴴ i j) k := by
  intro i j
  exact Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp k (hA j i)

private theorem wannier_scalar_mixed (f : P₂ → ℂ) (hf : ContDiff ℝ 2 f) (k v w : P₂) :
    fderiv ℝ (fun q => fderiv ℝ f q v) k w =
      fderiv ℝ (fun q => fderiv ℝ f q w) k v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) k :=
    (hf.fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt (by norm_num)
  have h (c d : P₂) :
      fderiv ℝ (fun q => fderiv ℝ f q d) k c = fderiv ℝ (fderiv ℝ f) k c d :=
    congrArg (fun A : P₂ →L[ℝ] ℂ => A c)
      (((ContinuousLinearMap.apply ℝ ℂ d).hasFDerivAt.comp k hd.hasFDerivAt).fderiv)
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

private theorem wannier_connection_derivative {s : Type*} [Fintype s]
    (f : s → P₂ → ℂ) (hf : ∀ j, ContDiff ℝ 2 (f j)) (k v w : P₂) :
    fderiv ℝ (berrySectionConnection f v) k w =
      (∑ j, (conj (fderiv ℝ (f j) k w) * fderiv ℝ (f j) k v +
        conj (f j k) * fderiv ℝ (fun q => fderiv ℝ (f j) q v) k w)).im := by
  let G (j : s) (q : P₂) := conj (f j q) * fderiv ℝ (f j) q v
  have hd (j : s) : DifferentiableAt ℝ (f j) k :=
    (hf j).differentiable (by norm_num) k
  have hc (j : s) : DifferentiableAt ℝ (fun q => conj (f j q)) k :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp k (hd j)
  have hdv (j : s) : DifferentiableAt ℝ (fun q => fderiv ℝ (f j) q v) k :=
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp k
      (((hf j).fderiv_right (m := 1) (by norm_num)).contDiffAt.differentiableAt (by norm_num))
  have hG (j : s) : DifferentiableAt ℝ (G j) k := (hc j).mul (hdv j)
  have hSum : DifferentiableAt ℝ (fun q => ∑ j, G j q) k :=
    (HasFDerivAt.fun_sum (fun j _ => (hG j).hasFDerivAt)).differentiableAt
  have hI := congrArg (fun A : P₂ →L[ℝ] ℝ => A w)
    ((Complex.imCLM.hasFDerivAt.comp k hSum.hasFDerivAt).fderiv)
  change fderiv ℝ (berrySectionConnection f v) k w =
    (fderiv ℝ (fun q => ∑ j, G j q) k w).im at hI
  rw [hI, fderiv_fun_sum (fun j _ => hG j), sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold G
  rw [wannier_directional_mul _ _ k w (hc j) (hdv j), wannier_directional_conj _ k w (hd j)]

/-- The projector trace curvature equals the curl of the trace Berry
connection formed by summing the occupied columns. -/
theorem wannier_composite_projector_curvature_eq_curl {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1) (k : ℝ × ℝ) :
    wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) k =
      berryConnectionCurl
        (berrySectionConnection (fun p : n × r => fun q => U q p.1 p.2) (1, 0))
        (berrySectionConnection (fun p : n × r => fun q => U q p.1 p.2) (0, 1)) k := by
  let v : P₂ := (1, 0)
  let w : P₂ := (0, 1)
  let V := framePartial U k v
  let W := framePartial U k w
  let P (q : P₂) := U q * (U q)ᴴ
  have hD (i j) : DifferentiableAt ℝ (fun q => U q i j) k :=
    (hSmooth i j).differentiable (by norm_num) k
  have hAdj := wannier_frame_adjoint_differentiable U k hD
  have hDP (z : P₂) : wannierProjectorDerivative P k z =
      framePartial U k z * (U k)ᴴ + U k * (framePartial U k z)ᴴ := by
    change framePartial P k z = _
    unfold P
    rw [wannier_frame_derivative_mul _ _ k z hD hAdj, wannier_frame_derivative_adjoint U k z hD]
  have hT (z : P₂) :
      (framePartial U k z)ᴴ * U k + (U k)ᴴ * framePartial U k z = 0 := by
    rw [← wannier_frame_derivative_adjoint U k z hD,
      ← wannier_frame_derivative_mul _ _ k z hAdj hD, show (fun q => (U q)ᴴ * U q) = fun _ => 1 from
        funext hIso]
    ext i j
    simp [framePartial]
  have hTrace : Matrix.trace (Vᴴ * W - Wᴴ * V) =
      ∑ p : n × r, (conj (V p.1 p.2) * W p.1 p.2 - conj (W p.1 p.2) * V p.1 p.2) := by
    calc
      _ = ∑ j : r, ∑ i : n, (conj (V i j) * W i j - conj (W i j) * V i j) := by
        simp [Matrix.trace, Matrix.mul_apply, Finset.sum_sub_distrib]
      _ = ∑ i : n, ∑ j : r, (conj (V i j) * W i j - conj (W i j) * V i j) :=
        Finset.sum_comm
      _ = _ := by rw [← Finset.univ_product_univ, Finset.sum_product]
  let f (p : n × r) (q : P₂) := U q p.1 p.2
  have hf (p : n × r) : ContDiff ℝ 2 (f p) := hSmooth p.1 p.2
  change wannierProjectorTraceCurvature P v w k =
    berryConnectionCurl (berrySectionConnection f v) (berrySectionConnection f w) k
  rw [wannierProjectorTraceCurvature, hDP v, hDP w]
  change (Matrix.trace (U k * (U k)ᴴ *
    ((V * (U k)ᴴ + U k * Vᴴ) * (W * (U k)ᴴ + U k * Wᴴ) -
      (W * (U k)ᴴ + U k * Wᴴ) * (V * (U k)ᴴ + U k * Vᴴ)))).im = _
  rw [wannier_composite_projector_trace _ _ _ (hIso k) (hT v) (hT w), hTrace,
    berryConnectionCurl, wannier_connection_derivative f hf k w v,
    wannier_connection_derivative f hf k v w, ← Complex.sub_im, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [wannier_scalar_mixed (f p) (hf p) k w v]
  dsimp only [f, V, W, framePartial, Matrix.of_apply]
  ring

/-- A smooth composite frame matching on opposite edges forces zero
continuum projector curvature flux through the momentum cell. -/
theorem wannier_composite_periodic_projector_flux_zero {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] (U : ℝ × ℝ → Matrix n r ℂ)
    (a b : ℝ × ℝ) (hab : a ≤ b)
    (hSmooth : ∀ i j, ContDiff ℝ 2 (fun k => U k i j))
    (hIso : ∀ k, (U k)ᴴ * U k = 1)
    (hEdgesX : ∀ y, U (a.1, y) = U (b.1, y))
    (hEdgesY : ∀ x, U (x, a.2) = U (x, b.2)) :
    IntegrableOn (wannierProjectorTraceCurvature
      (fun q => U q * (U q)ᴴ) (1, 0) (0, 1)) (Icc a b) ∧
      (∫ k in Icc a b,
        wannierProjectorTraceCurvature (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) k) = 0 := by
  let f (p : n × r) (k : P₂) := U k p.1 p.2
  have hf (p : n × r) : ContDiff ℝ 2 (f p) := hSmooth p.1 p.2
  have hConn (v : P₂) : ContDiff ℝ 1 (berrySectionConnection f v) := by
    unfold berrySectionConnection
    apply Complex.imCLM.contDiff.comp
    apply ContDiff.sum
    intro p _
    have hd := (hf p).fderiv_right (m := 1) (by norm_num)
    exact (Complex.conjCLE.contDiff.comp ((hf p).of_le (by norm_num))).mul
      (hd.clm_apply contDiff_const)
  have hDeriv (v w : P₂) :
      Continuous (fun k => fderiv ℝ (berrySectionConnection f v) k w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
      ((hConn v).fderiv_right (m := 0) (by norm_num)).continuous
  have hCurl : Continuous (berryConnectionCurl
      (berrySectionConnection f (1, 0)) (berrySectionConnection f (0, 1))) :=
    (hDeriv (0, 1) (1, 0)).sub (hDeriv (1, 0) (0, 1))
  have hEq : wannierProjectorTraceCurvature
      (fun q => U q * (U q)ᴴ) (1, 0) (0, 1) =
      berryConnectionCurl (berrySectionConnection f (1, 0)) (berrySectionConnection f (0, 1)) :=
    funext (wannier_composite_projector_curvature_eq_curl U hSmooth hIso)
  rw [hEq]
  exact ⟨hCurl.continuousOn.integrableOn_compact isCompact_Icc,
    berry_periodic_section_curvature_zero f a b hab hf
      (fun p y => congrFun (congrFun (hEdgesX y) p.1) p.2)
      (fun p x => congrFun (congrFun (hEdgesY x) p.1) p.2)⟩

end Coelestis.SolidElectronic
