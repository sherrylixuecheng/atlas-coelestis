import Coelestis.Response.ClosedShellTDHFHarmonicResponse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # RS-09 · Retarded response of finite closed-shell TDHF

Use the canonical real closed-shell tangent blocks with strictly
positive-definite sum and difference. For a continuous scalar drive,
the zero-initial solution is unique and is reconstructed from the actual
Casida sine and cosine convolutions. The signed integrals extend the IVP to
all real times. At forward times the solution only depends on the drive from
time zero through the evaluation time. A real symmetric one-body potential
with the same envelope gives the corresponding Hermitian commutator force.
The result concerns the finite linearized tangent equation. -/

set_option autoImplicit false

open Matrix MeasureTheory
open scoped MatrixOrder

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The zero-initial linearized occupied–virtual IVP for an envelope. -/
def IsClosedShellTDHFEnvelopeResponse
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ) (x y : ℝ → v × o → ℝ) : Prop :=
  let A := closedShellTDHFBlockA ε g
  let B := closedShellTDHFBlockB g
  x 0 = 0 ∧ y 0 = 0 ∧ ∀ (t : ℝ) (i : v × o),
    HasDerivAt (fun u => x u i) (((A - B) *ᵥ y t) i) t ∧
    HasDerivAt (fun u => y u i) (-((A + B) *ᵥ x t) i + a t * voBlock V i) t

/-- The Hermitian drive has entries given by the real matrix −a(t)V. -/
noncomputable def closedShellTDHFEnvelopePerturbation
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ) (t : ℝ) :
    Matrix (o ⊕ v) (o ⊕ v) ℂ :=
  Matrix.of fun p q => (-(a t * V p q) : ℝ)

/-- The actual occupied–virtual drive in the time derivative is imaginary. -/
theorem closedShellTDHF_envelope_force_vo
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ) (t : ℝ) (hV : V.IsSymm) :
    let W := closedShellTDHFEnvelopePerturbation V a t
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    W.IsHermitian ∧ ∀ p i, ((-Complex.I) • (W * P - P * W)) (Sum.inr p) (Sum.inl i) =
      Complex.mk 0 (a t * voBlock V (p, i)) := by
  dsimp only
  let W := closedShellTDHFEnvelopePerturbation V a t
  let P : Matrix (o ⊕ v) (o ⊕ v) ℂ := fromBlocks 1 0 0 0
  change W.IsHermitian ∧ ∀ p i, ((-Complex.I) • (W * P - P * W)) (Sum.inr p) (Sum.inl i) =
    Complex.mk 0 (a t * voBlock V (p, i))
  constructor
  · ext p q
    simp only [W, closedShellTDHFEnvelopePerturbation, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, hV.apply p q]
  · intro p i
    have hWP : (W * P) (Sum.inr p) (Sum.inl i) = W (Sum.inr p) (Sum.inl i) := by
      simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hPW : (P * W) (Sum.inr p) (Sum.inl i) = 0 := by
      simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hWP, hPW, sub_zero]
    change (-Complex.I) * ((-(a t * V (Sum.inr p) (Sum.inl i)) : ℝ) : ℂ) = _
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, voBlock] <;> ring

private noncomputable def modePosition (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.sin (ν * (t - s)) / ν * f s

private noncomputable def modeMomentum (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.cos (ν * (t - s)) * f s

private theorem mode_hasDerivAt (ν : ℝ) (hν : ν ≠ 0)
    (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (modePosition ν f) (modeMomentum ν f t) t ∧
      HasDerivAt (modeMomentum ν f) (f t - ν ^ 2 * modePosition ν f t) t := by
  let F (u : ℝ) := ∫ s in (0 : ℝ)..u, Real.cos (ν * s) * f s
  let G (u : ℝ) := ∫ s in (0 : ℝ)..u, Real.sin (ν * s) * f s
  have hFc : Continuous fun s => Real.cos (ν * s) * f s := by fun_prop
  have hGc : Continuous fun s => Real.sin (ν * s) * f s := by fun_prop
  have hF : HasDerivAt F (Real.cos (ν * t) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable 0 t)
      hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
  have hG : HasDerivAt G (Real.sin (ν * t) * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 t)
      hGc.aestronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt
  have hPosition (u : ℝ) : modePosition ν f u =
      Real.sin (ν * u) / ν * F u - Real.cos (ν * u) / ν * G u := by
    let a := Real.sin (ν * u) / ν
    let b := Real.cos (ν * u) / ν
    calc
      modePosition ν f u = ∫ s in (0 : ℝ)..u,
          a * (Real.cos (ν * s) * f s) - b * (Real.sin (ν * s) * f s) := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only [a, b]
        rw [mul_sub, Real.sin_sub]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_sub ((hFc.const_mul a).intervalIntegrable 0 u)
          ((hGc.const_mul b).intervalIntegrable 0 u), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hMomentum (u : ℝ) : modeMomentum ν f u =
      Real.cos (ν * u) * F u + Real.sin (ν * u) * G u := by
    let a := Real.cos (ν * u)
    let b := Real.sin (ν * u)
    calc
      modeMomentum ν f u = ∫ s in (0 : ℝ)..u,
          a * (Real.cos (ν * s) * f s) + b * (Real.sin (ν * s) * f s) := by
        apply intervalIntegral.integral_congr
        intro s _
        dsimp only [a, b]
        rw [mul_sub, Real.cos_sub]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hFc.const_mul a).intervalIntegrable 0 u)
          ((hGc.const_mul b).intervalIntegrable 0 u), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
  have hLin : HasDerivAt (fun u => ν * u) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  have hSin := (Real.hasDerivAt_sin (ν * t)).comp t hLin
  have hCos := (Real.hasDerivAt_cos (ν * t)).comp t hLin
  have hSin' : HasDerivAt (fun u => Real.sin (ν * u)) (Real.cos (ν * t) * ν) t := hSin
  have hCos' : HasDerivAt (fun u => Real.cos (ν * u)) (-Real.sin (ν * t) * ν) t := hCos
  constructor
  · rw [show modePosition ν f = _ from funext hPosition, hMomentum]
    convert ((hSin'.div_const ν).mul hF).sub ((hCos'.div_const ν).mul hG) using 1
    field_simp
    ring
  · rw [show modeMomentum ν f = _ from funext hMomentum, hPosition]
    convert (hCos'.mul hF).add (hSin'.mul hG) using 1
    have hTrig := Real.sin_sq_add_cos_sq (ν * t)
    field_simp
    first | linear_combination (ν * f t) * hTrig | linear_combination (-ν * f t) * hTrig |
      linear_combination (f t) * hTrig | linear_combination (-f t) * hTrig

private theorem mode_difference_eq_zero (ν : ℝ) (hν : 0 < ν)
    (q p : ℝ → ℝ) (hq0 : q 0 = 0) (hp0 : p 0 = 0)
    (h : ∀ t, HasDerivAt q (p t) t ∧ HasDerivAt p (-(ν ^ 2 * q t)) t) :
    q = 0 ∧ p = 0 := by
  let E (t : ℝ) := ν ^ 2 * (q t) ^ 2 + (p t) ^ 2
  have hDeriv (t : ℝ) : HasDerivAt E 0 t := by
    have hE := (((h t).1.pow 2).const_mul (ν ^ 2)).add ((h t).2.pow 2)
    exact hE.congr_deriv (by ring)
  have hEnergy (t : ℝ) : ν ^ 2 * (q t) ^ 2 + (p t) ^ 2 = 0 := by
    have hEq := is_const_of_deriv_eq_zero (fun t => (hDeriv t).differentiableAt)
      (fun t => (hDeriv t).deriv) t 0
    simpa [E, hq0, hp0] using hEq
  constructor
  · funext t
    change q t = 0
    by_contra hn
    have hp := mul_pos (pow_pos hν 2) (sq_pos_of_ne_zero hn)
    linarith [hEnergy t, sq_nonneg (p t)]
  · funext t
    change p t = 0
    by_contra hn
    have hp := sq_pos_of_ne_zero hn
    linarith [hEnergy t, mul_nonneg (sq_nonneg ν) (sq_nonneg (q t))]

private theorem mulVec_hasDerivAt {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (u : ℝ → n → ℝ) (u' : n → ℝ) (t : ℝ)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (u' i) t) (j : m) :
    HasDerivAt (fun s => (M *ᵥ u s) j) ((M *ᵥ u') j) t := by
  simpa only [Matrix.mulVec, dotProduct] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hu i).const_mul (M j i))

set_option maxRecDepth 1024 in
set_option maxHeartbeats 600000 in
/-- The Casida convolution reconstructs the unique zero-initial solution
and depends only on the history of the drive at forward times. -/
theorem closedShellTDHF_retarded_response
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hS : (closedShellTDHFBlockA ε g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA ε g + closedShellTDHFBlockB g).PosDef) :
    let A := closedShellTDHFBlockA ε g
    let B := closedShellTDHFBlockB g
    let J := CFC.sqrt (A - B)
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
    let x (e : ℝ → ℝ) (t : ℝ) := J *ᵥ (U *ᵥ (fun i =>
      ∫ s in (0 : ℝ)..t, Real.sin (ν i * (t - s)) / ν i * (e s * d i)))
    let y (e : ℝ → ℝ) (t : ℝ) := J⁻¹ *ᵥ (U *ᵥ (fun i =>
      ∫ s in (0 : ℝ)..t, Real.cos (ν i * (t - s)) * (e s * d i)))
    IsClosedShellTDHFEnvelopeResponse ε g V a (x a) (y a) ∧
      (∀ x' y', IsClosedShellTDHFEnvelopeResponse ε g V a x' y' →
        x' = x a ∧ y' = y a) ∧
      ∀ (a' : ℝ → ℝ) (t : ℝ), 0 ≤ t → Set.EqOn a a' (Set.Icc 0 t) →
        x a t = x a' t ∧ y a t = y a' t := by
  dsimp only
  simp_rw [Matrix.mulVec_mulVec]
  let A := closedShellTDHFBlockA ε g
  let B := closedShellTDHFBlockB g
  let S := A - B
  let P := A + B
  let J := CFC.sqrt S
  let C := QM.ManyBody.casidaMatrix A B
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
  let D := diagonal hC.eigenvalues
  let ν (i : v × o) := Real.sqrt (hC.eigenvalues i)
  let L := J * U
  let M := J⁻¹ * U
  let Li := Uᵀ * J⁻¹
  let Mi := Uᵀ * J
  let b := voBlock V
  let d := Mi *ᵥ b
  let q (e : ℝ → ℝ) (t : ℝ) (i : v × o) := modePosition (ν i) (fun s => e s * d i) t
  let p (e : ℝ → ℝ) (t : ℝ) (i : v × o) := modeMomentum (ν i) (fun s => e s * d i) t
  let x (e : ℝ → ℝ) (t : ℝ) := L *ᵥ q e t
  let y (e : ℝ → ℝ) (t : ℝ) := M *ᵥ p e t
  change IsClosedShellTDHFEnvelopeResponse ε g V a (x a) (y a) ∧
    (∀ x' y', IsClosedShellTDHFEnvelopeResponse ε g V a x' y' →
      x' = x a ∧ y' = y a) ∧
    ∀ (a' : ℝ → ℝ) (t : ℝ), 0 ≤ t → Set.EqOn a a' (Set.Icc 0 t) →
      x a t = x a' t ∧ y a t = y a' t
  have hν (i : v × o) : 0 < ν i :=
    Real.sqrt_pos.2 ((QM.ManyBody.casidaMatrix_posDef hP hS).eigenvalues_pos i)
  have hν2 (i : v × o) : ν i ^ 2 = hC.eigenvalues i :=
    Real.sq_sqrt ((QM.ManyBody.casidaMatrix_posDef hP hS).eigenvalues_pos i).le
  have hJ2 : J * J = S :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hSunit : IsUnit S := hS.isUnit
  have hJunit : IsUnit J := isUnit_of_mul_isUnit_left (hJ2.symm ▸ hSunit)
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJunit
  have hJJi : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJdet
  have hJiJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJdet
  have hUTU : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hSpectral : C = U * D * Uᵀ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def, id_eq] using hC.spectral_theorem
  have hCU : C * U = U * D := by rw [hSpectral, Matrix.mul_assoc, hUTU, Matrix.mul_one]
  have hLLi : L * Li = 1 := by
    change (J * U) * (Uᵀ * J⁻¹) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc J U Uᵀ, hUUT, Matrix.mul_one, hJJi]
  have hMMi : M * Mi = 1 := by
    change (J⁻¹ * U) * (Uᵀ * J) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc J⁻¹ U Uᵀ, hUUT, Matrix.mul_one, hJiJ]
  have hMiM : Mi * M = 1 := by
    change (Uᵀ * J) * (J⁻¹ * U) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc J J⁻¹ U, hJJi, Matrix.one_mul, hUTU]
  have hSM : S * M = L := by
    change S * (J⁻¹ * U) = J * U
    rw [← Matrix.mul_assoc, ← hJ2, Matrix.mul_assoc J J J⁻¹, hJJi, Matrix.mul_one]
  have hPL : P * L = M * D := by
    calc
      P * L = J⁻¹ * (C * U) := by
        change P * (J * U) = J⁻¹ * ((J * P * J) * U)
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc J⁻¹ J _, hJiJ, Matrix.one_mul]
      _ = M * D := by rw [hCU, ← Matrix.mul_assoc]
  have hLiS : Li * S = Mi := by
    change (Uᵀ * J⁻¹) * S = Uᵀ * J
    rw [Matrix.mul_assoc, ← hJ2, ← Matrix.mul_assoc J⁻¹ J J, hJiJ, Matrix.one_mul]
  have hMiP : Mi * P = D * Li := by
    calc
      Mi * P = (Mi * (P * L)) * Li := by
        rw [Matrix.mul_assoc Mi (P * L) Li, Matrix.mul_assoc P L Li, hLLi, Matrix.mul_one]
      _ = D * Li := by rw [hPL, ← Matrix.mul_assoc Mi M D, hMiM, Matrix.one_mul]
  have hMD : M *ᵥ d = b := by
    change M *ᵥ (Mi *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, hMMi, Matrix.one_mulVec]
  have hModal (t : ℝ) (i : v × o) :
      HasDerivAt (fun u => q a u i) (p a t i) t ∧
      HasDerivAt (fun u => p a u i) (a t * d i - (D *ᵥ q a t) i) t := by
    have hOde := mode_hasDerivAt (ν i) (hν i).ne' (fun u => a u * d i) (ha.mul_const _) t
    simpa only [q, p, hν2, D, Matrix.mulVec_diagonal, Pi.mul_apply] using hOde
  have hSolution : IsClosedShellTDHFEnvelopeResponse ε g V a (x a) (y a) := by
    change x a 0 = 0 ∧ y a 0 = 0 ∧ ∀ t i,
      HasDerivAt (fun u => x a u i) ((S *ᵥ y a t) i) t ∧
      HasDerivAt (fun u => y a u i) (-(P *ᵥ x a t) i + a t * b i) t
    refine ⟨?_, ?_, ?_⟩
    · have hq : q a 0 = 0 := funext fun i => by simp [q, modePosition]
      simp [x, hq]
    · have hp : p a 0 = 0 := funext fun i => by simp [p, modeMomentum]
      simp [y, hp]
    · intro t i
      constructor
      · change HasDerivAt (fun u => (L *ᵥ q a u) i) ((S *ᵥ (M *ᵥ p a t)) i) t
        rw [Matrix.mulVec_mulVec, hSM]
        exact mulVec_hasDerivAt L (q a) (p a t) t (fun j => (hModal t j).1) i
      · have h := mulVec_hasDerivAt M (p a) (a t • d - D *ᵥ q a t) t
          (fun j => (hModal t j).2) i
        refine h.congr_deriv ?_
        change (M *ᵥ (a t • d - D *ᵥ q a t)) i =
          -(P *ᵥ (L *ᵥ q a t)) i + a t * b i
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMD, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, hPL]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
  refine ⟨hSolution, ?_, ?_⟩
  · intro x' y' hOther
    let X (t : ℝ) := x' t - x a t
    let Y (t : ℝ) := y' t - y a t
    obtain ⟨hx0, hy0, hRef⟩ := hSolution
    obtain ⟨hx'0, hy'0, hOther⟩ := hOther
    have hX0 : X 0 = 0 := by simp only [X, hx'0, hx0, sub_self]
    have hY0 : Y 0 = 0 := by simp only [Y, hy'0, hy0, sub_self]
    have hDX (t : ℝ) (i : v × o) :
        HasDerivAt (fun u => X u i) ((S *ᵥ Y t) i) t := by
      simpa only [X, Y, Pi.sub_apply, Matrix.mulVec_sub] using
        ((hOther t i).1.fun_sub (hRef t i).1)
    have hDY (t : ℝ) (i : v × o) :
        HasDerivAt (fun u => Y u i) (-(P *ᵥ X t) i) t := by
      refine ((hOther t i).2.fun_sub (hRef t i).2).congr_deriv ?_
      simp only [X, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    let Q (t : ℝ) := Li *ᵥ X t
    let R (t : ℝ) := Mi *ᵥ Y t
    have hComponents (i : v × o) :
        (fun u => Q u i) = 0 ∧ (fun u => R u i) = 0 := by
      apply mode_difference_eq_zero (ν i) (hν i) (fun u => Q u i) (fun u => R u i)
      · simp [Q, hX0]
      · simp [R, hY0]
      · intro t
        constructor
        · simpa only [Q, R, Matrix.mulVec_mulVec, hLiS] using
            mulVec_hasDerivAt Li X (S *ᵥ Y t) t (hDX t) i
        · have h := mulVec_hasDerivAt Mi Y (-(P *ᵥ X t)) t (hDY t) i
          refine h.congr_deriv ?_
          rw [Matrix.mulVec_neg, Pi.neg_apply, Matrix.mulVec_mulVec, hMiP,
            ← Matrix.mulVec_mulVec (X t) D Li]
          simp only [D, Matrix.mulVec_diagonal, Pi.mul_apply, hν2, Q]
    constructor <;> funext t
    · have hQ : Q t = 0 := funext fun i => congrFun (hComponents i).1 t
      have hX : X t = 0 := by
        have h := congrArg (fun z => L *ᵥ z) hQ
        simpa only [Q, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hLLi, Matrix.one_mulVec] using h
      exact sub_eq_zero.mp hX
    · have hR : R t = 0 := funext fun i => congrFun (hComponents i).2 t
      have hY : Y t = 0 := by
        have h := congrArg (fun z => M *ᵥ z) hR
        simpa only [R, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hMMi, Matrix.one_mulVec] using h
      exact sub_eq_zero.mp hY
  · intro a' t ht hAgree
    constructor
    · apply congrArg (fun z => L *ᵥ z)
      funext i
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [hAgree (by simpa only [Set.uIcc_of_le ht] using hs)]
    · apply congrArg (fun z => M *ᵥ z)
      funext i
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [hAgree (by simpa only [Set.uIcc_of_le ht] using hs)]

end Coelestis.Response
