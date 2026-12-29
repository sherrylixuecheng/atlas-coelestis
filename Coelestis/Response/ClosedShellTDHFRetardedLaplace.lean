import Coelestis.Response.ClosedShellTDHFRetardedResponse
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # RS-09 · Laplace transform of the retarded TDHF response kernel

For stable finite canonical closed-shell TDHF, the driven polarizability
observable is a causal convolution with the weighted Casida sine kernel.
For stable finite RPA blocks, the Laplace transform of this kernel at a
strictly positive real parameter equals the weighted Casida resolvent at
the negative squared parameter. The kernel is an ordinary finite sum of
functions; its transform is a half-line integral. -/

set_option autoImplicit false

open Matrix MeasureTheory
open scoped MatrixOrder

namespace Coelestis.Response

variable {o v m : Type*}
variable [Fintype o] [Fintype v] [Fintype m] [DecidableEq o] [DecidableEq v] [DecidableEq m]

/-- Weighted sine kernel for the scalar finite response observable. -/
noncomputable def rpaRetardedModalKernel (ν d : m → ℝ) (τ : ℝ) : ℝ :=
  4 * ∑ i, (d i) ^ 2 * (Real.sin (ν i * τ) / ν i)

omit [DecidableEq m] in
private theorem modal_integral_pairing (ν d : m → ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (t : ℝ) :
    4 * (d ⬝ᵥ (fun i => ∫ s in (0 : ℝ)..t, Real.sin (ν i * (t - s)) / ν i * (a s * d i))) =
      ∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s := by
  let f (i : m) (s : ℝ) := d i * (Real.sin (ν i * (t - s)) / ν i * (a s * d i))
  have hf (i : m) : IntervalIntegrable (f i) volume 0 t := by
    apply Continuous.intervalIntegrable
    dsimp only [f]
    fun_prop
  calc
    _ = 4 * ∑ i, ∫ s in (0 : ℝ)..t, f i s := by
      simp only [dotProduct, f, intervalIntegral.integral_const_mul]
    _ = 4 * (∫ s in (0 : ℝ)..t, ∑ i, f i s) := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hf i)]
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      unfold rpaRetardedModalKernel
      rw [mul_assoc, Finset.sum_mul]
      apply congrArg (fun z : ℝ => 4 * z)
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [f]
      ring

/-- The actual zero-initial closed-shell IVP gives the polarizability
observable as the forward convolution of the drive with the modal kernel. -/
theorem closedShellTDHF_retarded_observable_convolution
    (ε : o ⊕ v → ℝ) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hS : (closedShellTDHFBlockA ε g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA ε g + closedShellTDHFBlockB g).PosDef)
    (x y : ℝ → v × o → ℝ) (h : IsClosedShellTDHFEnvelopeResponse ε g V a x y)
    (t : ℝ) (ht : 0 ≤ t) :
    let J := CFC.sqrt (closedShellTDHFBlockA ε g - closedShellTDHFBlockB g)
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
    4 * (voBlock V ⬝ᵥ x t) =
      ∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s := by
  dsimp only
  let S := closedShellTDHFBlockA ε g - closedShellTDHFBlockB g
  let J := CFC.sqrt S
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
  let ν (i : v × o) := Real.sqrt (hC.eigenvalues i)
  let b := voBlock V
  let d := Uᵀ *ᵥ (J *ᵥ b)
  let q (i : v × o) := ∫ s in (0 : ℝ)..t, Real.sin (ν i * (t - s)) / ν i * (a s * d i)
  change 4 * (b ⬝ᵥ x t) =
    ∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s
  have hResponse := closedShellTDHF_retarded_response ε g V a ha hS hP
  dsimp only at hResponse
  have hx : x t = J *ᵥ (U *ᵥ q) := congrFun ((hResponse.2.1 x y h).1) t
  have hJ : Jᵀ = J := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  have hDot : b ⬝ᵥ (J *ᵥ (U *ᵥ q)) = d ⬝ᵥ q := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ,
      dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hx, hDot]
  exact modal_integral_pairing ν d a ha t

private theorem sine_laplace (σ ν : ℝ) (hσ : 0 < σ) (hν : ν ≠ 0) :
    IntegrableOn (fun t : ℝ => Real.exp (-(σ * t)) * (Real.sin (ν * t) / ν)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(σ * t)) * (Real.sin (ν * t) / ν)) =
        1 / (ν ^ 2 + σ ^ 2) := by
  let z : ℂ := ⟨-σ, ν⟩
  have hz : z.re < 0 := neg_lt_zero.mpr hσ
  have hExp (t : ℝ) :
      (Complex.exp (z * t)).im = Real.exp (-(σ * t)) * Real.sin (ν * t) := by
    rw [Complex.exp_im]
    simp [z, Complex.mul_re, Complex.mul_im, neg_mul]
  have hScaled :
      (fun t : ℝ => Real.exp (-(σ * t)) * (Real.sin (ν * t) / ν)) =
        fun t : ℝ => ν⁻¹ * (Complex.exp (z * t)).im := by
    funext t
    rw [hExp, div_eq_mul_inv]
    ring
  have hInt := integrableOn_exp_mul_complex_Ioi hz 0
  have hLift := integral_exp_mul_complex_Ioi hz 0
  have hImag : (∫ t in Set.Ioi (0 : ℝ), (Complex.exp (z * t)).im) = ν / (ν ^ 2 + σ ^ 2) := by
    have hIm := integral_im hInt
    simp only [RCLike.im_to_complex] at hIm
    rw [hIm, hLift]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    change 0 * (-σ) / ((-σ) * (-σ) + ν * ν) - (-1) * ν / ((-σ) * (-σ) + ν * ν) =
      ν / (ν ^ 2 + σ ^ 2)
    ring
  rw [hScaled]
  constructor
  · unfold IntegrableOn at hInt ⊢
    exact hInt.im.const_mul ν⁻¹
  · rw [integral_const_mul, hImag]
    have hDen : ν ^ 2 + σ ^ 2 ≠ 0 := by positivity
    field_simp

/-- The half-line Laplace integral exists and equals the actual weighted
Casida resolvent at spectral shift −σ². -/
theorem rpa_retarded_kernel_laplace
    (A B : Matrix m m ℝ) (b : m → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hS : (A - B).PosDef) (hP : (A + B).PosDef) :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    let f τ := Real.exp (-(σ * τ)) * rpaRetardedModalKernel ν d τ
    IntegrableOn f (Set.Ioi 0) ∧
      (∫ τ in Set.Ioi (0 : ℝ), f τ) = rpaCasidaSpectralResponse A B b (-(σ ^ 2)) := by
  dsimp only
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix m m ℝ := hC.eigenvectorUnitary
  let ν (i : m) := Real.sqrt (hC.eigenvalues i)
  let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
  let f (i : m) (t : ℝ) := (d i) ^ 2 * (Real.exp (-(σ * t)) * (Real.sin (ν i * t) / ν i))
  have hμ (i : m) : 0 < hC.eigenvalues i :=
    (QM.ManyBody.casidaMatrix_posDef hP hS).eigenvalues_pos i
  have hν (i : m) : ν i ≠ 0 := (Real.sqrt_pos.2 (hμ i)).ne'
  have hν2 (i : m) : (ν i) ^ 2 = hC.eigenvalues i := Real.sq_sqrt (hμ i).le
  have hInt (i : m) : IntegrableOn (f i) (Set.Ioi 0) :=
    (sine_laplace σ (ν i) hσ (hν i)).1.const_mul _
  have hVal (i : m) : (∫ t in Set.Ioi (0 : ℝ), f i t) =
      (d i) ^ 2 / (hC.eigenvalues i + σ ^ 2) := by
    change (∫ t in Set.Ioi (0 : ℝ),
      (d i) ^ 2 * (Real.exp (-(σ * t)) * (Real.sin (ν i * t) / ν i))) =
        (d i) ^ 2 / (hC.eigenvalues i + σ ^ 2)
    rw [integral_const_mul, (sine_laplace σ (ν i) hσ (hν i)).2, hν2, mul_one_div]
  have hKernel : (fun t => Real.exp (-(σ * t)) * rpaRetardedModalKernel ν d t) =
      fun t => 4 * ∑ i, f i t := by
    funext t
    unfold rpaRetardedModalKernel
    rw [← mul_assoc, mul_comm (Real.exp (-(σ * t))) 4, mul_assoc, Finset.mul_sum]
    apply congrArg (fun z : ℝ => 4 * z)
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    ring
  change IntegrableOn (fun t => Real.exp (-(σ * t)) * rpaRetardedModalKernel ν d t) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(σ * t)) * rpaRetardedModalKernel ν d t) =
      rpaCasidaSpectralResponse A B b (-(σ ^ 2))
  rw [hKernel]
  constructor
  · exact (integrable_finsetSum Finset.univ fun i _ => hInt i).const_mul 4
  · have hOff (i : m) : hC.eigenvalues i ≠ -(σ ^ 2) := by
      linarith [hμ i, sq_nonneg σ]
    have hMode : rpaCasidaSpectralResponse A B b (-(σ ^ 2)) =
        4 * ∑ i, (d i) ^ 2 / (hC.eigenvalues i - -(σ ^ 2)) :=
      (rpaCasidaSpectralResponse_eq_mode_sum A B b (-(σ ^ 2)) hP hS hOff).2
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hInt i), hMode]
    simp only [hVal, sub_neg_eq_add]

end Coelestis.Response
