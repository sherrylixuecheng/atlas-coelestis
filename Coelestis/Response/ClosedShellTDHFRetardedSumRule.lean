import Coelestis.Response.ClosedShellTDHFDrivenObservableResponse

/-!
# RS-09 · Finite Casida spectral first moment and short-time slope

The stable finite closed-shell Casida kernel has a positive-frequency
atomic measure. Each line of frequency ν and oscillator weight f has
measure weight f/(2ν). Its first moment is half the initial slope of
the retarded sine kernel and is fixed by the RPA difference block.
The zero extension has the same right slope. This kernel determines
the actual doubled one-body trace derivative under a continuous drive.
The result is a finite Casida sum rule in the chosen orbital basis.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set Coelestis.MeanField
open scoped Matrix MatrixOrder Matrix.Norms.Operator ENNReal

namespace Coelestis.Response

variable {m o v : Type*}
variable [Fintype m] [DecidableEq m]
variable [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Positive-frequency spectral measure with line weight 2d²/ν.
In the stable Casida model all its frequencies are strictly positive. -/
noncomputable def rpaRetardedFrequencyMeasure (ν d : m → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (2 * (d i) ^ 2 / ν i) • Measure.dirac (ν i)

/-- Causal zero extension of the modal sine kernel. -/
noncomputable def rpaCausalModalKernel (ν d : m → ℝ) : ℝ → ℝ :=
  (Ici (0 : ℝ)).indicator (rpaRetardedModalKernel ν d)

private theorem frequency_measure_integral (ν d : m → ℝ) (hν : ∀ i, 0 < ν i) (f : ℝ → ℝ) :
    Integrable f (rpaRetardedFrequencyMeasure ν d) ∧
      (∫ ω, f ω ∂rpaRetardedFrequencyMeasure ν d) =
        ∑ i, (2 * (d i) ^ 2 / ν i) * f (ν i) := by
  let μ (i : m) : Measure ℝ := ENNReal.ofReal (2 * (d i) ^ 2 / ν i) • Measure.dirac (ν i)
  have hμ (i : m) : Integrable f (μ i) :=
    (integrable_dirac (by simp : ‖f (ν i)‖ₑ < ∞)).smul_measure ENNReal.ofReal_ne_top
  change Integrable f (∑ i, μ i) ∧ (∫ ω, f ω ∂(∑ i, μ i)) = _
  refine ⟨integrable_finsetSum_measure.mpr (fun i _ => hμ i), ?_⟩
  rw [integral_finsetSum_measure (fun i _ => hμ i)]
  apply Finset.sum_congr rfl
  intro i hi
  have hw : 0 ≤ 2 * (d i) ^ 2 / ν i :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hν i).le
  simp only [μ, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw, smul_eq_mul]

private theorem modal_sine_initial_slope (ν d : m → ℝ) (hν : ∀ i, 0 < ν i) :
    HasDerivAt (rpaRetardedModalKernel ν d) (4 * ∑ i, (d i) ^ 2) 0 := by
  have hMode (i : m) :
      HasDerivAt (fun t : ℝ => (d i) ^ 2 * (Real.sin (ν i * t) / ν i)) ((d i) ^ 2) 0 := by
    have hLin : HasDerivAt (fun t : ℝ => ν i * t) (ν i) 0 := by
      exact ((hasDerivAt_id (0 : ℝ)).const_mul (ν i)).congr_deriv (mul_one _)
    have hSin := (Real.hasDerivAt_sin (ν i * 0)).comp 0 hLin
    have hScaled := (hSin.div_const (ν i)).const_mul ((d i) ^ 2)
    simpa only [mul_zero, Real.cos_zero, one_mul, div_self (hν i).ne', mul_one,
      Function.comp_apply] using hScaled
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hMode i)).const_mul 4

private theorem modal_square_sum (A B : Matrix m m ℝ) (b : m → ℝ)
    (hS : (A - B).PosDef) (hP : (A + B).PosDef) :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    (∑ i, (d i) ^ 2) = b ⬝ᵥ ((A - B) *ᵥ b) := by
  dsimp only
  let S := A - B
  let J := CFC.sqrt S
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix m m ℝ := hC.eigenvectorUnitary
  let q := J *ᵥ b
  let d := Uᵀ *ᵥ q
  change (∑ i, (d i) ^ 2) = b ⬝ᵥ (S *ᵥ b)
  have hJt : Jᵀ = J := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  have hJ2 : J * J = S :=
    CFC.sqrt_mul_sqrt_self S (nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hUUT : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hRecover : U *ᵥ d = q := by
    change U *ᵥ (Uᵀ *ᵥ q) = q
    rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
  calc
    (∑ i, (d i) ^ 2) = d ⬝ᵥ d := by simp only [dotProduct, pow_two]
    _ = q ⬝ᵥ (U *ᵥ d) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      exact dotProduct_comm _ _
    _ = q ⬝ᵥ q := by rw [hRecover]
    _ = (b ᵥ* J) ⬝ᵥ (J *ᵥ b) := by
      change (J *ᵥ b) ⬝ᵥ (J *ᵥ b) = _
      rw [← Matrix.mulVec_transpose, hJt]
    _ = b ⬝ᵥ (S *ᵥ b) := by rw [← dotProduct_mulVec, Matrix.mulVec_mulVec, hJ2]

set_option maxHeartbeats 650000 in
/-- The positive Casida spectral measure has a finite first moment. Twice
that moment gives the initial sine-kernel slope and the RPA quadratic form. -/
theorem rpa_casida_retarded_sum_rule
    (A B : Matrix m m ℝ) (b : m → ℝ)
    (hS : (A - B).PosDef) (hP : (A + B).PosDef) :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    let μ := rpaRetardedFrequencyMeasure ν d
    let s := 4 * (b ⬝ᵥ ((A - B) *ᵥ b))
    μ univ < ∞ ∧ μ (Iic 0) = 0 ∧ Integrable (fun ω : ℝ => ω) μ ∧
      (∫ ω, ω ∂μ) = s / 2 ∧
      (4 * ∑ i, (d i) ^ 2) = s ∧
      (0 < s ↔ b ≠ 0) ∧
      (∀ t : ℝ, rpaRetardedModalKernel ν d t = 2 * (∫ ω, Real.sin (ω * t) ∂μ)) ∧
      HasDerivAt (rpaRetardedModalKernel ν d) s 0 ∧
      HasDerivWithinAt (rpaCausalModalKernel ν d) s (Ici 0) 0 := by
  dsimp only
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix m m ℝ := hC.eigenvectorUnitary
  let ν (i : m) := Real.sqrt (hC.eigenvalues i)
  let d := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
  let μ := rpaRetardedFrequencyMeasure ν d
  let s := 4 * (b ⬝ᵥ ((A - B) *ᵥ b))
  change μ univ < ∞ ∧ μ (Iic 0) = 0 ∧ Integrable (fun ω : ℝ => ω) μ ∧
    (∫ ω, ω ∂μ) = s / 2 ∧ (4 * ∑ i, (d i) ^ 2) = s ∧ (0 < s ↔ b ≠ 0) ∧
    (∀ t : ℝ, rpaRetardedModalKernel ν d t = 2 * (∫ ω, Real.sin (ω * t) ∂μ)) ∧
    HasDerivAt (rpaRetardedModalKernel ν d) s 0 ∧
    HasDerivWithinAt (rpaCausalModalKernel ν d) s (Ici 0) 0
  have hν (i : m) : 0 < ν i :=
    Real.sqrt_pos.2 ((QM.ManyBody.casidaMatrix_posDef hP hS).eigenvalues_pos i)
  have hFinite : μ univ < ∞ := by
    simp only [μ, rpaRetardedFrequencyMeasure, Measure.finsetSum_apply,
      Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.mpr fun i hi => lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
  have hSupport : μ (Iic 0) = 0 := by
    simp only [μ, rpaRetardedFrequencyMeasure, Measure.finsetSum_apply,
      Measure.smul_apply]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Measure.dirac_apply, indicator_of_notMem (not_le_of_gt (hν i)), smul_zero]
  have hSquares : (∑ i, (d i) ^ 2) = b ⬝ᵥ ((A - B) *ᵥ b) := modal_square_sum A B b hS hP
  have hStrength : (4 * ∑ i, (d i) ^ 2) = s := congrArg (fun r : ℝ => 4 * r) hSquares
  have hMoment := frequency_measure_integral ν d hν (fun ω => ω)
  have hMomentEq : (∫ ω, ω ∂μ) = s / 2 := by
    calc
      (∫ ω, ω ∂μ) = ∑ i, (2 * (d i) ^ 2 / ν i) * ν i := hMoment.2
      _ = 2 * ∑ i, (d i) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (hν i).ne'
      _ = s / 2 := by rw [hSquares]; dsimp only [s]; ring
  have hNonzero : 0 < s ↔ b ≠ 0 := by
    constructor
    · intro hp hb
      simp [s, hb] at hp
    · intro hb
      have hQuad : 0 < b ⬝ᵥ ((A - B) *ᵥ b) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_pos hb
      exact mul_pos (by norm_num) hQuad
  have hSine (t : ℝ) : rpaRetardedModalKernel ν d t = 2 * (∫ ω, Real.sin (ω * t) ∂μ) := by
    rw [(frequency_measure_integral ν d hν (fun ω => Real.sin (ω * t))).2]
    unfold rpaRetardedModalKernel
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [div_eq_mul_inv]
    ring
  have hSlope := (modal_sine_initial_slope ν d hν).congr_deriv hStrength
  have hRight : HasDerivWithinAt (rpaCausalModalKernel ν d) s (Ici 0) 0 :=
    hSlope.hasDerivWithinAt.congr_of_mem (fun t ht => indicator_of_mem ht _) self_mem_Ici
  exact ⟨hFinite, hSupport, hMoment.1, hMomentEq, hStrength, hNonzero, hSine, hSlope, hRight⟩

set_option maxHeartbeats 650000 in
/-- The positive Casida spectral measure gives the causal trace susceptibility
of the actual nonlinear closed-shell solution through the stationary projector. -/
theorem closedShellTDHF_driven_spectral_readout
    (h0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (e : o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ)
    (h0Herm : h0.IsHermitian) (hERI : IsRealERI g) (hV : V.IsSymm) (ha : Continuous a)
    (hCanon : closedShellFock h0 (fun p q r s => (g p q r s : ℂ))
      (fromBlocks (1 : Matrix o o ℂ) 0 0 0) = diagonal (fun i => (e i : ℂ)))
    (hS : (closedShellTDHFBlockA e g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA e g + closedShellTDHFBlockB g).PosDef) :
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
    let J := CFC.sqrt (closedShellTDHFBlockA e g - closedShellTDHFBlockB g)
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
    let μ := rpaRetardedFrequencyMeasure ν d
    ∃ D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = (fun _ => P) ∧
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun η : ℝ => closedShellTDHFOneBodyExpectation V (D η t))
          (∫ s in (0 : ℝ)..t, (2 * (∫ ω, Real.sin (ω * (t - s)) ∂μ)) * a s) 0 := by
  dsimp only
  have hReadout := closedShellTDHF_driven_observable_response h0 g e V a
    h0Herm hERI hV ha hCanon hS hP
  dsimp only at hReadout
  obtain ⟨D, x, y, _, hZero, hActual, _, _, hConvolution⟩ := hReadout
  have hRule := rpa_casida_retarded_sum_rule (closedShellTDHFBlockA e g)
    (closedShellTDHFBlockB g) (voBlock V) hS hP
  dsimp only at hRule
  obtain ⟨_, _, _, _, _, _, hSine, _, _⟩ := hRule
  refine ⟨D, hZero, hActual, fun t ht => ?_⟩
  simpa only [hSine] using hConvolution t ht

end Coelestis.Response
