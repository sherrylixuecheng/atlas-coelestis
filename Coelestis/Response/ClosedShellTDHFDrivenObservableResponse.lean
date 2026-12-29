import Coelestis.Response.ClosedShellTDHFDrivenTangentLimit
import Coelestis.Response.ClosedShellTDHFRetardedLaplace
import Coelestis.Response.CoupledPerturbedHFPolarizability

/-!
# RS-09 · The actual driven TDHF one-body observable

In the finite canonical closed-shell model, measure a fixed real symmetric
one-body operator along the unique nonlinear projector trajectory driven
by a continuous source. The coupling derivative of the spin-doubled trace
pairs the retarded Casida position with the readout's virtual–occupied block.
If the source and readout coincide, the derivative is the causal Casida
convolution. The linear trace map carries the uniform matrix error to a
quadratic readout error on every finite forward window.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Closed-shell one-body expectation for a real probe and complex density
in a fixed orthonormal basis. The factor two counts both occupied spins. -/
noncomputable def closedShellTDHFOneBodyExpectation
    (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) : ℝ :=
  2 * (trace ((Matrix.of fun p q => (W p q : ℂ)) * D)).re

open private rhf_ov_field_contraction from Coelestis.Response.CoupledPerturbedHFPolarizability

private abbrev M (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ

private noncomputable def readoutLinear (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) : M o v →L[ℝ] ℝ :=
  let Wc : M o v := Matrix.of fun p q => (W p q : ℂ)
  let tr : M o v →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)
  (2 : ℝ) • (Complex.reCLM.comp (tr.comp (ContinuousLinearMap.mul ℝ (M o v) Wc)))

private theorem readoutLinear_apply (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) (D : M o v) :
    readoutLinear W D = closedShellTDHFOneBodyExpectation W D := rfl

private theorem readout_tangent (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) (hW : W.IsSymm)
    (x y : v × o → ℝ) :
    closedShellTDHFOneBodyExpectation W (closedShellTDHFTangent x y) =
      4 * (voBlock W ⬝ᵥ x) := by
  let Z := closedShellTDHFTangent x y
  let Wc : M o v := Matrix.of fun p q => (W p q : ℂ)
  have hZ (p q : o ⊕ v) : (Z q p).re = ovDensity x p q := by
    cases p <;> cases q <;> simp [Z, closedShellTDHFTangent, ovDensity]
  have hTrace : (trace (Wc * Z)).re = ∑ p, ∑ q, ovDensity x p q * W p q := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Wc, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hZ]
    exact mul_comm _ _
  change 2 * (trace (Wc * Z)).re = _
  rw [hTrace, rhf_ov_field_contraction W hW x]
  ring

private theorem readout_error
    (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) (hW : W.IsSymm)
    (D P : M o v) (x y : v × o → ℝ) (η K C : ℝ)
    (hK : 0 ≤ K) (hN : ∀ X : M o v, ‖readoutLinear W X‖ ≤ K * ‖X‖)
    (h : ‖D - (P + η • closedShellTDHFTangent x y)‖ ≤ C * η ^ 2) :
    |closedShellTDHFOneBodyExpectation W D - closedShellTDHFOneBodyExpectation W P -
        η * (4 * (voBlock W ⬝ᵥ x))| ≤ (K * C) * η ^ 2 := by
  let L := readoutLinear W
  let Z := closedShellTDHFTangent x y
  have hLZ : L Z = 4 * (voBlock W ⬝ᵥ x) :=
    (readoutLinear_apply W Z).trans (readout_tangent W hW x y)
  have hEq : L (D - (P + η • Z)) =
      closedShellTDHFOneBodyExpectation W D - closedShellTDHFOneBodyExpectation W P -
        η * (4 * (voBlock W ⬝ᵥ x)) := by
    rw [map_sub, map_add, map_smul, hLZ]
    simp only [L, readoutLinear_apply, smul_eq_mul]
    ring
  rw [← hEq, ← Real.norm_eq_abs]
  exact (hN _).trans ((mul_le_mul_of_nonneg_left h hK).trans_eq (mul_assoc _ _ _).symm)

open scoped MatrixOrder in
set_option maxHeartbeats 700000 in
/-- The coupling derivative of the actual nonlinear one-body readout is
the retarded Casida pairing. For self-readout it is the accepted causal
convolution, with the same spin normalization. -/
theorem closedShellTDHF_driven_observable_response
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
    ∃ (D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (x y : ℝ → v × o → ℝ),
      IsClosedShellTDHFEnvelopeResponse e g V a x y ∧ D 0 = (fun _ => P) ∧
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      (∀ (W : Matrix (o ⊕ v) (o ⊕ v) ℝ), W.IsSymm → ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun η : ℝ => closedShellTDHFOneBodyExpectation W (D η t))
          (4 * (voBlock W ⬝ᵥ x t)) 0) ∧
      (∀ (W : Matrix (o ⊕ v) (o ⊕ v) ℝ), W.IsSymm → ∀ T : ℝ, 0 ≤ T →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
          |closedShellTDHFOneBodyExpectation W (D η t) - closedShellTDHFOneBodyExpectation W P -
            η * (4 * (voBlock W ⬝ᵥ x t))| ≤ C * η ^ 2) ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun η : ℝ => closedShellTDHFOneBodyExpectation V (D η t))
          (∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s) 0 := by
  dsimp only
  have hTangent := closedShellTDHF_driven_tangent_limit h0 g e V a h0Herm hERI hV ha
    hCanon hS hP
  dsimp only at hTangent
  obtain ⟨D, x, y, hResponse, hZero, hActual, hWindow, hDerivative⟩ := hTangent
  have hReadout (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) (hW : W.IsSymm) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun η : ℝ => closedShellTDHFOneBodyExpectation W (D η t))
        (4 * (voBlock W ⬝ᵥ x t)) 0 := by
    have hLin := (readoutLinear W).hasFDerivAt.comp_hasDerivAt 0 (hDerivative t ht)
    change HasDerivAt (fun η : ℝ => readoutLinear W (D η t))
      (readoutLinear W (closedShellTDHFTangent (x t) (y t))) 0 at hLin
    simpa only [readoutLinear_apply, readout_tangent W hW] using hLin
  refine ⟨D, x, y, hResponse, hZero, hActual, hReadout, ?_, ?_⟩
  · intro W hW T hT
    obtain ⟨K, hK, hLinBound⟩ := (readoutLinear W).bound
    obtain ⟨C, hC, hBound⟩ := hWindow T hT
    refine ⟨K * C, mul_nonneg hK.le hC, ?_⟩
    intro t ht η hη
    exact readout_error W hW _ _ (x t) (y t) η K C hK.le hLinBound
      (hBound t ht η hη).1
  · intro t ht
    have hConvolution := closedShellTDHF_retarded_observable_convolution e g V a ha hS hP
      x y hResponse t ht
    exact (hReadout V hV t ht).congr_deriv hConvolution

end Coelestis.Response
