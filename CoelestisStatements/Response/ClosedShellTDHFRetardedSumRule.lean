import CoelestisStatements.Response.ClosedShellTDHFDrivenObservableResponse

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
  sorry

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
  sorry

end Coelestis.Response
