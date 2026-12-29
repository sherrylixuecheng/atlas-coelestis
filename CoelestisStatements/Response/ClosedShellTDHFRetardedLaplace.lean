import CoelestisStatements.Response.ClosedShellTDHFRetardedResponse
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
  sorry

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
  sorry

end Coelestis.Response
