import CoelestisStatements.Response.ClosedShellTDHFHarmonicResponse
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
  sorry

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
  sorry

end Coelestis.Response
