import Coelestis.Response.ClosedShellTDHFDrivenObservableResponse
import CoelestisTest.Response.ClosedShellTDHFRetardedResponse

/-! # RS-09 · Positive closed-shell readout at a gap of two

At time π/2 a constant unit probe on a gap-two model gives an actual
closed-shell trace derivative of +4 at zero coupling.
-/

set_option autoImplicit false

open Matrix Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace CoelestisTest.Response

open private eps eri probe hA hB position momentum specifiedResponse from
  CoelestisTest.Response.ClosedShellTDHFRetardedResponse

private abbrev Orbital := Unit ⊕ Unit
private abbrev Mat := Matrix Orbital Orbital ℂ
private noncomputable def bare : Mat := diagonal (fun i => (eps i : ℂ))

example :
    ∃ D : ℝ → ℝ → Mat,
      (∀ η, D η 0 = fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0 ∧
        ∀ t, HasDerivAt (D η)
          (closedShellTDHFField (bare + η • closedShellTDHFEnvelopePerturbation probe (fun _ => 1) t)
            eri (D η t)) t) ∧
      HasDerivAt (fun η : ℝ =>
        2 * (trace ((Matrix.of fun p q => (probe p q : ℂ)) * D η (Real.pi / 2))).re)
        4 0 := by
  have hHerm : bare.IsHermitian := by
    ext p q
    cases p <;> cases q <;>
      simp [bare, eps, Matrix.conjTranspose_apply, Matrix.diagonal_apply, eq_comm]
  have hERI : IsRealERI eri := fun _ _ _ _ => ⟨rfl, rfl⟩
  have hProbe : probe.IsSymm := by
    ext p q
    cases p <;> cases q <;> simp [probe, Matrix.transpose_apply]
  have hF : closedShellFock bare (fun p q r s => (eri p q r s : ℂ))
      (fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 0) = diagonal (fun i => (eps i : ℂ)) := by
    ext p q
    simp [bare, eri, closedShellFock, closedShellTwoElectron]
  have hS : (closedShellTDHFBlockA eps eri - closedShellTDHFBlockB eri).PosDef := by
    rw [hA, hB, sub_zero, Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have hP : (closedShellTDHFBlockA eps eri + closedShellTDHFBlockB eri).PosDef := by
    rw [hA, hB, add_zero, Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have hMain := closedShellTDHF_driven_observable_response bare eri eps probe (fun _ => 1)
    hHerm hERI hProbe continuous_const hF hS hP
  dsimp only at hMain
  obtain ⟨D, x, y, hResponse, _, hActual, hDerivative, _, _⟩ := hMain
  have hRetarded := closedShellTDHF_retarded_response eps eri probe (fun _ => 1)
    continuous_const hS hP
  dsimp only at hRetarded
  have hx := (hRetarded.2.1 x y hResponse).1
  have hp := (hRetarded.2.1 position momentum specifiedResponse).1
  have hCoeffs : x = position := hx.trans hp.symm
  let t := Real.pi / 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hAngle : 2 * t = Real.pi := by dsimp only [t]; ring
  have hPosition : x t ((), ()) = 1 := by
    rw [hCoeffs]
    norm_num [position, hAngle, Real.cos_pi]
  have hKnown : 4 * (voBlock probe ⬝ᵥ x t) = 4 := by
    simp [dotProduct, Fintype.sum_prod_type, voBlock, probe, hPosition]
  refine ⟨D, fun η => ⟨(hActual η).1, fun s => ((hActual η).2.1 s).1⟩, ?_⟩
  simpa only [closedShellTDHFOneBodyExpectation, hKnown] using hDerivative probe hProbe t ht

end CoelestisTest.Response
