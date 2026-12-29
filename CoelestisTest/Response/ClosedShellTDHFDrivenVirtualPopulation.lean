import Coelestis.Response.ClosedShellTDHFDrivenVirtualPopulation
import CoelestisTest.Response.ClosedShellTDHFRetardedResponse

/-! # RS-09 · Unit quadratic virtual population at a gap of two

For a single occupied and a single virtual level, at time π/2 the
zero-ERI, constant unit probe produces quadratic virtual population
with coefficient one on the actual projector trajectory.
-/

set_option autoImplicit false

open Matrix Set Coelestis.Response Coelestis.MeanField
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
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, |η| ≤ 1 →
        |closedShellTDHFVirtualPopulation (D η (Real.pi / 2)) - η ^ 2| ≤ C * |η| ^ 3 := by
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
  have hMain := closedShellTDHF_driven_virtual_population bare eri eps probe (fun _ => 1)
    hHerm hERI hProbe continuous_const hF hS hP
  dsimp only at hMain
  obtain ⟨D, x, y, hResponse, _, hActual, hWindow⟩ := hMain
  have hRetarded := closedShellTDHF_retarded_response eps eri probe (fun _ => 1)
    continuous_const hS hP
  dsimp only at hRetarded
  obtain ⟨hx, hy⟩ := hRetarded.2.1 x y hResponse
  obtain ⟨hp, hm⟩ := hRetarded.2.1 position momentum specifiedResponse
  have hCoeffs : x = position ∧ y = momentum := ⟨hx.trans hp.symm, hy.trans hm.symm⟩
  let t := Real.pi / 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hAngle : 2 * t = Real.pi := by dsimp only [t]; ring
  have hKnown : closedShellTDHFTangent (x t) (y t) (Sum.inr ()) (Sum.inl ()) = 1 := by
    rw [hCoeffs.1, hCoeffs.2]
    apply Complex.ext <;>
      norm_num [closedShellTDHFTangent, position, momentum, hAngle, Real.cos_pi, Real.sin_pi]
  have hWeight : closedShellTDHFVirtualOccupiedWeight (closedShellTDHFTangent (x t) (y t)) = 1 := by
    simp [closedShellTDHFVirtualOccupiedWeight, hKnown]
  obtain ⟨C, hC, hBound⟩ := hWindow t ht
  refine ⟨D, fun η => ⟨(hActual η).1, fun s => ((hActual η).2.1 s).1⟩, C, hC, ?_⟩
  intro η hη
  simpa only [hWeight, mul_one] using hBound t ⟨ht, le_rfl⟩ η hη

end CoelestisTest.Response
