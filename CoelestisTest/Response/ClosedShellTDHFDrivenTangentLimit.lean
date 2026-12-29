import Coelestis.Response.ClosedShellTDHFDrivenTangentLimit
import CoelestisTest.Response.ClosedShellTDHFRetardedResponse

/-! # RS-09 · Coupling derivative of the actual gap-two trajectory

The rank-one projector evolves under the actual nonlinear driven equation,
with a constant symmetric unit probe and a coupling parameter. The
virtual–occupied entry has coupling derivative one at zero coupling
and time π/2, as reconstructed from the unique retarded response.
-/

set_option autoImplicit false

open Matrix Coelestis.Response Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator MatrixOrder

namespace CoelestisTest.Response

open private eps eri probe hA hB position momentum specifiedResponse from
  CoelestisTest.Response.ClosedShellTDHFRetardedResponse

private abbrev Orbital := Unit ⊕ Unit
private abbrev Mat := Matrix Orbital Orbital ℂ

private noncomputable def bare : Mat := diagonal (fun i => (eps i : ℂ))

example : ∃ D : ℝ → ℝ → Mat,
    (∀ η t, HasDerivAt (D η)
      (closedShellTDHFField (bare + η • closedShellTDHFEnvelopePerturbation probe (fun _ => 1) t)
        eri (D η t)) t) ∧
    HasDerivAt (fun η : ℝ => D η (Real.pi / 2) (Sum.inr ()) (Sum.inl ())) 1 0 := by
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
  have hMain := closedShellTDHF_driven_tangent_limit bare eri eps probe (fun _ => 1)
    hHerm hERI hProbe continuous_const hF hS hP
  dsimp only at hMain
  obtain ⟨D, x, y, hResp, _, hActual, _, hDeriv⟩ := hMain
  have hRetarded := closedShellTDHF_retarded_response eps eri probe (fun _ => 1)
    continuous_const hS hP
  dsimp only at hRetarded
  obtain ⟨hx, hy⟩ := hRetarded.2.1 x y hResp
  obtain ⟨hp, hm⟩ := hRetarded.2.1 position momentum specifiedResponse
  have hCoeffs : x = position ∧ y = momentum := ⟨hx.trans hp.symm, hy.trans hm.symm⟩
  let t := Real.pi / 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have hAngle : 2 * t = Real.pi := by dsimp only [t]; ring
  let E : Mat →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X (Sum.inr ()) (Sum.inl ())
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hEntry := E.hasFDerivAt.comp_hasDerivAt 0 (hDeriv t ht)
  change HasDerivAt (fun η : ℝ => D η t (Sum.inr ()) (Sum.inl ()))
    (closedShellTDHFTangent (x t) (y t) (Sum.inr ()) (Sum.inl ())) 0 at hEntry
  have hKnown : closedShellTDHFTangent (x t) (y t) (Sum.inr ()) (Sum.inl ()) = 1 := by
    rw [hCoeffs.1, hCoeffs.2]
    apply Complex.ext <;>
      norm_num [closedShellTDHFTangent, position, momentum, hAngle, Real.cos_pi, Real.sin_pi]
  refine ⟨D, fun η s => ((hActual η).2.1 s).1, ?_⟩
  rwa [hKnown] at hEntry

end CoelestisTest.Response
