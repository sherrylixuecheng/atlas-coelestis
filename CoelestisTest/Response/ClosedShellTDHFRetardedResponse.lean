import Coelestis.Response.ClosedShellTDHFRetardedResponse

/-! # RS-09 · Constant drive at a finite closed-shell gap

With one occupied and one virtual orbital, gap two and zero ERIs, a constant
unit drive produces position (1−cos(2t))/2 and momentum sin(2t)/2. The retarded
position is one at t = π/2. -/

set_option autoImplicit false

open Matrix Coelestis.Response
open scoped MatrixOrder

namespace CoelestisTest.Response

private abbrev Orb := Unit ⊕ Unit
private def eps : Orb → ℝ := Sum.elim (fun _ => 0) (fun _ => 2)
private def eri (_ _ _ _ : Orb) : ℝ := 0
private def probe : Matrix Orb Orb ℝ := fromBlocks 0 1 1 0

private theorem hA : closedShellTDHFBlockA eps eri = diagonal (fun _ => 2) := by
  ext p q
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := q
  cases a
  cases i
  cases b
  cases j
  simp [closedShellTDHFBlockA, eps, eri]

private theorem hB : closedShellTDHFBlockB eri = 0 := by
  ext p q
  simp [closedShellTDHFBlockB, eri]

private noncomputable def position (t : ℝ) (_ : Unit × Unit) : ℝ :=
  (1 - Real.cos (2 * t)) / 2

private noncomputable def momentum (t : ℝ) (_ : Unit × Unit) : ℝ :=
  Real.sin (2 * t) / 2

private theorem specifiedResponse :
    IsClosedShellTDHFEnvelopeResponse eps eri probe (fun _ => 1) position momentum := by
  unfold IsClosedShellTDHFEnvelopeResponse
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp [position]
  · funext i
    simp [momentum]
  · intro t i
    rw [hA, hB, sub_zero, add_zero]
    have hLin : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hSin : HasDerivAt (fun u => Real.sin (2 * u)) (Real.cos (2 * t) * 2) t :=
      (Real.hasDerivAt_sin (2 * t)).comp t hLin
    have hCos : HasDerivAt (fun u => Real.cos (2 * u)) (-Real.sin (2 * t) * 2) t :=
      (Real.hasDerivAt_cos (2 * t)).comp t hLin
    constructor
    · refine ((hCos.const_sub 1).div_const 2).congr_deriv ?_
      rw [Matrix.mulVec_diagonal]
      unfold momentum
      ring
    · refine (hSin.div_const 2).congr_deriv ?_
      have hb : voBlock probe i = 1 := by
        obtain ⟨a, i⟩ := i
        cases a
        cases i
        simp [voBlock, probe]
      rw [Matrix.mulVec_diagonal, hb]
      unfold position
      ring

example : ∃ x y : ℝ → Unit × Unit → ℝ,
    IsClosedShellTDHFEnvelopeResponse eps eri probe (fun _ => 1) x y ∧
      (∀ t, x t ((), ()) = (1 - Real.cos (2 * t)) / 2 ∧
        y t ((), ()) = Real.sin (2 * t) / 2) ∧ x (Real.pi / 2) ((), ()) = 1 := by
  have hS : (closedShellTDHFBlockA eps eri - closedShellTDHFBlockB eri).PosDef := by
    rw [hA, hB, sub_zero, Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have hP : (closedShellTDHFBlockA eps eri + closedShellTDHFBlockB eri).PosDef := by
    rw [hA, hB, add_zero, Matrix.posDef_diagonal_iff]
    intro i
    norm_num
  have hTheorem := closedShellTDHF_retarded_response eps eri probe (fun _ => 1)
    continuous_const hS hP
  dsimp only at hTheorem
  obtain ⟨hSolution, hUnique, _⟩ := hTheorem
  obtain ⟨hx, hy⟩ := hUnique position momentum specifiedResponse
  refine ⟨_, _, hSolution, ?_, ?_⟩
  · intro t
    exact ⟨(congrFun (congrFun hx t) ((), ())).symm, (congrFun (congrFun hy t) ((), ())).symm⟩
  · refine (congrFun (congrFun hx (Real.pi / 2)) ((), ())).symm.trans ?_
    have hAngle : 2 * (Real.pi / 2) = Real.pi := by ring
    norm_num [position, hAngle, Real.cos_pi]

end CoelestisTest.Response
