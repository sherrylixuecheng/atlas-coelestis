import Coelestis.CriticalPhenomena.WilsonFisherShell

/-! CP-16 · Tests for the one-loop shell flow and its Wilson–Fisher fixed point.

Non-vacuity: `ε = K = 1` satisfies the hypotheses of the fixed-point theorem, and the linearized
flow there has eigenvalues. Known answers: at `d = 4`, `K = 2`, `(r, u) = (0, 1)` the shell flow is
`(1, -3)`; the Gaussian point `(0, 0)` is a zero of the flow; for `ε = K = 1` the Wilson–Fisher
point is `(-1/7, 24/49)`. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

-- Known answer: the shell flow at `d = 4`, `K = 2`, `r = 0`, `u = 1` is `(1, -3)`.
example : oneLoopFlow 4 2 (0, 1) = (1, -3) := by
  rw [(oneLoopFlow_eq 4 2 0 1 (by norm_num)).2.2]
  norm_num

-- Known answer: the Gaussian point is a zero of the flow in every dimension.
example (d K : ℝ) : oneLoopFlow d K (0, 0) = 0 := by
  rw [(oneLoopFlow_eq d K 0 0 (by norm_num)).2.2]
  simp

-- Known answer: for `ε = K = 1` the Wilson–Fisher point `(-1/7, 24/49)` is a zero of the flow.
example : oneLoopFlow (4 - 1) 1 (-1 / 7, 24 / 49) = 0 :=
  ((oneLoop_wilsonFisher 1 1 one_pos le_rfl one_pos).1 (-1 / 7, 24 / 49)
    (by norm_num) (by norm_num)).mpr (by norm_num)

-- Non-vacuity: at `ε = K = 1` the linearization has a thermal and an irrelevant eigenvalue.
example : ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
    HasFDerivAt (oneLoopFlow (4 - 1) 1) L (-1 / (6 + 1), 24 * 1 / (1 * (6 + 1) ^ 2)) ∧
    ∃ yt yu : ℝ, Module.End.HasEigenvalue (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) yt ∧
      Module.End.HasEigenvalue (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) yu ∧ yu < 0 ∧
      |yt - (2 - 1 / 3)| ≤ 1 ^ 2 / 3 ∧ |1 / yt - (1 / 2 + 1 / 12)| ≤ 1 ^ 2 / 5 :=
  (oneLoop_wilsonFisher 1 1 one_pos le_rfl one_pos).2

end Coelestis.CriticalPhenomena
