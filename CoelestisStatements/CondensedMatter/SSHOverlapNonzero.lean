import QM.Finite.Topology.SSH
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Neighbouring SSH overlaps never vanish on even grids with four or more points (CD-15)

Theory: the discrete Berry phase of the SSH lower band (CD-15.1) assumes that all overlaps of
neighbouring occupied vectors are nonzero.
Setting: positive unequal hoppings, a grid with `2 m` points and `m ≥ 2`.
Proved: under these conditions the overlap hypothesis is automatic, so the quantized value
holds without it.
Proof sketch: a zero overlap makes neighbouring hopping phases opposite, hence
`|z_k| sin θ' = -|z_{k+1}| sin θ`; neighbouring grid angles lie in one closed half circle, so
both sines vanish, which is impossible for `m ≥ 2`.
Not covered: the two-point grid, where the overlaps do vanish for `v < w`; odd grids.
Catalogue id: CD-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix QM.Finite ComplexConjugate

/-- Neighbouring sines on the `2 m`-point circle cannot cancel with positive weights. -/
theorem grid_sines_not_opposite {m : ℕ} (hm : 2 ≤ m) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {j : ℕ} (hj : j < m + m) :
    r * Real.sin (Real.pi * ((j : ℝ) + 1) / m) + s * Real.sin (Real.pi * j / m) ≠ 0 := by
  sorry

/-- Imaginary part of the SSH hopping at the grid point with natural index `j`. -/
theorem sshHopping_natCast_im {L : ℕ} [NeZero L] (m : ℕ) (hm : 0 < m) (hL : L = m + m)
    (v w : ℝ) (j : ℕ) :
    (sshHopping v w (j : ZMod L)).im = w * Real.sin (Real.pi * j / m) := by
  sorry

/-- CD-15's overlap hypothesis is automatic on a `2 m`-point grid with `m ≥ 2`. -/
theorem ssh_overlapLink_ne_zero {L : ℕ} [NeZero L] {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (m : ℕ) (hm : 2 ≤ m) (hL : L = m + m) (k : ZMod L) :
    overlapLink (sshFrame v w) 1 k ≠ 0 := by
  sorry

/-- CD-15.1 without the overlap hypothesis: the discrete Berry phase of the SSH lower band on
an even grid of at least four points is `0` for `w < v` and `π` for `v < w`. -/
theorem ssh_berryPhase_of_four_le {L : ℕ} [NeZero L] {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (m : ℕ) (hm : 2 ≤ m) (hL : L = m + m) :
    (discreteBerryPhase (sshFrame v w : ZMod L → _) : Real.Angle) =
      if w < v then 0 else (Real.pi : Real.Angle) := by
  sorry

end Coelestis.CondensedMatter
