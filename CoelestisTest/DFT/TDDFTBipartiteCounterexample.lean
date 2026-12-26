import Coelestis.DFT.TDDFTBipartiteCounterexample

/-!
# Tests for DF-15 · the path starts on site zero

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

open DFT.Lattice.TDDFT

/-- The initial state is localized on site zero. -/
example : dimerPath 1 0 = (![1, 0], ![0, 0]) := by
  simp [dimerPath]

/-- The initial site density is one on site zero for both potentials. -/
example : tdens dimerOcc (dimerPath 1 0) 0 = 1 ∧ tdens dimerOcc (dimerPath (-1) 0) 0 = 1 := by
  constructor <;>
    simp [tdens, Qf, Nmat, dimerOcc, dimerPath, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply]

end CoelestisTest.DFT
