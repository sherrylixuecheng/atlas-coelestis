import Coelestis.AdvancedQuantum.UnivalenceSuperselection
import QFT.OS.Vacuum.DampedFieldBounds

/-! Tests for QA-06. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT

/-- Half-integer spin throughout: an odd-point function vanishes. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] (R : HolomorphicLorentzRep ι)
    (W : WightmanFamily ι) (hCov : PoincareCovariant R W) (hHalf : R.HasSpinParity (-1))
    (α : Fin 3 → ι) : W 3 α = 0 := by
  refine wightman_eq_zero_of_univalence_ne_one R W hCov (fun _ => -1) ?_ 3 α ?_
  · rw [hHalf.1]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  · norm_num [Fin.prod_univ_three]

/-- The covariance hypothesis is satisfied by the vendored massive Dirac two-point model. -/
example {m : ℝ} (hm : 0 < m) : PoincareCovariant diracRep (massiveDiracW m hm) :=
  massiveDiracPoincareCovariant hm

end Coelestis.AdvancedQuantum
