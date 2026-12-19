import Coelestis.QuantumFieldTheory.QEDSpacelikeLoopAssembly

/-! # QF-13 draft · Nontrivial momentum and the zero-regulator check -/

set_option autoImplicit false

open MeasureTheory
open scoped Lorentz.Vector

namespace Coelestis.QuantumFieldTheory

example : ∃ q : QEDLoopMomentum, q ≠ 0 :=
  ⟨WithLp.toLp 2 (fun _ => 1), fun h => by
    have h' := congrArg (fun k : QEDLoopMomentum => k (Sum.inl 0)) h
    change (1 : ℝ) = 0 at h'
    norm_num at h'⟩

example (i j : Fin 3) (q k : QEDLoopMomentum) :
    qedPVOriginalEuclidean i j q 0 k = 0 := by
  unfold qedPVOriginalEuclidean
  simp only [mul_zero, add_zero]
  ring

end Coelestis.QuantumFieldTheory
