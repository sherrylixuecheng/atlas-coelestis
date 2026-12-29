import Coelestis.CriticalPhenomena.IsingTorusSpinTrace

/-! At a coincident site the normalized correlation is one. On the first
row of a one-column, two-row torus at zero coupling, inserting only the
negative spin makes the modified transfer weight minus one. -/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

example (w h : ℕ) (K : ℝ) (y : Fin (h + 1)) (x : Fin (w + 1)) :
    isingTorusSpinCorrelation w h K y y x x = 1 := by
  have hPos : 0 < isingTorusPartition w h K := by
    rw [isingTorusPartition_eq_trace]
    exact (ising_torus_spinCorrelation_eq_transferTrace w h K y y x x).1
  unfold isingTorusSpinCorrelation
  have hSpin (b : Bool) : IsingModel.spin b * IsingModel.spin b = 1 := by
    cases b <;> norm_num [IsingModel.spin]
  simp_rw [hSpin, one_mul]
  change isingTorusPartition w h K / isingTorusPartition w h K = 1
  exact div_self hPos.ne'

example :
    isingTorusSpinTransfer 0 1 0 0 1 0 0 0 (fun _ => false) (fun _ => true) = -1 := by
  norm_num [isingTorusSpinTransfer, isingTorusTransfer, IsingModel.spin]

end Coelestis.CriticalPhenomena
