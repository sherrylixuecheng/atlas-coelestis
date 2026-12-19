import Coelestis.CriticalPhenomena.MerminWagnerSpinSum

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix

example (Y : Unit → Matrix (Fin 2) (Fin 2) ℂ) (hy : ∀ i, (Y i)ᴴ = Y i) :
    (∑ k : Bool, ((mwSpinMode (fun _ : Unit => (1:ℂ)) Y)ᴴ *
      mwSpinMode (fun _ => 1) Y + mwSpinMode (fun _ => 1) Y *
      (mwSpinMode (fun _ => 1) Y)ᴴ)) = (2 * ((2:ℝ):ℂ)) • ∑ i, Y i * Y i := by
  exact mw_spin_parseval (fun _ : Bool => fun _ : Unit => 1) 2
    (by intro i j; cases i; cases j; norm_num) Y hy
