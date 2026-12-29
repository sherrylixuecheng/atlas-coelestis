import Coelestis.CriticalPhenomena.IsingVerticalWalsh

set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.CriticalPhenomena

example (K : ℝ) :
    isingVerticalRate 0 K (fun _ => true) = 2 * Real.sinh K := by
  simp [isingVerticalRate]

example (w : ℕ) (K : ℝ) :
    isingVertical w K *ᵥ (fun _ => 1) =
      (2 * Real.cosh K) ^ (w + 1) • (fun _ => 1) := by
  have one : isingWalsh w (fun _ => false) = (fun _ => 1) := by
    funext a
    simp [isingWalsh]
  rw [← one]
  simpa [isingVerticalRate] using
    ising_vertical_walsh_action w K (fun _ => false)

example (a : Fin 1 → Bool) :
    isingWalsh 0 (fun _ => true) (isingRowFlip a) =
      -isingWalsh 0 (fun _ => true) a := by
  rw [ising_walsh_flip]
  simp

example (m : Fin 1 → Bool) :
    isingWalshToggle 0 (isingWalshToggle 0 m) = m := by
  funext i
  by_cases hi : i = 0 <;> simp [isingWalshToggle, hi]

end Coelestis.CriticalPhenomena
