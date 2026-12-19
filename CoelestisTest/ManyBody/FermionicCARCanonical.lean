import Coelestis.ManyBody.FermionicCARCanonical

open Matrix
open scoped Matrix
namespace Coelestis.ManyBody

example (L R : Matrix.unitaryGroup (Fin 2) ℂ) :
    let B := L.valᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (R.valᴴ)ᵀ
    B * Bᴴ = 1 := by
  simpa using (fermionic_rotate_car 0 1 L R (by simp) (by simp)).1

example (L R : Matrix.unitaryGroup (Fin 2) ℂ) :
    let D := L.valᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * R.val
    D * Dᴴ = 1 := by
  simpa using (fermionic_rotate_car 1 0 L R (by simp) (by simp)).1

end Coelestis.ManyBody
