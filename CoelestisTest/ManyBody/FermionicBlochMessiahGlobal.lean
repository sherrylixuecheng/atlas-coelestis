import Coelestis.ManyBody.FermionicBlochMessiahGlobal

/-! # MB-19 · The one-mode pure particle global block -/

open Matrix
open scoped Matrix
namespace Coelestis.ManyBody

example :
    ∃ p : Fin 1 → ℝ,
      let S := Set.range p
      letI : Fintype S := (Set.finite_range p).fintype
      letI : DecidableEq S := Classical.decEq S
      let κ (a : S) := {i : Fin 1 // p i = a.val}
      let σ := Σ a : S, κ a
      ∃ (L R : Matrix.unitaryGroup σ ℂ) (W : ∀ a : S, Matrix (κ a) (κ a) ℂ),
        L.val * Matrix.blockDiagonal' W * R.valᵀ = 0 := by
  obtain ⟨p, L, R, W, _, hv, _⟩ := fermionic_bloch_messiah_global
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 (by simp) (by simp)
  exact ⟨p, L, R, W, by simpa using hv.symm⟩

end Coelestis.ManyBody
