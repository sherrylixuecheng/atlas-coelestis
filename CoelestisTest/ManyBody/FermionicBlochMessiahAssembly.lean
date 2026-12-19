import Coelestis.ManyBody.FermionicBlochMessiahAssembly

/-! # MB-19 · The pure-hole canonical sector -/

open Matrix
open scoped Matrix
namespace Coelestis.ManyBody

example :
    ∃ (L R : Matrix.unitaryGroup (Fin 1) ℂ),
      L.valᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * (R.valᴴ)ᵀ = 1 := by
  obtain ⟨L, R, p, hD, _, _, _, hzero, _⟩ := fermionic_bloch_messiah_assembly
    (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 (by simp) (by simp)
  have hP : Matrix.diagonal (fun i => (p i : ℂ)) = 0 := by
    let D := Matrix.diagonal (fun i => (p i : ℂ))
    change D = 0
    calc
      D = L.valᴴ * (L.val * D * R.valᴴ) * R.val := by
        symm
        have hL : L.valᴴ * L.val = 1 := L.property.1
        have hR : R.valᴴ * R.val = 1 := R.property.1
        rw [← Matrix.mul_assoc L.valᴴ (L.val * D), ← Matrix.mul_assoc L.valᴴ L.val,
          hL, Matrix.one_mul, Matrix.mul_assoc D R.valᴴ R.val,
          hR, Matrix.mul_one]
      _ = 0 := by rw [← hD, Matrix.mul_zero, Matrix.zero_mul]
  have hp (i : Fin 1) : p i = 0 := by
    have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M i i) hP
    simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at h
    exact_mod_cast h
  exact ⟨L, R, Matrix.ext fun i j => hzero i j (hp i)⟩

end Coelestis.ManyBody
