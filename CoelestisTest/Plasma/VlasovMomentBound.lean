import Coelestis.Plasma.VlasovMomentBound

set_option autoImplicit false

namespace Coelestis.Plasma

-- The moment of a unit-speed root saturates the bound on [0,1].
example : (4 : ℝ) ≤ 4 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
    (hasDerivAt_id t).const_add 1
  have h := vlasov_moment_le_pow_of_rate 2 1 1 (fun t ↦ 1 + t) (fun _ ↦ 1)
    (by decide) (fun t ht ↦ by linarith [ht.1]) (fun t _ ↦ hd t)
    (fun t _ ↦ by rw [((hd t).fun_pow 2).deriv]; norm_num)
    1 ⟨by norm_num, le_rfl⟩
  convert h using 1 <;> norm_num

end Coelestis.Plasma
