import Coelestis.Plasma.VlasovMomentBound

/-! # PL-33 · Moment growth bound for a linearly growing moment root

Witness: the moment root `U t = 1 + t` with `U' = 1` and the second moment `M = U²`
on `[0, 1]`. Its rate `M' = 2 U` meets `M' ≤ m A U^(m-1)` with `m = 2`, `A = 1`.
The module defines nothing, so there is no definition to evaluate; the sharp case
`A = 1` attains its bound (`U t = U 0 + A t`), and the loose constant `A = 2` gives `4 ≤ 9`
at `t = 1`.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Plasma

private theorem unitRoot_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
  (hasDerivAt_id t).const_add 1

-- Non-vacuity on the whole interval with the sharp rate constant `A = 1`.
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (1 + t) ^ 2 ≤ (1 + 0 + 1 * t) ^ 2 :=
  vlasov_moment_le_pow_of_rate 2 1 1 (fun t ↦ 1 + t) (fun _ ↦ 1)
    (by decide) (fun s hs ↦ show (0 : ℝ) < 1 + s by linarith [hs.1]) (fun s _ ↦ unitRoot_deriv s)
    (fun s _ ↦ by rw [((unitRoot_deriv s).fun_pow 2).deriv]; norm_num)
    t ht

-- A loose rate constant `A = 2` also qualifies and gives the larger bound `9`.
example : ((1 : ℝ) + 1) ^ 2 ≤ (1 + 0 + 2 * 1) ^ 2 :=
  vlasov_moment_le_pow_of_rate 2 2 1 (fun t ↦ 1 + t) (fun _ ↦ 1)
    (by decide) (fun s hs ↦ show (0 : ℝ) < 1 + s by linarith [hs.1]) (fun s _ ↦ unitRoot_deriv s)
    (fun s hs ↦ by
      rw [((unitRoot_deriv s).fun_pow 2).deriv]
      norm_num <;> linarith [hs.1])
    1 ⟨by norm_num, le_rfl⟩

end Coelestis.Plasma
