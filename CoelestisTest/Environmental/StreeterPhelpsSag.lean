import Coelestis.Environmental.StreeterPhelpsSag

set_option autoImplicit false

namespace Coelestis.Environmental

/-! Non-vacuity: the sag hypotheses hold together, for `r > k` and for `r < k`. -/

example : 0 < streeterPhelpsCriticalTime 1 2 1 0 :=
  streeterPhelpsCriticalTime_pos one_pos two_pos one_pos le_rfl (by norm_num) (by norm_num)

example : 0 < streeterPhelpsCriticalTime 2 1 1 0 :=
  streeterPhelpsCriticalTime_pos two_pos one_pos one_pos le_rfl (by norm_num) (by norm_num)

/-! The no-sag branch is also inhabited: `k L = 1 ≤ 2 = r D₀`. -/

example : StrictAntiOn (Englib.River.deficit 1 2 1 1) (Set.Ici 0) :=
  deficit_strictAntiOn_of_le one_pos one_pos (by norm_num) (by norm_num)

/-! Known answer: `k = 1`, `r = 2`, `L = 1`, `D₀ = 0` give `t_c = ln 2` and
`D(t_c) = (1/2) e^{−ln 2} = 1/4` (directly: `e^{−ln 2} − e^{−2 ln 2} = 1/2 − 1/4`). -/

example : streeterPhelpsCriticalTime 1 2 1 0 = Real.log 2 := by
  unfold streeterPhelpsCriticalTime
  norm_num

example : Englib.River.deficit 1 2 1 0 (Real.log 2) = 1 / 4 := by
  have h := deficit_criticalTime (k := 1) (r := 2) (L := 1) (D₀ := 0)
    one_pos two_pos one_pos le_rfl (by norm_num) (by norm_num)
  have htc : streeterPhelpsCriticalTime 1 2 1 0 = Real.log 2 := by
    unfold streeterPhelpsCriticalTime
    norm_num
  have hx : Real.exp (-(1 * Real.log 2)) = 1 / 2 := by
    rw [one_mul, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [htc] at h
  rw [h, hx]
  norm_num

end Coelestis.Environmental
