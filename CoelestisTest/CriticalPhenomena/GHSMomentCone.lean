import Coelestis.CriticalPhenomena.GHSMomentCone

/-! # CP-20 · The GHS moment cone on two sites

Witnesses (W): on two sites, the odd mixed monomial `T(q₀) U(q₁)` is moment-positive, and the
interacting weight `T(q₀) U(q₁) exp(T(q₀) T(q₁))` (a ferromagnetic bond between the
replica sums) preserves the cone, so its total sum is nonnegative — a sign that is not
visible termwise, since `T U` takes both signs.

Known answers (K): `T` and `U` are local powers, while `-T` is not (at the all-up cell
`T = 4`, `U = V = W = 0`, so every local power is `≥ 0` there); and the single-cell second
moment is `∑_q T(q)² = 16 · 4 = 64`.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

private theorem ghsT_local : ghsLocalPower ghsT := ⟨1, 0, 0, 0, fun _ => by simp⟩

private theorem ghsU_local : ghsLocalPower ghsU := ⟨0, 1, 0, 0, fun _ => by simp⟩

-- Known answer: the local-power class is not closed under negation.
example : ¬ ghsLocalPower (fun q => -ghsT q) := by
  rintro ⟨i, j, k, l, h⟩
  have hT : ghsT (true, true, true, true) = 4 := by norm_num [ghsT, ghsSpin]
  have hnn : 0 ≤ ghsT (true, true, true, true) ^ i * ghsU (true, true, true, true) ^ j *
      ghsV (true, true, true, true) ^ k * ghsW (true, true, true, true) ^ l := by
    have hU : ghsU (true, true, true, true) = 0 := by norm_num [ghsU, ghsSpin]
    have hV : ghsV (true, true, true, true) = 0 := by norm_num [ghsV, ghsSpin]
    have hW : ghsW (true, true, true, true) = 0 := by norm_num [ghsW, ghsSpin]
    rw [hT, hU, hV, hW]
    positivity
  have hneg : -ghsT (true, true, true, true) < 0 := by rw [hT]; norm_num
  have hq' := h (true, true, true, true)
  simp only at hq'
  linarith

-- Known answer: the single-cell second moment of the replica sum.
example : ∑ q : GHSCell, ghsT q ^ 2 = 64 := by
  simp [Fintype.sum_prod_type, ghsT, ghsSpin]
  norm_num

-- Witness: an odd mixed monomial over two sites is moment-positive.
example : ghsPositive (V := Fin 2) (fun q => ghsT (q 0) * (ghsU (q 1) * 1)) :=
  ghs_site 0 ghsT ghsT_local _ (ghs_site 1 ghsU ghsU_local _ ghs_positive_one)

-- Witness: the ferromagnetically coupled weight has a nonnegative total.
example : 0 ≤ ∑ q : Fin 2 → GHSCell,
    ghsT (q 0) * ghsU (q 1) * Real.exp (ghsT (q 0) * ghsT (q 1)) :=
  ghs_sum_nonneg (ghs_mul (ghs_mul (ghs_site 0 ghsT ghsT_local) (ghs_site 1 ghsU ghsU_local))
    (ghs_exp (ghs_mul (ghs_site 0 ghsT ghsT_local) (ghs_site 1 ghsT ghsT_local))))

end Coelestis.CriticalPhenomena
