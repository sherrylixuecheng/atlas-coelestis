import LandauDamping.Gevrey.BootstrapQuantities
import LandauDamping.Gevrey.Nonlinear.Constants

/-!
# `lem:P09-QE` at the coefficient carrier — the two comparisons between `𝖤` and `𝖰`

`eq:P09-QE` is the pair of inequalities `𝖰 ≤ 𝖤² ≤ N_m·𝖰` between the *sum* of the α-wise norms
(`𝖤`, which is what `Ener_ε` is built from) and the *sum of their squares* (`𝖰`, which is what the
energy identity controls). Both directions are used, and neither implies the other:

* `𝖰 ≤ 𝖤²` converts the initial datum (`𝖰(0) ≤ 𝖤(0)² ≤ ε₀²`);
* `𝖤² ≤ N_m·𝖰` returns from the energy identity to `Ener_ε`.

## Two carriers, two statements

The repository carries `𝖤` and `𝖰` on **two different carriers** and they are not the same Lean
statement:

* the `mixedL2`/`CylinderL2` carrier of P08's estimate — `Nonlinear.sumMixedL2`,
  `Nonlinear.sumMixedL2Sq`, where the pair is `Nonlinear.sumMixedL2Sq_le_sumMixedL2_sq` and
  `Nonlinear.sumMixedL2_sq_le` (`Gevrey/Nonlinear/VelocityWeight.lean`);
* the `gevreyNormB`/`weightedCoeffSq` carrier of P07's estimate and of `Ener_ε` — which is what
  this module states.

Relating the two carriers is register entry `MATH-P09-carrier-seam` and is **not** done here.
This module supplies the `gevreyNormB` half, which is the one `Ener_ε` is definitionally built
from and hence the one the P09 instantiation consumes.

## `N_m` is used only as a cardinality

Exactly as `rem:P09-Nm` and `Nonlinear.Nm`'s own docstring require: the closed form
`N_m = binom(m+d, d)` is never used (`MATH-P08-Nmchoose` stays avoided). Only
`(multiIndexLeDeg d m).card` enters, through Mathlib's `sq_sum_le_card_mul_sum_sq`.
-/

namespace LandauDamping.EnergyBootstrap

open CylinderFourier MultiIndex

variable {d : ℕ}

/-- `1 ≤ N_m` as a real number — the shape `EnergyScalars.hNm` asks for. From `Nm_pos`, i.e. from
the index set being nonempty (the zero multi-index is always in it). -/
theorem one_le_Nm_cast (d m : ℕ) : (1 : ℝ) ≤ (Nonlinear.Nm d m : ℝ) := by
  have h : 1 ≤ Nonlinear.Nm d m := Nonlinear.Nm_pos d m
  exact_mod_cast h

/-- **`lem:P09-QE`, left half, at the `gevreyNormB` carrier — `𝖰 ≤ 𝖤²`.**

    ∑_{|α| ≤ ⌊m⌋₊} 𝖡-norm(a α)² ≤ (∑_{|α| ≤ ⌊m⌋₊} 𝖡-norm(a α))² .

Expanding the square of the sum produces every square plus the nonnegative cross terms; no `N_m`
appears in this direction. Interval/regime: every `P`, every real time `t` (no `t ∈ [0,T]`
restriction is needed — the inequality is pointwise in `t`) and every coefficient family `a`.
Totality comes from `gevreyNormB` being a `Real.sqrt` of a `toReal`, hence unconditionally
nonnegative. -/
theorem sum_gevreyNormB_sq_le (P : LDParameters d) (t : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (a α) ^ 2)
      ≤ (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (a α)) ^ 2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => gevreyNormB_nonneg P t (a α)

/-- **`lem:P09-QE`, right half, at the `gevreyNormB` carrier — `𝖤² ≤ N_m·𝖰`.**

    (∑_{|α| ≤ ⌊m⌋₊} 𝖡-norm(a α))² ≤ N_m · ∑_{|α| ≤ ⌊m⌋₊} 𝖡-norm(a α)² .

Cauchy–Schwarz on the counting measure of `{|α| ≤ ⌊m⌋₊}`, i.e. Mathlib's
`sq_sum_le_card_mul_sum_sq`; `N_m` enters as `(multiIndexLeDeg d ⌊m⌋₊).card` and nothing more.
Same regime as `sum_gevreyNormB_sq_le`. -/
theorem sq_sum_gevreyNormB_le (P : LDParameters d) (t : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (a α)) ^ 2
      ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ)
          * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), gevreyNormB P t (a α) ^ 2 := by
  rw [Nonlinear.Nm]
  exact sq_sum_le_card_mul_sum_sq

end LandauDamping.EnergyBootstrap
