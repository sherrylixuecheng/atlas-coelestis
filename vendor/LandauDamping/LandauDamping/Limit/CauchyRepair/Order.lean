import LandauDamping.Limit.Classes

/-!
# One Sobolev order dominates a lower one

`thm:P15a-uniqueness`' class `𝒰` asks for **one** order of Sobolev regularity above `q_0`
(`xlowNorm P (q_0+1) ≤ M`), and the assembly then needs facts at both orders: the streaming
bracket `𝒟ₜ` spends the extra order (`Limit.sobolevNormQ_dtMoment_le`), while every product
estimate and every Cauchy–Schwarz runs at `q_0`. So the class must not carry its size and
finiteness data twice — the order-`q_0` half has to be *derived*.

That derivation is one line of monotonicity: `1 ≤ ⟨k,η⟩`, so `⟨k,η⟩^{q} ≤ ⟨k,η⟩^{q'}` whenever
`q ≤ q'` (`CylinderFourier.mixedBracket_rpow_le_rpow`, which needs no sign condition on `q`), and
`CylinderFourier.weightedCoeffSq_mono_weight` transports it to the functional. The two real-valued
consequences carry a finiteness hypothesis on the **dominating** side, as every comparison in
`Limit/Classes.lean` does, because `sobolevNormQ` is a `toReal`.

## Interval and regime

No `t`, no field, no profile: every `d`, every pair of real orders `q ≤ q'`, every coefficient
field. `xlowNorm_mono_exponent` needs finiteness only on the multi-indices its sum ranges over.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D): helpers with no source label —
the bookkeeping behind item 41's phrase "one order of Sobolev regularity above `q_0`".
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- **The weighted coefficient square is monotone in the Sobolev order.** No sign condition on
either order: `1 ≤ ⟨k,η⟩` is what makes the exponent comparison work, not positivity of the
exponents. -/
theorem weightedCoeffSq_sobolevWeight_mono {q q' : ℝ} (hq : q ≤ q')
    (a : CoeffIndex d d → ℂ) :
    weightedCoeffSq (sobolevWeight q) a ≤ weightedCoeffSq (sobolevWeight q') a :=
  weightedCoeffSq_mono_weight (fun k η => by
    rw [sobolevWeight_apply, sobolevWeight_apply]
    exact mixedBracket_rpow_le_rpow hq k η) a

/-- **Finiteness descends to a lower order.** -/
theorem weightedCoeffSq_ne_top_of_exponent_le {q q' : ℝ} (hq : q ≤ q')
    (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevWeight q') a ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) a ≠ ⊤ :=
  ne_top_of_le_ne_top hfin (weightedCoeffSq_sobolevWeight_mono hq a)

/-- **The Sobolev norm is monotone in the order**, given finiteness at the higher order.

`hfin` sits on the dominating side and is genuinely needed: without it the right-hand side would
read its junk value `0` while the left-hand side is positive. -/
theorem sobolevNormQ_mono_exponent {q q' : ℝ} (hq : q ≤ q') (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq (sobolevWeight q') a ≠ ⊤) :
    sobolevNormQ q a ≤ sobolevNormQ q' a := by
  rw [sobolevNormQ, sobolevNormQ]
  exact Real.sqrt_le_sqrt
    (ENNReal.toReal_mono hfin (weightedCoeffSq_sobolevWeight_mono hq a))

/-- **`X_low` is monotone in the order**, given finiteness at the higher order on the
multi-indices the sum ranges over. -/
theorem xlowNorm_mono_exponent (P : LDParameters d) {q q' : ℝ} (hq : q ≤ q')
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q') (a α) ≠ ⊤) :
    xlowNorm P q a ≤ xlowNorm P q' a := by
  rw [xlowNorm_def, xlowNorm_def]
  exact Finset.sum_le_sum fun α hα => sobolevNormQ_mono_exponent hq (a α) (hfin α hα)

end

end Limit

end LandauDamping
