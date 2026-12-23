import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# AN-12 · Gran plot for a strong acid titrated with a strong base

**Theory.** A volume `V₀` of a strong monoprotic acid of concentration `C_a` is titrated with a
strong base of concentration `C_b`; after adding a volume `v` of titrant the solution has total
volume `V₀ + v`. Before the equivalence point Gran (1952) plots `(V₀ + v)·10^(−pH)` against `v`:
the points lie on a straight line of slope `−C_b` that meets the axis at the equivalence volume
`V_eq = C_a V₀ / C_b`.

**Setting and assumptions.** Ideal solution (activities equal concentrations, so `h = 10^(−pH)`
is the hydronium concentration); complete dissociation of acid and base; volumes are additive,
so the dilution factors are `V₀/(V₀ + v)` and `v/(V₀ + v)`; water autoprotolysis with ion product
`K_w`. The only chemistry used is the exact charge balance
`h + C_b v/(V₀ + v) = C_a V₀/(V₀ + v) + K_w/h`, taken as the hypothesis `hCharge`.

**Version.** Exact version with dilution. The corrected Gran function
`(V₀ + v)(10^(−pH) − K_w 10^(pH))` equals `C_b (V_eq − v)` exactly, at every point of the titration.
The plain Gran function `(V₀ + v) 10^(−pH)` exceeds this line by the hydroxide term
`(V₀ + v) K_w 10^(pH)`, so it is exactly linear when hydroxide is neglected (`K_w = 0`), the
textbook approximation valid well before the equivalence point.

**Proof sketch.** Multiply the charge balance by `V₀ + v > 0` and use `K_w / 10^(−pH) = K_w 10^(pH)`.

**Not covered.** Activity coefficients and ionic-strength corrections, weak acids or bases
(Gran functions for Henderson–Hasselbalch regions), the branch after equivalence
(`(V₀ + v) 10^(pH − pK_w)`), electrode calibration and least-squares fitting of the line.

Direction 25 (analytical chemistry). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Analytical

/-- Equivalence volume `V_eq = C_a V₀ / C_b` of a strong acid titrated with a strong base. -/
noncomputable def granEquivalenceVolume (Ca V0 Cb : ℝ) : ℝ :=
  Ca * V0 / Cb

/-- Gran function `(V₀ + v) 10^(−pH)` before the equivalence point. -/
noncomputable def granFunction (V0 v pH : ℝ) : ℝ :=
  (V0 + v) * (10 : ℝ) ^ (-pH)

/-- Exact charge balance after adding volume `v` of strong base (concentration `C_b`) to volume
`V₀` of strong acid (concentration `C_a`), with ideal activities and additive volumes:
`[H⁺] + [Na⁺] = [Cl⁻] + [OH⁻]`, `[H⁺] = 10^(−pH)`, `[OH⁻] = K_w / [H⁺]`. -/
def StrongTitrationChargeBalance (V0 Ca Cb Kw v pH : ℝ) : Prop :=
  (10 : ℝ) ^ (-pH) + Cb * v / (V0 + v) = Ca * V0 / (V0 + v) + Kw / (10 : ℝ) ^ (-pH)

private lemma ten_rpow_neg_mul (pH : ℝ) : (10 : ℝ) ^ (-pH) * (10 : ℝ) ^ pH = 1 := by
  rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]

/-- **Exact corrected Gran line.** Under the charge balance with dilution, the corrected Gran
function `(V₀ + v)(10^(−pH) − K_w 10^(pH))` equals `C_b (V_eq − v)`: it is affine in `v` with
slope `−C_b` and vanishes exactly at the equivalence volume. -/
theorem gran_corrected_line {V0 Ca Cb Kw v pH : ℝ} (hVol : 0 < V0 + v) (hCb : 0 < Cb)
    (hCharge : StrongTitrationChargeBalance V0 Ca Cb Kw v pH) :
    (V0 + v) * ((10 : ℝ) ^ (-pH) - Kw * (10 : ℝ) ^ pH) =
      Cb * (granEquivalenceVolume Ca V0 Cb - v) := by
  unfold StrongTitrationChargeBalance at hCharge
  unfold granEquivalenceVolume
  have hh : (10 : ℝ) ^ (-pH) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hinv : Kw / (10 : ℝ) ^ (-pH) = Kw * (10 : ℝ) ^ pH := by
    field_simp
    rw [mul_assoc, ten_rpow_neg_mul, mul_one]
  rw [hinv] at hCharge
  have hV : V0 + v ≠ 0 := hVol.ne'
  have hC : Cb ≠ 0 := hCb.ne'
  field_simp at hCharge
  field_simp
  linear_combination hCharge

/-- **Gran function decomposition.** Under the charge balance, the Gran function is the Gran line
`C_b (V_eq − v)` plus the hydroxide term `(V₀ + v) K_w 10^(pH)`. -/
theorem granFunction_eq_line_add {V0 Ca Cb Kw v pH : ℝ} (hVol : 0 < V0 + v) (hCb : 0 < Cb)
    (hCharge : StrongTitrationChargeBalance V0 Ca Cb Kw v pH) :
    granFunction V0 v pH =
      Cb * (granEquivalenceVolume Ca V0 Cb - v) + (V0 + v) * Kw * (10 : ℝ) ^ pH := by
  have h := gran_corrected_line hVol hCb hCharge
  unfold granFunction
  linear_combination h

/-- **Gran plot (hydroxide neglected).** If water autoprotolysis is neglected (`K_w = 0`), the
Gran function `(V₀ + v) 10^(−pH)` is exactly `C_b (V_eq − v)`; in particular it vanishes if and
only if `v = V_eq`. -/
theorem granFunction_linear_of_no_hydroxide {V0 Ca Cb Kw v pH : ℝ} (hVol : 0 < V0 + v)
    (hCb : 0 < Cb) (hNoOH : Kw = 0)
    (hCharge : StrongTitrationChargeBalance V0 Ca Cb Kw v pH) :
    granFunction V0 v pH = Cb * (granEquivalenceVolume Ca V0 Cb - v) ∧
      (granFunction V0 v pH = 0 ↔ v = granEquivalenceVolume Ca V0 Cb) := by
  have h := granFunction_eq_line_add hVol hCb hCharge
  rw [hNoOH, mul_zero, zero_mul, add_zero] at h
  refine ⟨h, ?_⟩
  rw [h, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h0 | h0)
    · exact absurd h0 hCb.ne'
    · exact h0.symm
  · intro h0
    exact Or.inr h0.symm

/-- **Gran function lies above the line.** With a nonnegative ion product, the Gran function is
never below the Gran line `C_b (V_eq − v)`; the excess is the hydroxide term. -/
theorem granFunction_ge_line {V0 Ca Cb Kw v pH : ℝ} (hVol : 0 < V0 + v) (hCb : 0 < Cb)
    (hKw : 0 ≤ Kw) (hCharge : StrongTitrationChargeBalance V0 Ca Cb Kw v pH) :
    Cb * (granEquivalenceVolume Ca V0 Cb - v) ≤ granFunction V0 v pH := by
  rw [granFunction_eq_line_add hVol hCb hCharge]
  have : 0 ≤ (V0 + v) * Kw * (10 : ℝ) ^ pH :=
    mul_nonneg (mul_nonneg hVol.le hKw) (Real.rpow_nonneg (by norm_num) _)
  linarith

end Coelestis.Analytical
