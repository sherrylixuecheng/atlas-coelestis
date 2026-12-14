import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# MK-06 · Grain-boundary mobility from rate theory (proof)

Proofs of the statements in `CoelestisStatements/Microstructure/BoundaryMobility.lean`, under the
same names. Catalogue id MK-06.

**Proof sketch.** With `c = kB T` and `x = PΩ / 2c`, the two exponents are `−Q/c ± x`, so
`exp_add` and `sinh x = (eˣ − e⁻ˣ)/2` give `v(P) = 2δν e^{−Q/c} sinh x`. Then `v(0) = 0` from
`sinh 0 = 0`; strict monotonicity from `sinh` being strictly increasing and the positive
prefactor; the derivative at `0` by the chain rule with `cosh 0 = 1`, giving
`2δν e^{−Q/c} · Ω/2c = M`; and `M P = 2δν e^{−Q/c} x ≤ 2δν e^{−Q/c} sinh x` from `x ≤ sinh x`
for `x ≥ 0`.
-/

namespace Coelestis.Microstructure

/-- Net boundary velocity from forward and backward thermally activated jumps under pressure `P`:
`δν [e^{−(Q − PΩ/2)/kB T} − e^{−(Q + PΩ/2)/kB T}]`. -/
noncomputable def netVelocity (δ ν Q Ω kB T P : ℝ) : ℝ :=
  δ * ν * (Real.exp (-(Q - P * Ω / 2) / (kB * T)) - Real.exp (-(Q + P * Ω / 2) / (kB * T)))

/-- Rate-theory boundary mobility `M = δνΩ e^{−Q/kB T} / (kB T)`. -/
noncomputable def rateMobility (δ ν Q Ω kB T : ℝ) : ℝ :=
  δ * ν * Ω * Real.exp (-Q / (kB * T)) / (kB * T)

/-- The net velocity in `sinh` form: `v(P) = 2δν e^{−Q/kB T} sinh(PΩ / 2kB T)`. -/
theorem netVelocity_eq_sinh (δ ν Q Ω kB T P : ℝ) :
    netVelocity δ ν Q Ω kB T P =
      2 * δ * ν * Real.exp (-Q / (kB * T)) * Real.sinh (P * Ω / (2 * (kB * T))) := by
  unfold netVelocity
  have hplus : -(Q - P * Ω / 2) / (kB * T) = -Q / (kB * T) + P * Ω / (2 * (kB * T)) := by ring
  have hminus : -(Q + P * Ω / 2) / (kB * T) = -Q / (kB * T) + -(P * Ω / (2 * (kB * T))) := by
    ring
  rw [hplus, hminus, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-- No driving pressure, no net motion: `v(0) = 0`. -/
theorem netVelocity_zero (δ ν Q Ω kB T : ℝ) : netVelocity δ ν Q Ω kB T 0 = 0 := by
  simp [netVelocity]

/-- The net velocity is strictly increasing in the driving pressure. -/
theorem netVelocity_strictMono (δ ν Q Ω kB T : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (hΩ : 0 < Ω)
    (hkB : 0 < kB) (hT : 0 < T) :
    StrictMono (netVelocity δ ν Q Ω kB T) := by
  intro a b hab
  simp only [netVelocity_eq_sinh]
  have hc : 0 < 2 * (kB * T) := by positivity
  exact mul_lt_mul_of_pos_left
    (Real.sinh_strictMono (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab hΩ) hc))
    (by positivity)

/-- The rate-theory mobility is positive. -/
theorem rateMobility_pos (δ ν Q Ω kB T : ℝ) (hδ : 0 < δ) (hν : 0 < ν) (hΩ : 0 < Ω)
    (hkB : 0 < kB) (hT : 0 < T) :
    0 < rateMobility δ ν Q Ω kB T := by
  unfold rateMobility
  positivity

/-- **Turnbull mobility.** At zero pressure the net velocity has derivative `M`, so `v ≈ M P`
for small `P`. -/
theorem netVelocity_hasDerivAt_zero (δ ν Q Ω kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    HasDerivAt (netVelocity δ ν Q Ω kB T) (rateMobility δ ν Q Ω kB T) 0 := by
  have hfun : netVelocity δ ν Q Ω kB T =
      fun P => 2 * δ * ν * Real.exp (-Q / (kB * T)) * Real.sinh (P * Ω / (2 * (kB * T))) :=
    funext (netVelocity_eq_sinh δ ν Q Ω kB T)
  rw [hfun]
  have hin : HasDerivAt (fun P : ℝ => P * Ω / (2 * (kB * T))) (1 * Ω / (2 * (kB * T))) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const Ω).div_const _
  have hcomp := ((Real.hasDerivAt_sinh _).comp (0 : ℝ) hin).const_mul
    (2 * δ * ν * Real.exp (-Q / (kB * T)))
  refine hcomp.congr_deriv ?_
  have hkT : kB * T ≠ 0 := by positivity
  simp only [zero_mul, zero_div, Real.cosh_zero, rateMobility]
  field_simp

/-- For nonnegative pressure the linear law is a lower bound: `M P ≤ v(P)`. -/
theorem rateMobility_mul_le_netVelocity (δ ν Q Ω kB T P : ℝ) (hδ : 0 < δ) (hν : 0 < ν)
    (hΩ : 0 < Ω) (hkB : 0 < kB) (hT : 0 < T) (hP : 0 ≤ P) :
    rateMobility δ ν Q Ω kB T * P ≤ netVelocity δ ν Q Ω kB T P := by
  have hkT : kB * T ≠ 0 := by positivity
  have hlin : rateMobility δ ν Q Ω kB T * P =
      2 * δ * ν * Real.exp (-Q / (kB * T)) * (P * Ω / (2 * (kB * T))) := by
    unfold rateMobility
    field_simp
  rw [hlin, netVelocity_eq_sinh]
  exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr (by positivity)) (by positivity)

end Coelestis.Microstructure
