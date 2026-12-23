import Coelestis.Environmental.KohlerActivation

/-!
# Tests for EG-07 · Köhler theory of cloud-droplet activation

1. **The hypotheses can hold together** (the statements are not vacuous):
   * the Kelvin–Raoult hypothesis of `log_kohlerSaturation_eq` defines `p`, so it holds for any
     admissible data, in particular for water-like values;
   * for the activation theorem, take `A = 3`, `B = 1`, `S = S_c + 1` and the droplet `r(t) = t + 1`,
     with growth coefficient `D(t) = (t + 1) / (S - S_eq(t + 1))`; then `D(t) ≥ 1 / S > 0` and
     `r dr/dt = D (S - S_eq(r))` holds exactly.
2. **Known answers**: for `A = 3`, `B = 1` the critical radius is `r_c = √1 = 1` and the critical
   log-supersaturation is `√(4 · 27 / 27) = 2`, which agrees with `ln S(1) = 3 - 1 = 2`; and with no
   solute (`n_s = 0`) the Köhler equation reduces to the pure Kelvin law `ln S = A / r`.
-/

namespace Coelestis.Environmental.Test

open Real Set Filter Topology
open ChemPaperLib.Thermodynamics.IdealSolutionMixing (moleFraction)

/-- Test 2a: `r_c = 1` for `A = 3`, `B = 1`. -/
example : kohlerCriticalRadius 3 1 = 1 := by
  unfold kohlerCriticalRadius; norm_num

/-- Test 2b: `ln S_c = 2` for `A = 3`, `B = 1`. -/
example : kohlerCriticalLogSaturation 3 1 = 2 := by
  unfold kohlerCriticalLogSaturation
  rw [show (4 * (3 : ℝ) ^ 3 / (27 * 1)) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Test 2c: the curve at `r = 1` equals the critical value, consistent with the theorem. -/
example : kohlerLogSaturation 3 1 1 = 2 := by
  unfold kohlerLogSaturation; norm_num

example : kohlerLogSaturation 3 1 (kohlerCriticalRadius 3 1) = 2 := by
  rw [kohlerLogSaturation_criticalRadius (by norm_num) (by norm_num)]
  unfold kohlerCriticalLogSaturation
  rw [show (4 * (3 : ℝ) ^ 3 / (27 * 1)) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Test 2d: at `r = 2` the curve is below the maximum: `3/2 - 1/8 < 2`. -/
example : kohlerLogSaturation 3 1 2 < kohlerLogSaturation 3 1 1 := by
  have h := kohlerLogSaturation_lt_critical (A := 3) (B := 1) (r := 2) (by norm_num) (by norm_num)
    (by norm_num) (by unfold kohlerCriticalRadius; norm_num)
  have hc : kohlerCriticalRadius 3 1 = 1 := by unfold kohlerCriticalRadius; norm_num
  rwa [hc] at h

/-- Test 2e: no solute gives the pure Kelvin law `ln S = A / r`. -/
example {p₀ γ Vm R T r : ℝ} (hp₀ : 0 < p₀) (hVm : 0 < Vm) (hr : 0 < r) :
    log (moleFraction ![dropletWaterAmount Vm r, 0] 0 *
      Stoodfast.Physics.Thermo.kelvinPressure p₀ γ Vm r R T / p₀) = kohlerA γ Vm R T / r := by
  rw [log_kohlerSaturation_eq hp₀ hVm le_rfl hr rfl]
  simp [kohlerB]

/-- Test 1a: the Kelvin–Raoult hypothesis is satisfiable (it defines `p`), with water-like data. -/
example : ∃ p : ℝ, p = moleFraction ![dropletWaterAmount 1.8e-5 1e-7, 1e-18] 0 *
    Stoodfast.Physics.Thermo.kelvinPressure 2339 0.072 1.8e-5 1e-7 8.314 293 := ⟨_, rfl⟩

/-- Test 1b: the hypotheses of the activation theorem hold together for `r(t) = t + 1`. -/
example : ∃ (S D0 : ℝ) (r D : ℝ → ℝ),
    exp (kohlerCriticalLogSaturation 3 1) < S ∧ 0 < D0 ∧ (∀ t, 0 ≤ t → D0 ≤ D t) ∧
    (∀ t, 0 ≤ t → 0 < r t) ∧
    (∀ t, 0 ≤ t → HasDerivAt r (D t * (S - exp (kohlerLogSaturation 3 1 (r t))) / r t) t) := by
  set Sc := exp (kohlerCriticalLogSaturation 3 1)
  set S := Sc + 1
  have hS0 : 0 < S := by positivity
  have hgap : ∀ t, 0 ≤ t → 0 < S - exp (kohlerLogSaturation 3 1 (t + 1)) := by
    intro t ht
    have : exp (kohlerLogSaturation 3 1 (t + 1)) ≤ Sc := by
      by_cases h : t + 1 = kohlerCriticalRadius 3 1
      · rw [h, kohlerLogSaturation_criticalRadius (by norm_num) (by norm_num)]
      · exact (kohlerSaturation_lt_critical (by norm_num) (by norm_num) (by linarith) h).le
    linarith
  refine ⟨S, 1 / S, fun t => t + 1,
    fun t => (t + 1) / (S - exp (kohlerLogSaturation 3 1 (t + 1))),
    by linarith, by positivity, ?_, fun t ht => by linarith, ?_⟩
  · intro t ht
    have hg := hgap t ht
    have hle : S - exp (kohlerLogSaturation 3 1 (t + 1)) ≤ S := by linarith [exp_pos (kohlerLogSaturation 3 1 (t + 1))]
    rw [div_le_div_iff₀ hS0 hg]
    nlinarith
  · intro t ht
    have hg := (hgap t ht).ne'
    have ht1 : t + 1 ≠ 0 := by linarith
    have h := (hasDerivAt_id t).add_const 1
    convert h using 1
    simp only [id]
    field_simp

/-- Test 1c: consequently such a droplet grows without bound (here obvious, `r(t) = t + 1`). -/
example : Tendsto (fun t : ℝ => t + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id

end Coelestis.Environmental.Test
