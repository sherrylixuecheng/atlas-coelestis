import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RT-08 · Kramers escape rate in the spatial-diffusion regime

Kramers (1940), §5, equation (25), in angular-frequency notation. The well and the
barrier are treated as harmonic to leading order. The well angular frequency is `ωWell`
and `ωBarrier` is the positive frequency obtained from the magnitude of the inverted
barrier curvature (both curvatures are divided by mass). The friction per mass is `γ`,
inverse thermal energy is `β = 1/(k_B T)`, and the barrier height is `ΔU`.

The linearized barrier equations are `q' = v` and `v' = ωBarrier² q − γ v`.
Their growing mode has positive rate `λ` satisfying `λ(λ + γ) = ωBarrier²`.
The continuum flux-over-population calculation is assumed through its harmonic
formula: the rate equals the one-way thermal crossing rate times
`√(λ/(λ + γ))`. Completing the square gives the unique positive root,
and the root equation reduces the square-root transmission factor to `λ/ωBarrier`.
Rationalizing the root and sending inverse friction to zero gives the overdamped limit.

The quasi-stationary boundary conditions and harmonic evaluation of the continuum
integrals, the error in the high-barrier approximation, and low-friction energy
diffusion and turnover are outside this model.
-/

namespace Coelestis.RateTheory

open Filter Topology

/-- The unstable angular frequency of the linearized damped inverted oscillator. -/
noncomputable def kramersReactiveFrequency (ωBarrier γ : ℝ) : ℝ :=
  Real.sqrt ((γ / 2) ^ 2 + ωBarrier ^ 2) - γ / 2

/-- The one-way thermal crossing rate in the harmonic approximation at the well. -/
noncomputable def kramersThermalRate (ωWell β ΔU : ℝ) : ℝ :=
  (ωWell / (2 * Real.pi)) * Real.exp (-(β * ΔU))

/-- The spatial-diffusion approximation to the escape rate. -/
noncomputable def kramersEscapeRate (ωWell ωBarrier γ β ΔU : ℝ) : ℝ :=
  (kramersReactiveFrequency ωBarrier γ / ωBarrier) * kramersThermalRate ωWell β ΔU

/-- The characteristic equation of the inverted barrier has exactly one positive root. -/
theorem kramersReactiveFrequency_iff (ωBarrier γ reactive : ℝ)
    (hBarrier : 0 < ωBarrier) (hFriction : 0 ≤ γ) :
    (0 < reactive ∧ reactive * (reactive + γ) = ωBarrier ^ 2) ↔ reactive = kramersReactiveFrequency ωBarrier γ := by
  have hRadicand : 0 ≤ (γ / 2) ^ 2 + ωBarrier ^ 2 := by positivity
  unfold kramersReactiveFrequency
  constructor
  · rintro ⟨hGrowing, hCharacteristic⟩
    have hSquare : Real.sqrt ((γ / 2) ^ 2 + ωBarrier ^ 2) = reactive + γ / 2 :=
      (Real.sqrt_eq_iff_eq_sq hRadicand (by positivity)).2 (by nlinarith)
    linarith
  · rintro rfl
    have hSqrt := Real.sq_sqrt hRadicand
    have hStrict : γ / 2 < Real.sqrt ((γ / 2) ^ 2 + ωBarrier ^ 2) := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg (γ / 2))
        (show (γ / 2) ^ 2 < (γ / 2) ^ 2 + ωBarrier ^ 2 by nlinarith [sq_pos_of_pos hBarrier])
      rwa [Real.sqrt_sq (by positivity)] at h
    exact ⟨sub_pos.mpr hStrict, by nlinarith⟩

/-- The assumed harmonic flux-over-population formula gives Kramers' explicit rate. -/
theorem kramersEscapeRate_eq_of_flux (ωWell ωBarrier γ β ΔU reactive rate : ℝ)
    (hBarrier : 0 < ωBarrier) (hFriction : 0 ≤ γ) (hGrowing : 0 < reactive)
    (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2)
    (hFlux : rate = Real.sqrt (reactive / (reactive + γ)) * kramersThermalRate ωWell β ΔU) :
    rate = kramersEscapeRate ωWell ωBarrier γ β ΔU := by
  have hRoot := (kramersReactiveFrequency_iff ωBarrier γ reactive hBarrier hFriction).1
    ⟨hGrowing, hCharacteristic⟩
  have hDenom : 0 < reactive + γ := by positivity
  have hTransmission : Real.sqrt (reactive / (reactive + γ)) = reactive / ωBarrier := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    apply (div_eq_iff hDenom.ne').2
    calc
      reactive = reactive * (ωBarrier ^ 2 / ωBarrier ^ 2) := by simp [hBarrier.ne']
      _ = (reactive / ωBarrier) ^ 2 * (reactive + γ) := by
        field_simp
        exact hCharacteristic.symm
  rw [hFlux, hTransmission, hRoot, kramersEscapeRate]

/-- As friction tends to infinity, the rate times friction tends to
the well-barrier frequency prefactor times the thermal exponential. -/
theorem kramersEscapeRate_overdamped (ωWell ωBarrier β ΔU : ℝ) (hBarrier : 0 < ωBarrier) :
    Tendsto (fun γ => γ * kramersEscapeRate ωWell ωBarrier γ β ΔU) atTop
      (𝓝 (ωBarrier * kramersThermalRate ωWell β ΔU)) := by
  have hDenomLimit : Tendsto (fun γ : ℝ =>
      Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) + 1 / 2) atTop (𝓝 1) := by
    have hRatio : Tendsto (fun γ : ℝ => ωBarrier / γ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).add (hRatio.pow 2)).sqrt.add_const (1 / 2)
    have hHalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      norm_num
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, hHalf,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] using h
  have hLimit := ((tendsto_const_nhds (x := ωBarrier)).div hDenomLimit one_ne_zero).mul_const
    (kramersThermalRate ωWell β ΔU)
  simp only [div_one] at hLimit
  refine hLimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
  have hScale : Real.sqrt ((γ / 2) ^ 2 + ωBarrier ^ 2) =
      γ * Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) := by
    calc
      Real.sqrt ((γ / 2) ^ 2 + ωBarrier ^ 2) =
          Real.sqrt (γ ^ 2 * (1 / 4 + (ωBarrier / γ) ^ 2)) := by
        congr 1
        field_simp
        ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]
  have hFrequency := (kramersReactiveFrequency_iff ωBarrier γ
    (kramersReactiveFrequency ωBarrier γ) hBarrier hγ.le).2 rfl
  have hPositive : 0 < Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) + 1 / 2 := by positivity
  have hFrequencyScaled :
      γ * kramersReactiveFrequency ωBarrier γ =
        ωBarrier ^ 2 / (Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) + 1 / 2) := by
    apply (eq_div_iff hPositive.ne').2
    have hScaleFrequency : kramersReactiveFrequency ωBarrier γ + γ =
        γ * (Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) + 1 / 2) := by
      rw [kramersReactiveFrequency, hScale]
      ring
    rw [mul_comm γ _, mul_assoc, ← hScaleFrequency]
    exact hFrequency.2
  unfold kramersEscapeRate
  rw [← mul_assoc, ← mul_div_assoc, hFrequencyScaled]
  change ωBarrier / (Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) + 1 / 2) * _ =
    (ωBarrier ^ 2 / (Real.sqrt (1 / 4 + (ωBarrier / γ) ^ 2) + 1 / 2) / ωBarrier) * _
  congr 1
  field_simp [hBarrier.ne', hPositive.ne']

end Coelestis.RateTheory
