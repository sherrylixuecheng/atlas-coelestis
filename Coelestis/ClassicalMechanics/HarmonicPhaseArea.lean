import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-!
# Phase-space area and action-angle variables of the harmonic oscillator (CM-16 extension)

Theory: for the one-dimensional harmonic oscillator `H(q, p) = p²/(2m) + mω²q²/2`, the
region of phase space below energy `E > 0` is the interior of an ellipse of area
`2πE/ω`. The action variable `J = (area)/(2π) = (1/2π)∮ p dq` therefore equals `E/ω`, the
Hamiltonian is `H = ωJ`, and the angle `θ` conjugate to `J` has Poisson bracket
`{θ, J} = 1`.

Setting and assumptions: phase plane `ℝ × ℝ` with points `(q, p)` and Lebesgue measure
(the product of the Lebesgue measures on the two axes); mass `m > 0` and angular
frequency `ω > 0` (only `m ω ≠ 0` for the bracket); energy `E > 0` for the area.
The action is the function `J(q, p) = (p²/(mω) + mωq²)/2`. The angle is
`θ(q, p) = arctan(-p/(mωq))`, the branch of the CM-41 chart angle
(`q ∝ cos θ`, `p ∝ -sin θ`) on the half-planes `q ≠ 0`; the bracket is evaluated there.

Version: the strict region `{H < E}` is used, so the area is computed with
`volume_regionBetween_eq_integral` (the closed region has the same area, not stated here).
The bracket is the coordinate Poisson bracket
`∂θ/∂q ∂J/∂p - ∂θ/∂p ∂J/∂q`. The inverse statement, unit Jacobian of the chart
`(θ, J) ↦ (q, p)` and the orbit integral `∮ p dq = 2πJ`, is CM-41.

Proof sketch: `H < E` iff `|p| < √(2mE - m²ω²q²)`, which forces `|q| < a = √(2E/(mω²))`,
so the region lies between the graphs `±√(2mE - m²ω²q²)` over `[-a, a]`. The area
integral `2√(2mE) ∫_{-a}^{a} √(1 - (q/a)²) dq` is `2√(2mE) · aπ/2 = 2πE/ω` by
`integral_sqrt_one_sub_sq`. The bracket is a direct derivative computation.

Not covered: the closed region and the energy shell itself (measure zero), the global
angle on the whole punctured plane (branch at `q = 0`), the canonical chart and orbit
integral (CM-41), and anharmonic oscillators.
Catalogue id: CM-16 (new local extension; parent unchanged). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- The phase-space region `{(q, p) : p²/(2m) + mω²q²/2 < E}` below energy `E`. -/
def harmonicEnergyRegion (m ω E : ℝ) : Set (ℝ × ℝ) :=
  {z | z.2 ^ 2 / (2 * m) + m * ω ^ 2 * z.1 ^ 2 / 2 < E}

/-- The action variable `J(q, p) = (p²/(mω) + mωq²)/2` of the harmonic oscillator. -/
noncomputable def harmonicAction (m ω q p : ℝ) : ℝ :=
  (p ^ 2 / (m * ω) + m * ω * q ^ 2) / 2

/-- The angle variable `θ(q, p) = arctan(-p/(mωq))`, on the half-planes `q ≠ 0`. -/
noncomputable def harmonicAngle (m ω q p : ℝ) : ℝ :=
  Real.arctan (-p / (m * ω * q))

private lemma mem_region_iff {m ω E : ℝ} (hm : 0 < m) (q p : ℝ) :
    (q, p) ∈ harmonicEnergyRegion m ω E ↔ p ^ 2 < 2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2 := by
  show p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2 < E ↔ _
  have hid : p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2
      = (p ^ 2 + m ^ 2 * ω ^ 2 * q ^ 2) / (2 * m) := by
    rw [div_add_div _ _ (by positivity) (by norm_num),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hid, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The Hamiltonian is the frequency times the action: `H(q, p) = ω J(q, p)`. -/
theorem harmonic_hamiltonian_eq_freq_mul_action {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0)
    (q p : ℝ) :
    p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2 = ω * harmonicAction m ω q p := by
  unfold harmonicAction
  field_simp

/-- Area of the energy ellipse: the region `H < E` has Lebesgue measure `2πE/ω`. -/
theorem harmonic_energy_region_volume {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    MeasureTheory.volume (harmonicEnergyRegion m ω E)
      = ENNReal.ofReal (2 * Real.pi * E / ω) := by
  have hA : 0 < 2 * E / (m * ω ^ 2) := by positivity
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = Real.sqrt (2 * E / (m * ω ^ 2)) := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [ha_def]
    exact Real.sqrt_pos.mpr hA
  have ha2 : a ^ 2 = 2 * E / (m * ω ^ 2) := by
    rw [ha_def, Real.sq_sqrt hA.le]
  have hset : harmonicEnergyRegion m ω E = regionBetween
      (fun q => -Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2))
      (fun q => Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2)) (Set.Icc (-a) a) := by
    ext ⟨q, p⟩
    rw [mem_region_iff hm]
    simp only [regionBetween, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
    rw [← abs_lt, Real.lt_sqrt (abs_nonneg p), sq_abs]
    constructor
    · intro h
      have hX : 0 < 2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2 := lt_of_le_of_lt (sq_nonneg p) h
      have hq2 : q ^ 2 < 2 * E / (m * ω ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hqa : |q| < a := by
        rw [ha_def, Real.lt_sqrt (abs_nonneg q), sq_abs]
        exact hq2
      obtain ⟨h1, h2⟩ := abs_lt.mp hqa
      exact ⟨⟨h1.le, h2.le⟩, h⟩
    · rintro ⟨-, h⟩
      exact h
  have hcont : Continuous (fun q : ℝ => Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
  have hX : ∀ q : ℝ, 2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2 = 2 * m * E * (1 - (q / a) ^ 2) := by
    intro q
    have h1 : (q / a) ^ 2 * a ^ 2 = q ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    have h2 : a ^ 2 * (m * ω ^ 2) = 2 * E := by
      rw [ha2, div_mul_cancel₀ _ (by positivity)]
    linear_combination (m ^ 2 * ω ^ 2) * h1 - (m * (q / a) ^ 2) * h2
  have hprod : Real.sqrt (2 * m * E) * a = 2 * E / ω := by
    have hsq : (Real.sqrt (2 * m * E) * a) ^ 2 = (2 * E / ω) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m * E), ha2, div_pow,
        mul_div_assoc',
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  have hpt : ∀ q : ℝ, Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2)
      - -Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2)
      = 2 * Real.sqrt (2 * m * E) * Real.sqrt (1 - (q / a) ^ 2) := by
    intro q
    rw [hX q, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * m * E)]
    ring
  have hgi : MeasureTheory.IntegrableOn
      (fun q : ℝ => Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2)) (Set.Icc (-a) a) :=
    hcont.integrableOn_Icc
  have hfi : MeasureTheory.IntegrableOn
      (fun q : ℝ => -Real.sqrt (2 * m * E - m ^ 2 * ω ^ 2 * q ^ 2)) (Set.Icc (-a) a) :=
    hcont.neg.integrableOn_Icc
  rw [hset, MeasureTheory.Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hfi hgi measurableSet_Icc
      (fun q _ => neg_le_self (Real.sqrt_nonneg _))]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  simp only [Pi.sub_apply, hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun x => Real.sqrt (1 - x ^ 2)) ha.ne',
    neg_div, div_self ha.ne', integral_sqrt_one_sub_sq, smul_eq_mul,
    show 2 * Real.sqrt (2 * m * E) * (a * (Real.pi / 2))
      = Real.pi * (Real.sqrt (2 * m * E) * a) by ring, hprod]
  ring

/-- Action from area: `J = (area of {H < E})/(2π) = E/ω`. -/
theorem harmonic_action_from_area {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    (MeasureTheory.volume (harmonicEnergyRegion m ω E)).toReal / (2 * Real.pi) = E / ω := by
  rw [harmonic_energy_region_volume hm hω hE, ENNReal.toReal_ofReal (by positivity)]
  calc 2 * Real.pi * E / ω / (2 * Real.pi) = E / ω * (2 * Real.pi / (2 * Real.pi)) := by ring
    _ = E / ω := by rw [div_self (by positivity), mul_one]

/-- On the energy shell through any phase point with positive energy, the action function
equals the enclosed phase-space area divided by `2π`. -/
theorem harmonic_action_eq_area_on_shell {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (q p : ℝ)
    (hE : 0 < p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2) :
    harmonicAction m ω q p
      = (MeasureTheory.volume
          (harmonicEnergyRegion m ω (p ^ 2 / (2 * m) + m * ω ^ 2 * q ^ 2 / 2))).toReal
        / (2 * Real.pi) := by
  have h := harmonic_hamiltonian_eq_freq_mul_action hm.ne' hω.ne' q p
  rw [harmonic_action_from_area hm hω hE, eq_div_iff hω.ne', h]
  ring

/-- Angle–action bracket: on `q ≠ 0`, `∂θ/∂q ∂J/∂p - ∂θ/∂p ∂J/∂q = 1`. -/
theorem harmonic_angle_action_bracket {m ω : ℝ} (hmω : m * ω ≠ 0) {q : ℝ} (hq : q ≠ 0)
    (p : ℝ) :
    deriv (fun q' => harmonicAngle m ω q' p) q * deriv (fun p' => harmonicAction m ω q p') p
      - deriv (fun p' => harmonicAngle m ω q p') p
        * deriv (fun q' => harmonicAction m ω q' p) q = 1 := by
  have hm : m ≠ 0 := left_ne_zero_of_mul hmω
  have hω : ω ≠ 0 := right_ne_zero_of_mul hmω
  have hden : m * ω * q ≠ 0 := mul_ne_zero hmω hq
  have hθq : HasDerivAt (fun q' => harmonicAngle m ω q' p) _ q :=
    ((hasDerivAt_const q (-p)).fun_div ((hasDerivAt_id' q).const_mul (m * ω)) hden).arctan
  have hθp : HasDerivAt (fun p' => harmonicAngle m ω q p') _ p :=
    ((hasDerivAt_id' p).fun_neg.div_const (m * ω * q)).arctan
  have hJp : HasDerivAt (fun p' => harmonicAction m ω q p') _ p :=
    ((((hasDerivAt_id' p).fun_pow 2).div_const (m * ω)).add_const (m * ω * q ^ 2)).div_const 2
  have hJq : HasDerivAt (fun q' => harmonicAction m ω q' p) _ q :=
    ((((hasDerivAt_id' q).fun_pow 2).const_mul (m * ω)).const_add
      (p ^ 2 / (m * ω))).div_const 2
  rw [hθq.deriv, hθp.deriv, hJp.deriv, hJq.deriv]
  field_simp
  ring

end Coelestis.ClassicalMechanics
