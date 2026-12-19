import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# CP-38 · Two-dimensional infrared bound in the Mermin–Wagner argument

The disk-restricted thermodynamic infrared inequality of Mermin and Wagner
(1966), Eqs. (12)–(13), reduces in two dimensions to an integral in the radial
momentum. The angular and normalization factors are absorbed into a constant.
A known uniform bound on the absolute magnetization lets one replace the
field-dependent mass by an upper bound proportional to the applied field.

For positive mass and stiffness we evaluate the radial integral by a logarithmic
primitive. Its divergence as the mass decreases to zero forces any real order
parameter subject to the stated infrared bound to converge to zero. The
infrared bound is a hypothesis. This module leaves the finite-volume spin
commutator estimates, thermodynamic passage to the integral, and the
one-dimensional argument open.
-/

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The radial integral on a disk of radius `R`, omitting the angular factor. -/
noncomputable def merminWagnerRadialIntegral (a R mass : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, r / (a * r ^ 2 + mass)

/-- The regulated two-dimensional radial integral has a logarithmic primitive. -/
theorem merminWagnerRadialIntegral_eq (a R mass : ℝ) (ha : 0 < a) (hmass : 0 < mass) :
    merminWagnerRadialIntegral a R mass =
      (Real.log (a * R ^ 2 + mass) - Real.log mass) / (2 * a) := by
  unfold merminWagnerRadialIntegral
  rw [sub_div]
  have hdenom (r : ℝ) : 0 < a * r ^ 2 + mass :=
    add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg r)) hmass
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => Real.log (a * r ^ 2 + mass) / (2 * a))
    (f' := fun r => r / (a * r ^ 2 + mass))
    (a := (0 : ℝ)) (b := R)
  rw [h]
  · simp
  · intro r _
    have hderiv := ((((hasDerivAt_pow 2 r).const_mul a).add_const mass).log
      (hdenom r).ne').div_const (2 * a)
    convert hderiv using 1
    field_simp [(hdenom r).ne', ha.ne']
    ring
  · exact (continuous_id.div (by fun_prop) (fun r => (hdenom r).ne')).intervalIntegrable _ _

/-- A uniform bound on the squared order parameter times the infrared integral
forces vanishing order as the positive mass proportional to the field tends to zero.
The bound is taken after the thermodynamic limit. -/
theorem merminWagner_tendsto_zero_of_infrared_bound
    (m : ℝ → ℝ) (a R c K : ℝ) (ha : 0 < a) (hR : 0 < R) (hc : 0 < c)
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), m h ^ 2 * merminWagnerRadialIntegral a R (c * h) ≤ K) :
    Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpositive : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h :=
    self_mem_nhdsWithin
  have hsmallLog : Tendsto (fun h : ℝ => Real.log (c * h)) (𝓝[>] (0 : ℝ)) atBot := by
    apply Real.tendsto_log_nhdsGT_zero.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : ContinuousAt (fun h : ℝ => c * h) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [hpositive] with h hh using mul_pos hc hh
  let B := max 1 ((K + 1) / ε ^ 2)
  have hlog := tendsto_atBot.1 hsmallLog (Real.log (a * R ^ 2) - 2 * a * B)
  filter_upwards [hbound, hpositive, hlog] with h hb hh hl
  have hIR : B ≤ merminWagnerRadialIntegral a R (c * h) := by
    rw [merminWagnerRadialIntegral_eq a R (c * h) ha (mul_pos hc hh)]
    apply (le_div_iff₀ (by positivity)).2
    have hmono := Real.log_le_log (show 0 < a * R ^ 2 by positivity)
      (show a * R ^ 2 ≤ a * R ^ 2 + c * h by linarith [mul_pos hc hh])
    linarith
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKB : K + 1 ≤ B * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).1 (le_max_right _ _)
  rw [Real.dist_eq, sub_zero]
  by_contra! hlarge
  have hsq : ε ^ 2 ≤ m h ^ 2 := by
    rw [← sq_abs (m h)]
    exact pow_le_pow_left₀ hε.le hlarge _
  have hprod := mul_le_mul hsq hIR hB.le (sq_nonneg (m h))
  nlinarith

end Coelestis.CriticalPhenomena
