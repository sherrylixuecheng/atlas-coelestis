import Coelestis.CriticalPhenomena.OnsagerIsingLimit
import Coelestis.CriticalPhenomena.KramersWannier

/-!
# CP-35 tests

The Kramers–Wannier coupling gives zero dispersion at zero momentum and
`arcosh 3` at a half turn. Exponentiating the finite-width expression supplies a positive
sequence witnessing the algebraic spectral hypothesis; `onsagerPressure_tendsto_of_transferSpectrum`
is applied to that sequence at the critical coupling and at `K = 1`, with every hypothesis
discharged. Away from criticality the zero-momentum gap is positive.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter
open scoped BigOperators Topology

example : onsagerDispersion criticalCoupling 0 = 0 :=
  (onsagerDispersion_zeroMomentum_eq_zero_iff criticalCoupling criticalCoupling_pos).mpr
    sinh_two_mul_criticalCoupling

example : onsagerDispersion criticalCoupling (1 / 2) = Real.arcosh 3 := by
  have hAngle : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  rw [onsagerDispersion, hAngle, Real.cos_pi, sinh_two_mul_criticalCoupling]
  norm_num

example : ∃ leading : ℕ → ℝ, (∀ n, 0 < leading n) ∧ (∀ n : ℕ,
    Real.log (leading n) = ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * criticalCoupling)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
        onsagerDispersion criticalCoupling (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) := by
  let logLeading (n : ℕ) : ℝ :=
    ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * criticalCoupling)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
        onsagerDispersion criticalCoupling (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))
  exact ⟨fun n => Real.exp (logLeading n), fun n => Real.exp_pos _, fun n => Real.log_exp _⟩

/-- The finite-width leading eigenvalue defined by the spectral formula itself. -/
private noncomputable def leadingOf (K : ℝ) (n : ℕ) : ℝ :=
  Real.exp (((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
      onsagerDispersion K (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1)))

/-- Headline pressure limit at the critical coupling, every hypothesis discharged. -/
example :
    Tendsto (fun n : ℕ => Real.log (leadingOf criticalCoupling n) / ((n : ℝ) + 1)) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * criticalCoupling)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion criticalCoupling t))) :=
  onsagerPressure_tendsto_of_transferSpectrum criticalCoupling criticalCoupling_pos
    (leadingOf criticalCoupling) (fun _ => Real.log_exp _)

/-- The same limit at the non-critical coupling `K = 1`. -/
example :
    Tendsto (fun n : ℕ => Real.log (leadingOf 1 n) / ((n : ℝ) + 1)) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * 1)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion 1 t))) :=
  onsagerPressure_tendsto_of_transferSpectrum 1 one_pos (leadingOf 1) (fun _ => Real.log_exp _)

/-- Away from criticality (`sinh 2 ≠ 1`) the zero-momentum dispersion is non-zero. -/
example : onsagerDispersion 1 0 ≠ 0 := by
  rw [Ne, onsagerDispersion_zeroMomentum_eq_zero_iff 1 one_pos]
  have h : (1 : ℝ) < Real.sinh (2 * 1) := by
    rw [mul_one, Real.sinh_eq]
    have h1 := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ne_of_gt h

end Coelestis.CriticalPhenomena
