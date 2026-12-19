import Coelestis.VibrationRotation.PoschlTellerBoundStates

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

/-- Witness, N = 1, n = 0: the level is the sech profile of VR-18, with energy `-κ²`. -/
example (κ : ℝ) : ptBoundState κ 1 0 = fun t : ℝ => (Real.cosh (κ * t))⁻¹ := by
  funext t
  simp [ptBoundState]

/-- The hypotheses of the nonvanishing, decay and `L²` results hold together at N = 1. -/
example : (∃ x, ptBoundState 1 1 0 x ≠ 0) ∧
    Tendsto (ptBoundState 1 1 0) atTop (𝓝 0) ∧ Tendsto (ptBoundState 1 1 0) atBot (𝓝 0) ∧
    MeasureTheory.MemLp (ptBoundState 1 1 0) 2 MeasureTheory.volume :=
  ⟨poschl_teller_bound_state_ne_zero one_ne_zero (by norm_num),
    (poschl_teller_bound_state_decay one_pos (by norm_num)).1,
    (poschl_teller_bound_state_decay one_pos (by norm_num)).2,
    poschl_teller_bound_state_memLp one_ne_zero (by norm_num)⟩

/-- Known answer, N = 1, n = 0: the eigenvalue is `-κ²`. -/
example (κ x : ℝ) :
    -(deriv (deriv (ptBoundState κ 1 0)) x)
      - 2 * κ ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2 * ptBoundState κ 1 0 x
        = -κ ^ 2 * ptBoundState κ 1 0 x := by
  have h := poschl_teller_bound_state_eigen κ (N := 1) (n := 0) (by norm_num) x
  push_cast at h
  linear_combination h

/-- Known answer, N = 2, n = 0: the ground state is `sech²`. -/
example (κ : ℝ) : ptBoundState κ 2 0 = fun t : ℝ => (Real.cosh (κ * t))⁻¹ ^ 2 := rfl

/-- Known answer, N = 2, n = 1: the excited level is `3κ · sech · tanh`. -/
example (κ x : ℝ) :
    ptBoundState κ 2 1 x = 3 * κ * Real.tanh (κ * x) * (Real.cosh (κ * x))⁻¹ := by
  have hc := (Real.cosh_pos (κ * x)).ne'
  have hC : HasDerivAt (fun u : ℝ => Real.cosh (κ * u)) (κ * Real.sinh (κ * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_cosh (κ * x)).comp x ((hasDerivAt_id' x).const_mul κ))
  have hd : deriv (fun u : ℝ => (Real.cosh (κ * u))⁻¹ ^ (1 : ℕ)) x
      = -(κ * Real.sinh (κ * x)) / Real.cosh (κ * x) ^ 2 := by
    simp only [pow_one]
    exact (hC.inv hc).deriv
  show ptRaise κ ((2 : ℕ) : ℝ) (fun u : ℝ => (Real.cosh (κ * u))⁻¹ ^ (1 : ℕ)) x = _
  simp only [ptRaise]
  rw [hd, Real.tanh_eq_sinh_div_cosh]
  push_cast
  field_simp
  ring

/-- Known answer, N = 2, n = 1: the eigenvalue is `-κ²`. -/
example (κ x : ℝ) :
    -(deriv (deriv (ptBoundState κ 2 1)) x)
      - 6 * κ ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2 * ptBoundState κ 2 1 x
        = -κ ^ 2 * ptBoundState κ 2 1 x := by
  have h := poschl_teller_bound_state_eigen κ (N := 2) (n := 1) (by norm_num) x
  push_cast at h
  linear_combination h

/-- Known answer, N = 3, n = 1: the eigenvalue is `-4κ²`. -/
example (κ x : ℝ) :
    -(deriv (deriv (ptBoundState κ 3 1)) x)
      - 12 * κ ^ 2 * (Real.cosh (κ * x))⁻¹ ^ 2 * ptBoundState κ 3 1 x
        = -4 * κ ^ 2 * ptBoundState κ 3 1 x := by
  have h := poschl_teller_bound_state_eigen κ (N := 3) (n := 1) (by norm_num) x
  push_cast at h
  linear_combination h

/-- Known answer in physical units, N = 2, n = 1: the energy is `-ħ²κ²/(2m)`. -/
example (hbar m κ x : ℝ) :
    (-(hbar ^ 2 / (2 * m))) * deriv (deriv (ptBoundState κ 2 1)) x
      + (-(6 * hbar ^ 2 * κ ^ 2) / (2 * m * Real.cosh (κ * x) ^ 2)) * ptBoundState κ 2 1 x
        = -(hbar ^ 2 * κ ^ 2) / (2 * m) * ptBoundState κ 2 1 x := by
  have h := poschl_teller_bound_state_physical hbar m κ (N := 2) (n := 1) (by norm_num) x
  simp only at h
  push_cast at h
  linear_combination h

end Coelestis.VibrationRotation
