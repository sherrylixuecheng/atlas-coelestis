import Coelestis.ChemicalEngineering.GraetzFiniteRadialScopeClosed

set_option autoImplicit false

open Coelestis.ChemicalEngineering

/- Not witnessed here: all hypotheses jointly, with `4 < lam ≤ 8`.  That needs the first
   Graetz eigenfunction (a confluent hypergeometric profile, λ₁ ≈ 7.313) together with a
   proof of the variational principle, neither of which is available in this library.
   The checks below cover the separate parts. -/

/- The zero profile satisfies the regularity, radial-equation and boundary hypotheses for
   the physical value `lam = 73/10` (it fails only `hPos`). -/
example :
    let lam : ℝ := 73 / 10
    Continuous (fun _ : ℝ => (0 : ℝ)) ∧
      (∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r) ∧
      (∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-lam * graetzRadialWeight r * 0) r) := by
  refine ⟨continuous_const, fun r _ => hasDerivAt_const r 0, fun r _ => ?_⟩
  simpa using hasDerivAt_const r (0 : ℝ)

/- The universal variational hypothesis is satisfiable: it holds at `lam = 0`, because the
   energy integrand `r φ'²` is nonnegative on `[0,1]`. -/
example : ∀ φ dφ : ℝ → ℝ, Continuous φ → Continuous dφ →
    (∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (dφ r) r) → φ 1 = 0 →
    (0 : ℝ) * (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (φ r) ^ 2) ≤
      ∫ r in (0 : ℝ)..1, r * (dφ r) ^ 2 := by
  intro φ dφ _ _ _ _
  rw [zero_mul]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun r hr => mul_nonneg hr.1 (sq_nonneg _))

/- Known answers for the trial `1 - r²` used in the upper bound: energy `∫ r (-2r)² = 1`
   and weighted norm `∫ r(1-r²)(1-r²)² = 1/8`, so the trial Rayleigh quotient is `8`. -/
example :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) = 1 / 8 ∧
    (∫ r in (0 : ℝ)..1, r * (-2 * r) ^ 2) = 1 :=
  graetz_polynomial_trial_integrals.symm

/- Known answer for the weight: `graetzRadialWeight` is `r(1 - r²)`, e.g. `3/8` at `r = 1/2`. -/
example : graetzRadialWeight (1 / 2) = 3 / 8 := by
  unfold graetzRadialWeight; norm_num
