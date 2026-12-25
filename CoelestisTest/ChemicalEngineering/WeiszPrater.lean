import Coelestis.ChemicalEngineering.WeiszPrater

/-!
# Tests for CE-11 · Weisz–Prater criterion

1. **The hypotheses can hold together** (the statements are not vacuous): `R = k = D_eff = c_s = 1`
   are all positive, the Thiele modulus is then `φ = 1 > 0`, and the observed rate
   `r_obs = η(1) · 1 · 1` satisfies the hypothesis of `weiszPrater_criterion_sphere` with
   `ε = C_WP` itself.
2. **Known answers for the definitions**: `C_WP(r_obs = 2, R = 3, D_eff = 6, c_s = 1) = 3`;
   for first order `φ(R = 2, k = 4, D_eff = 1) = 4`; for second order `φ² = R² k c_s / D_eff`,
   e.g. `φ(R = 1, k = 2, D_eff = 1, c_s = 2, n = 2) = 2`.
3. **Known answer for the criterion**: the textbook threshold `C_WP ≤ 0.3` gives `η > 0.98`.
4. **Effectiveness factors from the boundary-value problem** (CE-11.9, CE-11.10): the slab profile
   `cosh x / cosh 1` satisfies the hypotheses at `φ = 1` and gives `∫₀¹ c = tanh 1`; the pointwise
   profiles and the spherical factor `3 (coth 1 − 1)` are checked as known answers.
-/

namespace Coelestis.ChemicalEngineering.WeiszPraterTest

open Coelestis.ChemicalEngineering ChemPaperLib.ChemicalEngineering.Transport Real

/-- Test 1: the parameter hypotheses are satisfiable and give `φ = 1`. -/
example : thieleModulus 1 1 1 1 1 = 1 := by
  simp [thieleModulus]

/-- Test 1b: the criterion's hypotheses hold together for `R = k = D_eff = c_s = 1`. -/
example : 1 - weiszPraterModulus (etaSphere (thieleModulus 1 1 1 1 1) * 1 * 1) 1 1 1 / 15 <
    etaSphere (thieleModulus 1 1 1 1 1) :=
  (weiszPrater_criterion_sphere one_pos one_pos one_pos one_pos rfl le_rfl).1

/-- Test 2: `C_WP = 2 · 3² / (6 · 1) = 3`. -/
example : weiszPraterModulus 2 3 6 1 = 3 := by
  norm_num [weiszPraterModulus]

/-- Test 2b: first-order Thiele modulus `2 √(4/1) = 4`. -/
example : thieleModulus 2 4 1 7 1 = 4 := by
  rw [thieleModulus, show (1 : ℝ) - 1 = 0 by norm_num, rpow_zero,
    show (4 : ℝ) * 1 / 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

/-- Test 2c: second-order Thiele modulus `1 · √(2 · 2/1) = 2`. -/
example : thieleModulus 1 2 1 2 2 = 2 := by
  rw [thieleModulus, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one,
    show (2 : ℝ) * 2 / 1 = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

/-- Test 3: `C_WP ≤ 0.3` forces `η > 0.98` for a first-order sphere. -/
example {R k D cs robs : ℝ} (hR : 0 < R) (hk : 0 < k) (hD : 0 < D) (hcs : 0 < cs)
    (hobs : robs = etaSphere (thieleModulus R k D cs 1) * k * cs)
    (hC : weiszPraterModulus robs R D cs ≤ 0.3) :
    0.98 < etaSphere (thieleModulus R k D cs 1) := by
  have h := (weiszPrater_criterion_sphere hR hk hD hcs hobs hC).1
  norm_num at h ⊢
  linarith

/-- Test 4 (CE-11.9): the profile `c(x) = cosh x / cosh 1` satisfies the slab boundary-value
problem at `φ = 1` (`c'' = c`, `c'(0) = 0`, `c(1) = 1`), and the theorem returns the known answer
`∫₀¹ cosh x / cosh 1 dx = tanh 1`. -/
example : ∫ x in (0 : ℝ)..1, cosh x / cosh 1 = tanh 1 := by
  have hc : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => cosh y / cosh 1)
      (sinh x / cosh 1) (Set.Icc 0 1) x :=
    fun x _ => ((hasDerivAt_cosh x).div_const (cosh 1)).hasDerivWithinAt
  have hc' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun y => sinh y / cosh 1)
      ((1 : ℝ) ^ 2 * (cosh x / cosh 1)) (Set.Icc 0 1) x := by
    intro x _
    rw [one_pow, one_mul]
    exact ((hasDerivAt_sinh x).div_const (cosh 1)).hasDerivWithinAt
  have h := (slab_effectiveness_of_bvp one_pos hc hc' (by simp)
    (div_self (cosh_pos 1).ne')).2
  rw [h, etaSlab, div_one]

/-- Test 5 (CE-11.9): the same profile is recovered pointwise, e.g. `c(1/2) = cosh(1/2)/cosh 1`. -/
example {c c' : ℝ → ℝ}
    (hc : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt c (c' x) (Set.Icc 0 1) x)
    (hc' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt c' ((1 : ℝ) ^ 2 * c x) (Set.Icc 0 1) x)
    (hsym : c' 0 = 0) (hsurf : c 1 = 1) : c (1 / 2) = cosh (1 / 2) / cosh 1 := by
  have h := (slab_effectiveness_of_bvp one_pos hc hc' hsym hsurf).1 (1 / 2) (by norm_num)
  rw [h, one_mul]

/-- Test 6 (CE-11.10): any spherical profile at `φ = 1` has the known value
`c(1/2) = 2 sinh(1/2)/sinh 1` and effectiveness factor `3 (coth 1 − 1)`. -/
example {c c' c'' : ℝ → ℝ}
    (hc : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt c (c' r) (Set.Icc 0 1) r)
    (hc' : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt c' (c'' r) (Set.Icc 0 1) r)
    (hode : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * c'' r + 2 * c' r = (1 : ℝ) ^ 2 * r * c r)
    (hsurf : c 1 = 1) :
    c (1 / 2) = 2 * sinh (1 / 2) / sinh 1 ∧
      3 * ∫ r in (0 : ℝ)..1, r ^ 2 * c r = 3 * (cosh 1 / sinh 1 - 1) := by
  obtain ⟨hprof, hint⟩ := sphere_effectiveness_of_bvp one_pos hc hc' hode hsurf
  refine ⟨?_, ?_⟩
  · rw [hprof (1 / 2) (by norm_num), one_mul]
    field_simp
  · rw [hint, etaSphere]
    norm_num

end Coelestis.ChemicalEngineering.WeiszPraterTest
