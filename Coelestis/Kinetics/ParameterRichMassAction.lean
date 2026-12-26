import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# KN-20 (extension draft) · The parameter-rich counterexample network is stable under mass action

**Theory and setting.** The four-species five-reaction network of KN-20
(`DUnstableCores.parameterRichCounterexampleSource`), restated here by its reactant matrix `Y` and
net stoichiometric matrix `N`. Under mass action with reactant coefficients as exponents, the
Jacobian at a positive state `x` with reaction fluxes `v` is `Σ_r N i r · v r · Y j r / x j`.

**Result.** At every positive steady state (`N v = 0`, `v > 0`, `x > 0`), for all rate constants,
every eigenvalue of this Jacobian has negative real part. The instability of KN-20 therefore needs
reactivities that are tuned independently of the fluxes; mass action cannot realize it.

**Proof sketch.** The flux cone is the single ray `(2, 3, 2, 2, 2)`. Hence the Jacobian is `a M D`
with
`a > 0`, `D = diag(1/x)` and a fixed integer matrix `M`. The quadratic form of `−(M + Mᵀ)` is
`4(p − 2r + s)² + 96(q + r/2 − s/4)² + 48(r − s/3)² + (50/3) s²`, which is positive definite.
Pairing
the eigenvector equation with `D w` gives the sign of the real part.

**Not covered.** Mass action with exponents different from the reactant coefficients.

Catalogue id: KN-20. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

/-- Reactant coefficients (species by reaction). -/
def richReactant : Matrix (Fin 4) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0; 0, 4, 0, 0, 0; 0, 2, 4, 0, 0; 2, 0, 0, 2, 0]

/-- Net stoichiometric coefficients (species by reaction). -/
def richStoich : Matrix (Fin 4) (Fin 5) ℝ :=
  !![-1, 0, 0, 1, 0; 0, -4, 0, 6, 0; 4, -2, -4, 1, 2; -2, 0, 2, -2, 2]

/-- Mass-action Jacobian at concentrations `x` with reaction fluxes `v`. -/
noncomputable def richMassActionJacobian (v : Fin 5 → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ∑ r, richStoich i r * v r * richReactant j r / x j

/-- Every steady flux vector is a multiple of `(2, 3, 2, 2, 2)`. -/
theorem rich_flux_ray (v : Fin 5 → ℝ) (hSteady : ∀ i, ∑ r, richStoich i r * v r = 0) :
    v 1 = 3 / 2 * v 0 ∧ v 2 = v 0 ∧ v 3 = v 0 ∧ v 4 = v 0 := by
  have h0 := hSteady 0
  have h1 := hSteady 1
  have h2 := hSteady 2
  have h3 := hSteady 3
  simp [richStoich, Fin.sum_univ_succ] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma rich_form_nonneg (p q r s : ℝ) :
    0 ≤ 4 * p ^ 2 + 96 * q ^ 2 + 88 * r ^ 2 + 32 * s ^ 2 - 16 * p * r + 8 * p * s + 96 * q * r -
      48 * q * s - 72 * r * s := by
  have h : 4 * p ^ 2 + 96 * q ^ 2 + 88 * r ^ 2 + 32 * s ^ 2 - 16 * p * r + 8 * p * s + 96 * q * r -
      48 * q * s - 72 * r * s = 4 * (p - 2 * r + s) ^ 2 + 96 * (q + r / 2 - s / 4) ^ 2 +
        48 * (r - s / 3) ^ 2 + 50 / 3 * s ^ 2 := by ring
  rw [h]
  positivity

private lemma rich_form_eq_zero (p q r s : ℝ)
    (h : 4 * p ^ 2 + 96 * q ^ 2 + 88 * r ^ 2 + 32 * s ^ 2 - 16 * p * r + 8 * p * s + 96 * q * r -
      48 * q * s - 72 * r * s = 0) : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have hs : s = 0 := by
    nlinarith [sq_nonneg (p - 2 * r + s), sq_nonneg (q + r / 2 - s / 4), sq_nonneg (r - s / 3),
      sq_nonneg s]
  subst hs
  have hr : r = 0 := by
    nlinarith [sq_nonneg (p - 2 * r), sq_nonneg (q + r / 2), sq_nonneg r]
  subst hr
  have hq : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
  subst hq
  have hp : p = 0 := by nlinarith [sq_nonneg p]
  exact ⟨hp, rfl, rfl, rfl⟩

/-- At every positive mass-action steady state of the network, every eigenvalue of the Jacobian
has negative real part. -/
theorem rich_massAction_stable (v : Fin 5 → ℝ) (x : Fin 4 → ℝ) (hFlux : ∀ r, 0 < v r)
    (hState : ∀ i, 0 < x i) (hSteady : ∀ i, ∑ r, richStoich i r * v r = 0)
    (eigenvalue : ℂ) (w : Fin 4 → ℂ) (hNonzero : w ≠ 0)
    (hEigen : ∀ i, ∑ j, ((richMassActionJacobian v x i j : ℝ) : ℂ) * w j = eigenvalue * w i) :
    eigenvalue.re < 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := rich_flux_ray v hSteady
  have ha : 0 < v 0 := hFlux 0
  set a := v 0 with haDef
  -- scaled real and imaginary parts
  let P : Fin 4 → ℝ := fun j => (w j).re / x j
  let Q : Fin 4 → ℝ := fun j => (w j).im / x j
  have hP : ∀ j, (w j).re = x j * P j := fun j => by
    simp only [P]; field_simp [(hState j).ne']
  have hQ : ∀ j, (w j).im = x j * Q j := fun j => by
    simp only [Q]; field_simp [(hState j).ne']
  have hx : ∀ j, x j ≠ 0 := fun j => (hState j).ne'
  have hRe : ∀ i, ∑ j, richMassActionJacobian v x i j * (w j).re =
      eigenvalue.re * (w i).re - eigenvalue.im * (w i).im := by
    intro i
    have h := congrArg Complex.re (hEigen i)
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hIm : ∀ i, ∑ j, richMassActionJacobian v x i j * (w j).im =
      eigenvalue.re * (w i).im + eigenvalue.im * (w i).re := by
    intro i
    have h := congrArg Complex.im (hEigen i)
    simpa [Complex.im_sum, Complex.mul_im] using h
  have hRow : ∀ (z : Fin 4 → ℝ) (i : Fin 4),
      ∑ j, richMassActionJacobian v x i j * (x j * z j) =
        ∑ j, (∑ r, richStoich i r * v r * richReactant j r) * z j := by
    intro z i
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold richMassActionJacobian
    rw [← Finset.sum_div]
    field_simp [hx j]
  have hForm : ∀ z : Fin 4 → ℝ,
      ∑ i, z i * ∑ j, (∑ r, richStoich i r * v r * richReactant j r) * z j =
        -(a / 4) * (4 * z 0 ^ 2 + 96 * z 1 ^ 2 + 88 * z 2 ^ 2 + 32 * z 3 ^ 2 - 16 * z 0 * z 2 +
          8 * z 0 * z 3 + 96 * z 1 * z 2 - 48 * z 1 * z 3 - 72 * z 2 * z 3) := by
    intro z
    simp [richStoich, richReactant, Fin.sum_univ_succ, h1, h2, h3, h4]
    ring
  have hPair : ∑ i, P i * ∑ j, (∑ r, richStoich i r * v r * richReactant j r) * P j +
      ∑ i, Q i * ∑ j, (∑ r, richStoich i r * v r * richReactant j r) * Q j =
        eigenvalue.re * ∑ i, x i * (P i ^ 2 + Q i ^ 2) := by
    have hR : ∀ i, ∑ j, (∑ r, richStoich i r * v r * richReactant j r) * P j =
        eigenvalue.re * (x i * P i) - eigenvalue.im * (x i * Q i) := by
      intro i
      rw [← hRow P i, ← hP i, ← hQ i, ← hRe i]
      exact Finset.sum_congr rfl fun j _ => by rw [hP j]
    have hI : ∀ i, ∑ j, (∑ r, richStoich i r * v r * richReactant j r) * Q j =
        eigenvalue.re * (x i * Q i) + eigenvalue.im * (x i * P i) := by
      intro i
      rw [← hRow Q i, ← hP i, ← hQ i, ← hIm i]
      exact Finset.sum_congr rfl fun j _ => by rw [hQ j]
    simp only [hR, hI]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hForm P, hForm Q] at hPair
  by_contra hNot
  have hLam : 0 ≤ eigenvalue.re := not_lt.mp hNot
  have hNorm : 0 ≤ ∑ i, x i * (P i ^ 2 + Q i ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hState i).le (by positivity)
  have hProd := mul_nonneg hLam hNorm
  have fP := rich_form_nonneg (P 0) (P 1) (P 2) (P 3)
  have fQ := rich_form_nonneg (Q 0) (Q 1) (Q 2) (Q 3)
  have gP := mul_nonneg ha.le fP
  have gQ := mul_nonneg ha.le fQ
  have zP := (mul_eq_zero.mp (le_antisymm (by linarith) gP)).resolve_left ha.ne'
  have zQ := (mul_eq_zero.mp (le_antisymm (by linarith) gQ)).resolve_left ha.ne'
  obtain ⟨p0, p1, p2, p3⟩ := rich_form_eq_zero _ _ _ _ zP
  obtain ⟨q0, q1, q2, q3⟩ := rich_form_eq_zero _ _ _ _ zQ
  apply hNonzero
  funext i
  apply Complex.ext
  · rw [hP i]
    fin_cases i <;> simp [p0, p1, p2, p3]
  · rw [hQ i]
    fin_cases i <;> simp [q0, q1, q2, q3]

end Coelestis.Kinetics
