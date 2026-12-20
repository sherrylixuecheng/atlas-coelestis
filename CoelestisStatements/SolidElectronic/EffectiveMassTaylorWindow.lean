import CoelestisStatements.SolidElectronic.EffectiveMassBlochOverlap
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# BS-09 · Effective-mass residual from a smooth stationary dispersion

A bound on the third derivative in a momentum window gives an explicit
cubic error for the quadratic effective-mass dispersion. This removes
the independent Taylor-remainder hypothesis from the finite one-band
envelope estimate. The periodic Bloch frame and projected equation
are still supplied. Deriving projection and the continuum limit
from the microscopic Hamiltonian remains open.
-/

open Set
open scoped InnerProductSpace
set_option autoImplicit false
namespace Coelestis.SolidElectronic

/-- Lagrange remainder with the curvature as inverse mass. -/
theorem effective_mass_taylor_cubic (ε : ℝ → ℝ) (M p : ℝ)
    (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ t ∈ uIcc (0 : ℝ) p, |iteratedDeriv 3 ε t| ≤ M) :
    |envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0) p - ε p| ≤ M * |p| ^ 3 / 6 := by
  by_cases hp : p = 0
  · simp [hp, envelopeDispersion]
  have hz : (0 : ℝ) ≠ p := ne_comm.mp hp
  have huniq := uniqueDiffOn_uIcc hz
  have hmem : (0 : ℝ) ∈ uIcc (0 : ℝ) p := left_mem_uIcc
  have hf₁ : ContDiffAt ℝ 1 ε 0 := hsmooth.contDiffAt.of_le (by norm_num)
  have hf₂ : ContDiffAt ℝ 2 ε 0 := hsmooth.contDiffAt.of_le (by norm_num)
  have h₁ := iteratedDerivWithin_eq_iteratedDeriv huniq hf₁ hmem
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv huniq hf₂ hmem
  have hpoly : taylorWithinEval ε 2 (uIcc (0 : ℝ) p) 0 p =
      envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0) p := by
    rw [taylorWithinEval_succ ε 1, taylorWithinEval_succ ε 0, taylor_within_zero_eval]
    simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl, h₁, h₂,
      iteratedDeriv_one, hstationary]
    norm_num [envelopeDispersion, smul_eq_mul]
    <;> ring
  have hf : ContDiffOn ℝ (2 + 1 : ℕ) ε (uIcc (0 : ℝ) p) := hsmooth.contDiffOn
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hz hf
  rw [hpoly] at h
  have h' : ε p - envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0) p =
      iteratedDeriv 3 ε t * p ^ 3 / 6 := by
    norm_num [Nat.factorial] at h ⊢
    exact h
  rw [abs_sub_comm, h', abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : 0 < (6 : ℝ))]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hthird t (uIoo_subset_uIcc_self ht)) (pow_nonneg (abs_nonneg p) _))
    (by norm_num)

/-- The finite momentum residual controlled by the local third derivative
and the first transfer moment of the potential. -/
theorem effective_mass_bloch_cubic_residual {K H : Type*} [Fintype K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (f : K → ℂ)
    (u : ℝ → H) (hu : ∀ p, ‖u p‖ = 1) {L : NNReal} (hLip : LipschitzWith L u)
    (energy M : ℝ) (hsmooth : ContDiff ℝ 3 ε) (hstationary : deriv ε 0 = 0)
    (hthird : ∀ k t, t ∈ uIcc (0 : ℝ) (p k) → |iteratedDeriv 3 ε t| ≤ M)
    (hEigen : ∀ k, envelopeAction p ε V (fun k q => ⟪u (p k), u (p q)⟫_ℂ) f k =
      (energy : ℂ) * f k) (k : K) :
    ‖envelopeAction p (envelopeDispersion (ε 0) (iteratedDeriv 2 ε 0)) V
        (fun _ _ => 1) f k - (energy : ℂ) * f k‖ ≤
      (M * |p k| ^ 3 / 6) * ‖f k‖ +
        ∑ q, ‖V (p k - p q)‖ * ((L : ℝ) * |p k - p q|) * ‖f q‖ :=
  norm_effectiveMassBloch_residual_le p ε V f u hu hLip (ε 0) (iteratedDeriv 2 ε 0)
    energy _ hEigen
    (fun j => effective_mass_taylor_cubic ε M (p j) hsmooth hstationary (hthird j)) k

end Coelestis.SolidElectronic
