import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# QM-28 · Particle in a box: eigenfunctions, energies and orthonormality

Theory: a nonrelativistic particle of mass `m` confined to the interval `[0, L]` by infinitely
high walls obeys the time-independent Schrödinger equation `-ħ²/(2m) ψ'' = E ψ` with Dirichlet
conditions `ψ(0) = ψ(L) = 0`. The stationary states are
`ψ_n(x) = √(2/L) sin(nπx/L)`, `n = 1, 2, …`, with energies `E_n = n²π²ħ²/(2mL²)`, and they are
orthonormal in `L²(0, L)`.

Setting and assumptions: one dimension; box length `L > 0` and mass `m > 0` are explicit
hypotheses; `ħ` is any real constant. Derivatives are classical, inner products are real
interval integrals over `[0, L]` (the eigenfunctions are real).
Version: the explicit solutions; that they solve the eigenvalue problem, meet the boundary
conditions, and are orthonormal.
Proof sketch: differentiate twice; for orthonormality write
`2 sin a sin b = cos(a - b) - cos(a + b)` and integrate `cos(kπx/L)` over `[0, L]`, which gives
`L` for `k = 0` and `sin(kπ) L/(kπ) = 0` for every other integer `k`.
Not covered: completeness of the `ψ_n` in `L²(0, L)`, the fact that there are no other
eigenfunctions, self-adjointness of the Dirichlet Laplacian, higher dimensions.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Real intervalIntegral

/-- Box eigenfunction `ψ_n(x) = √(2/L) sin(nπx/L)`. -/
noncomputable def boxState (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / L) * Real.sin (n * π * x / L)

/-- Box energy `E_n = n²π²ħ²/(2mL²)`. -/
noncomputable def boxEnergy (ħ m L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * L ^ 2)

private lemma hasDerivAt_phase (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (n : ℝ) * π * y / L) ((n : ℝ) * π / L) x := by
  simpa using ((hasDerivAt_id x).const_mul ((n : ℝ) * π)).div_const L

private lemma deriv_boxState (L : ℝ) (n : ℕ) :
    deriv (boxState L n) =
      fun x => √(2 / L) * (Real.cos (n * π * x / L) * ((n : ℝ) * π / L)) := by
  funext x
  exact ((hasDerivAt_phase L n x).sin.const_mul (√(2 / L))).deriv

private lemma deriv_deriv_boxState (L : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (boxState L n)) x =
      √(2 / L) * (-Real.sin (n * π * x / L) * ((n : ℝ) * π / L) * ((n : ℝ) * π / L)) := by
  rw [deriv_boxState]
  have h := (((hasDerivAt_phase L n x).cos.mul_const ((n : ℝ) * π / L)).const_mul (√(2 / L)))
  exact h.deriv

/-- The box states solve the Schrödinger eigenvalue equation `-ħ²/(2m) ψ_n'' = E_n ψ_n` at every
point and satisfy the Dirichlet conditions `ψ_n(0) = ψ_n(L) = 0`. -/
theorem boxState_eigen {ħ m L : ℝ} (hL : 0 < L) (hm : 0 < m) (n : ℕ) :
    (∀ x, -(ħ ^ 2 / (2 * m)) * deriv (deriv (boxState L n)) x =
        boxEnergy ħ m L n * boxState L n x) ∧
      boxState L n 0 = 0 ∧ boxState L n L = 0 := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [deriv_deriv_boxState, boxEnergy, boxState]
    field_simp
  · simp [boxState]
  · simp only [boxState]
    rw [show (n : ℝ) * π * L / L = n * π by field_simp, Real.sin_nat_mul_pi, mul_zero]

/-- `∫₀ᴸ cos(kπx/L) dx` is `L` for `k = 0` and `0` for every other integer `k`. -/
private lemma integral_cos_mode {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.cos (k * π * x / L) = if k = 0 then L else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hc : (k : ℝ) * π / L ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have := Real.pi_pos
      positivity
    have hfun : (fun x : ℝ => Real.cos (k * π * x / L)) =
        fun x => Real.cos ((k * π / L) * x) := by
      funext x; ring_nf
    rw [hfun, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos,
      show (k : ℝ) * π / L * L = k * π by field_simp, Real.sin_int_mul_pi]
    simp

/-- Orthonormality: for `n, n' ≥ 1`, `∫₀ᴸ ψ_n ψ_n' dx = δ_{n n'}`. -/
theorem boxState_orthonormal {L : ℝ} (hL : 0 < L) {n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n') :
    ∫ x in (0 : ℝ)..L, boxState L n x * boxState L n' x = if n = n' then 1 else 0 := by
  have hprod : ∀ x, boxState L n x * boxState L n' x =
      (1 / L) * (Real.cos (((n : ℤ) - n' : ℤ) * π * x / L) -
        Real.cos (((n : ℤ) + n' : ℤ) * π * x / L)) := by
    intro x
    have hs : √(2 / L) * √(2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
    have hsub : (((n : ℤ) - n' : ℤ) : ℝ) * π * x / L = n * π * x / L - n' * π * x / L := by
      push_cast; ring
    have hadd : (((n : ℤ) + n' : ℤ) : ℝ) * π * x / L = n * π * x / L + n' * π * x / L := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add, boxState, boxState]
    calc √(2 / L) * Real.sin (n * π * x / L) * (√(2 / L) * Real.sin (n' * π * x / L))
        = (√(2 / L) * √(2 / L)) * (Real.sin (n * π * x / L) * Real.sin (n' * π * x / L)) := by
          ring
      _ = _ := by rw [hs]; ring
  have hcont : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => Real.cos (k * π * x / L)) MeasureTheory.volume 0 L :=
    fun k => (by fun_prop : Continuous fun x : ℝ => Real.cos (k * π * x / L)).intervalIntegrable _ _
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hcont _) (hcont _),
    integral_cos_mode hL, integral_cos_mode hL]
  have hadd : ((n : ℤ) + n' : ℤ) ≠ 0 := by omega
  by_cases hEq : n = n'
  · subst hEq
    simp only [sub_self, hadd, ↓reduceIte, sub_zero]
    field_simp
  · have hsub : ((n : ℤ) - n' : ℤ) ≠ 0 := by omega
    simp [hsub, hadd, hEq]

end Coelestis.QuantumFoundations
