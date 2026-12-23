import Coelestis.AdvancedQuantum.StoneVonNeumann

/-!
# Tests for QA-02 · Finite Stone–von Neumann theorem for clock and shift

1. **The hypotheses can hold together** (non-vacuity): for every `N ≥ 1` and
   `ω = exp(2πi/N)`, the standard clock and shift on `ℂ^N` are unitary, have `N`-th power `1`,
   satisfy `V U = ω U V` and are irreducible; the theorem then applies to them.
2. **Known answer `N = 2`, `ω = -1`**: the clock is the Pauli matrix `Z` (`(g₀, g₁) ↦ (g₀, -g₁)`)
   and the shift is the Pauli matrix `X` (`(g₀, g₁) ↦ (g₁, g₀)`); they anticommute, and every
   irreducible pair of unitaries with `U² = V² = 1`, `V U = -U V` is unitarily equivalent to
   `(Z, X)` and lives in dimension `2`.
3. **Known answer `N = 3`**: the clock multiplies the coordinates by `1, ω, ω²`.
-/

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Coelestis.AdvancedQuantum.StoneVonNeumannTest

open Coelestis.AdvancedQuantum Coelestis.AdvancedQuantum.StoneVonNeumannAux

/-- Test 1: the standard pair with `ω = exp(2πi/N)` satisfies every hypothesis of the theorem,
and the theorem applies to it. -/
private theorem standard_pair_hypotheses (N : ℕ) [NeZero N] :
    let ω : ℂ := Complex.exp (2 * Real.pi * I / N)
    (∀ x y, ⟪weylClock N ω x, weylClock N ω y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ x y, ⟪weylShift N x, weylShift N y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    weylClock N ω ^ N = 1 ∧ weylShift N ^ N = 1 ∧
    weylShift N * weylClock N ω = ω • (weylClock N ω * weylShift N) ∧
    IsWeylIrreducible (weylClock N ω) (weylShift N) := by
  intro ω
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  exact ⟨weylClock_inner hω, weylShift_inner N, weylClock_pow hω, weylShift_pow N,
    weylShift_mul_weylClock hω, weylClockShift_isWeylIrreducible hω⟩

/-- Test 1, continued: the main theorem applied to the standard pair (dimension `N`). -/
private theorem standard_pair_finrank (N : ℕ) [NeZero N] :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := by
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * I / N)) N :=
    Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  exact finrank_eq_of_isWeylIrreducible hω _ _ (weylClock_inner hω) (weylShift_inner N)
    (weylClock_pow hω) (weylShift_pow N) (weylShift_mul_weylClock hω)
    (weylClockShift_isWeylIrreducible hω)

/-- `-1` is a primitive square root of unity in `ℂ`. -/
private theorem isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂ) 2 := by
  have h := Complex.isPrimitiveRoot_exp 2 (by norm_num)
  have he : Complex.exp (2 * Real.pi * I / (2 : ℕ)) = -1 := by
    rw [show (2 * Real.pi * I / ((2 : ℕ) : ℂ)) = Real.pi * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  rwa [he] at h

/-- Test 2: for `N = 2`, `ω = -1` the clock is Pauli `Z`. -/
private theorem clock_two_eq_pauliZ (g : EuclideanSpace ℂ (Fin 2)) :
    weylClock 2 (-1) g 0 = g 0 ∧ weylClock 2 (-1) g 1 = -g 1 := by
  constructor <;> simp [weylClock_apply]

/-- Test 2: for `N = 2` the shift is Pauli `X`. -/
private theorem shift_two_eq_pauliX (g : EuclideanSpace ℂ (Fin 2)) :
    weylShift 2 g 0 = g 1 ∧ weylShift 2 g 1 = g 0 := by
  constructor
  · rfl
  · rw [weylShift_apply]; rfl

/-- Test 2: Pauli `X` and `Z` anticommute (the Weyl relation with `ω = -1`). -/
private theorem pauli_anticommute :
    weylShift 2 * weylClock 2 (-1) = -(weylClock 2 (-1) * weylShift 2) := by
  rw [weylShift_mul_weylClock isPrimitiveRoot_neg_one, neg_one_smul]

/-- Test 2: every irreducible anticommuting pair of unitary involutions is unitarily equivalent
to `(Z, X)`, and acts on a two-dimensional space. -/
private theorem qubit_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (U V : E →ₗ[ℂ] E)
    (hUunitary : ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hVunitary : ∀ x y : E, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hUsq : U ^ 2 = 1) (hVsq : V ^ 2 = 1) (hAnti : V * U = -(U * V))
    (hIrred : IsWeylIrreducible U V) :
    Module.finrank ℂ E = 2 ∧
    ∃ W : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ x : E, W (U x) = weylClock 2 (-1) (W x)) ∧ (∀ x : E, W (V x) = weylShift 2 (W x)) := by
  have hWeyl : V * U = (-1 : ℂ) • (U * V) := by rw [neg_one_smul, hAnti]
  exact ⟨finrank_eq_of_isWeylIrreducible isPrimitiveRoot_neg_one U V hUunitary hVunitary hUsq
      hVsq hWeyl hIrred,
    stoneVonNeumann_clockShift isPrimitiveRoot_neg_one U V hUunitary hVunitary hUsq hVsq hWeyl
      hIrred⟩

/-- Test 3: for `N = 3` the clock multiplies the coordinates by `1, ω, ω²`. -/
private theorem clock_three (ω : ℂ) (g : EuclideanSpace ℂ (Fin 3)) :
    weylClock 3 ω g 0 = g 0 ∧ weylClock 3 ω g 1 = ω * g 1 ∧ weylClock 3 ω g 2 = ω ^ 2 * g 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [weylClock_apply]

end Coelestis.AdvancedQuantum.StoneVonNeumannTest
