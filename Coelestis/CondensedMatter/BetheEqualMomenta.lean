import Coelestis.CondensedMatter.BetheSeparatedNonvanishing
import Coelestis.CondensedMatter.BetheTwoMagnonNonvanishing
import Mathlib.Tactic

/-!
# Nonvanishing of coordinate Bethe states and coinciding quasi-momenta (CD-56)

Theory: the periodic coordinate Bethe wave of CD-56 satisfies the eigenvector equation whenever
the multiplied Bethe equations hold; it is an eigenvector only if it is nonzero.
Setting: the wave with the CD-56 amplitudes, any number of magnons.
Proved: relabelling the quasi-momenta multiplies the wave by the permutation sign; the wave
vanishes when two quasi-momenta coincide; an explicit solution of the Bethe equations on four
sites whose state is zero; for `m² ≤ L` and nonzero quasi-momenta the state is nonzero exactly
when they are distinct (the regularity condition of CD-89 is not needed).
Proof sketch: reindex the permutation sum; order the quasi-momenta by the real part of
`1 / (z - 1)`, which increases by one across a vanishing pair numerator.
Not covered: rings shorter than `m²`, existence of solutions, completeness.
Catalogue id: CD-56. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Equiv

/-- Relabelling the quasi-momenta by `τ` multiplies the Bethe wave by the sign of `τ`. -/
theorem betheBulkWave_relabel {m : ℕ} (z : Fin m → ℂ) (τ : Perm (Fin m)) (x : Fin m → ℤ) :
    betheBulkWave (z ∘ τ) (betheScatteringAmplitude (z ∘ τ)) x =
      ((↑(Perm.sign τ) : ℤ) : ℂ) * betheBulkWave z (betheScatteringAmplitude z) x := by
  have hUnit : ((↑(Perm.sign τ) : ℤ) : ℂ) * ((↑(Perm.sign τ) : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> rw [h] <;> norm_num
  have hTerm (σ : Perm (Fin m)) :
      betheScatteringAmplitude (z ∘ τ) σ * betheBulkMonomial (z ∘ τ) σ x =
        ((↑(Perm.sign τ) : ℤ) : ℂ) *
          (betheScatteringAmplitude z (τ * σ) * betheBulkMonomial z (τ * σ) x) := by
    have hSign : ((↑(Perm.sign (τ * σ)) : ℤ) : ℂ) =
        ((↑(Perm.sign τ) : ℤ) : ℂ) * ((↑(Perm.sign σ) : ℤ) : ℂ) := by
      rw [Perm.sign_mul, Units.val_mul, Int.cast_mul]
    simp only [betheScatteringAmplitude, betheBulkMonomial, Function.comp_apply, Perm.mul_apply]
    rw [hSign]
    linear_combination (-((↑(Perm.sign σ) : ℤ) : ℂ) *
      (∏ p ∈ betheOrderedPairs m, bethePairNumerator (z (τ (σ p.1))) (z (τ (σ p.2)))) *
      ∏ i, z (τ (σ i)) ^ x i) * hUnit
  unfold betheBulkWave
  rw [Finset.sum_congr rfl fun σ _ => hTerm σ, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    fun σ => betheScatteringAmplitude z σ * betheBulkMonomial z σ x

/-- Two equal quasi-momenta make the Bethe wave vanish identically. -/
theorem betheBulkWave_eq_zero_of_equal {m : ℕ} (z : Fin m → ℂ) {a b : Fin m} (hab : a ≠ b)
    (hEqual : z a = z b) (x : Fin m → ℤ) :
    betheBulkWave z (betheScatteringAmplitude z) x = 0 := by
  have hInvariant : z ∘ (swap a b : Perm (Fin m)) = z := by
    funext i
    rcases eq_or_ne i a with rfl | hia
    · simp [hEqual]
    · rcases eq_or_ne i b with rfl | hib
      · simp [hEqual]
      · simp [swap_apply_of_ne_of_ne hia hib]
  have h := betheBulkWave_relabel z (swap a b) x
  rw [hInvariant, Perm.sign_swap hab] at h
  push_cast at h
  linear_combination h / 2

/-- The multiplied Bethe equations do not imply a nonzero state: two equal quasi-momenta
`exp (iπ/4)` on four sites solve them, all pair numerators are nonzero, and the state is zero. -/
theorem bethe_equations_zero_state_counterexample :
    ∃ z : Fin 2 → ℂ, (∀ i, z i ≠ 0) ∧ betheEquationsMul 4 z ∧
      (∀ i j, bethePairNumerator (z i) (z j) ≠ 0) ∧
      xxxSectorState (L := 4) (betheBulkWave z (betheScatteringAmplitude z)) = 0 := by
  let ζ : ℂ := Complex.exp (Real.pi / 4 * Complex.I)
  have hPower : ζ ^ 4 = -1 := by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    have hArg : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
      push_cast
      ring
    rw [hArg, Complex.exp_pi_mul_I]
  have hOne : ζ ≠ 1 := by
    intro h
    rw [h] at hPower
    norm_num at hPower
  have hPair : bethePairNumerator ζ ζ ≠ 0 := by
    have hSquare : bethePairNumerator ζ ζ = (ζ - 1) ^ 2 := by
      unfold bethePairNumerator
      ring
    rw [hSquare]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hOne)
  refine ⟨fun _ => ζ, fun _ => Complex.exp_ne_zero _, ?_, fun _ _ => hPair, ?_⟩
  · intro j
    have hCard : (Finset.univ.erase j : Finset (Fin 2)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    simp only [Finset.prod_const, hCard, pow_one, hPower]
    ring
  · funext s
    unfold xxxSectorState
    split_ifs
    · exact betheBulkWave_eq_zero_of_equal _ (show (0 : Fin 2) ≠ 1 by decide) rfl _
    · rfl

/-- On three or more sites a two-magnon state is nonzero exactly for distinct quasi-momenta. -/
theorem bethe_two_magnon_state_ne_zero_iff {L : ℕ} (hL : 3 ≤ L) (z : Fin 2 → ℂ) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 ↔
      z 0 ≠ z 1 := by
  refine ⟨fun h hEqual => h ?_, bethe_two_magnon_state_ne_zero hL z⟩
  funext s
  unfold xxxSectorState
  split_ifs
  · exact betheBulkWave_eq_zero_of_equal _ (show (0 : Fin 2) ≠ 1 by decide) hEqual _
  · rfl

/-- A vanishing pair numerator shifts `1 / (z - 1)` by one. -/
theorem bethePairNumerator_zero_shift {a b : ℂ} (hab : a ≠ b)
    (hZero : bethePairNumerator a b = 0) : (b - 1)⁻¹ = (a - 1)⁻¹ + 1 := by
  unfold bethePairNumerator at hZero
  have ha : a - 1 ≠ 0 := by
    intro h
    have hOne : a = 1 := sub_eq_zero.mp h
    subst hOne
    exact hab (by linear_combination -hZero)
  have hb : b - 1 ≠ 0 := by
    intro h
    have hOne : b = 1 := sub_eq_zero.mp h
    subst hOne
    exact hab (by linear_combination -hZero)
  field_simp
  linear_combination -hZero

/-- With at least `m²` sites and nonzero quasi-momenta, the coordinate Bethe state is nonzero
exactly when the quasi-momenta are distinct. -/
theorem bethe_state_ne_zero_iff_injective {L m : ℕ} (hL : m * m ≤ L) (z : Fin m → ℂ)
    (hz : ∀ i, z i ≠ 0) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 ↔
      Function.Injective z := by
  constructor
  · intro hState a b hEqual
    by_contra hab
    apply hState
    funext s
    unfold xxxSectorState
    split_ifs
    · exact betheBulkWave_eq_zero_of_equal z hab hEqual _
    · rfl
  · intro hInjective hState
    let key : Fin m → ℝ := fun i => -((z i - 1)⁻¹).re
    let τ : Perm (Fin m) := Tuple.sort key
    have hMonotone : Monotone (key ∘ τ) := Tuple.monotone_sort key
    have hRegular : ∀ i j, i < j → bethePairNumerator ((z ∘ τ) i) ((z ∘ τ) j) ≠ 0 := by
      intro i j hij hZero
      have hDistinct : z (τ i) ≠ z (τ j) := fun h =>
        hij.ne (τ.injective (hInjective h))
      have hShift := congrArg Complex.re (bethePairNumerator_zero_shift hDistinct hZero)
      rw [Complex.add_re, Complex.one_re] at hShift
      have hOrder : -((z (τ i) - 1)⁻¹).re ≤ -((z (τ j) - 1)⁻¹).re := hMonotone hij.le
      linarith
    refine bethe_separated_state_ne_zero hL (z ∘ τ) (fun i => hz (τ i))
      (hInjective.comp τ.injective) hRegular ?_
    funext s
    have hValue := congrFun hState s
    unfold xxxSectorState at hValue ⊢
    split_ifs at hValue ⊢ with hCard
    · rw [betheBulkWave_relabel, hValue]
      simp
    · rfl

end Coelestis.CondensedMatter
