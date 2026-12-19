import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# NP-18 · First-order isobaric multiplet mass equation

For one isobaric analogue multiplet, write `n = 2T` and index its weights by
`i = 0, ..., n`, so the isospin projection is `T_z = i - T`. Neighbouring nonzero
weight states are connected by the isospin raising map with nonzero coefficients.
The unperturbed mass is common to the multiplet. The projected charge-preserving
first-order perturbation acts on each weight line by the mass shift.

A sum of weight-zero tensor components of ranks 0, 1 and 2 is annihilated by
three commutators with the raising map. We use that operator identity as the
rank restriction. Evaluating it along the weight ladder and cancelling the
nonzero ladder coefficients gives zero third mass differences. Consequently
the first-order masses are quadratic in the isospin projection.

The input is the projected first-order operator on a single multiplet.
The theorem does not derive that operator from a nuclear force, handle mixing
between multiplets, or estimate corrections beyond first order.
-/

namespace Coelestis.NuclearPhysics

private theorem raise_commutator_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (raise K : Module.End ℝ V) {x xNext y yNext : V} {w v a b : ℝ}
    (hx : raise x = w • xNext) (hy : raise y = v • yNext)
    (hKx : K x = a • y) (hKxNext : K xNext = b • yNext) :
    ⁅raise, K⁆ x = (a * v - w * b) • yNext := by
  change raise (K x) - K (raise x) = _
  rw [hKx, hx, map_smul, map_smul, hy, hKxNext, smul_smul, smul_smul, sub_smul]

/-- The triple raising commutator implies the first-order quadratic mass law on
one isospin multiplet. Complex state spaces can also be treated as real vector spaces. -/
theorem isobaric_multiplet_mass_equation
    {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (raise perturbation : Module.End ℝ V) (state : ℕ → V) (ladder mass : ℕ → ℝ)
    (commonMass : ℝ)
    (hState : ∀ i ≤ n, state i ≠ 0)
    (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hShift : ∀ i ≤ n, perturbation (state i) = (mass i - commonMass) • state i)
    (hRank : ⁅raise, ⁅raise, ⁅raise, perturbation⁆⁆⁆ = 0) :
    ∃ a b c : ℝ, ∀ i : ℕ, i ≤ n →
      mass i = a + b * ((i : ℝ) - (n : ℝ) / 2) + c * ((i : ℝ) - (n : ℝ) / 2)^2 := by
  let shift (i : ℕ) := mass i - commonMass
  let first (i : ℕ) := shift i * ladder i - ladder i * shift (i + 1)
  let second (i : ℕ) := first i * ladder (i + 1) - ladder i * first (i + 1)
  have hFirst (i : ℕ) (hi : i + 1 ≤ n) :
      ⁅raise, perturbation⁆ (state i) = first i • state (i + 1) :=
    raise_commutator_step raise perturbation (hRaise i (by omega)) (hRaise i (by omega))
      (hShift i (by omega)) (hShift (i + 1) hi)
  have hSecond (i : ℕ) (hi : i + 2 ≤ n) :
      ⁅raise, ⁅raise, perturbation⁆⁆ (state i) = second i • state (i + 2) :=
    raise_commutator_step raise ⁅raise, perturbation⁆
      (hRaise i (by omega)) (hRaise (i + 1) (by omega))
      (hFirst i (by omega)) (hFirst (i + 1) hi)
  have hDifference (i : ℕ) (hi : i + 3 ≤ n) :
      mass (i + 3) - 3 * mass (i + 2) + 3 * mass (i + 1) - mass i = 0 := by
    have hThird := raise_commutator_step raise ⁅raise, ⁅raise, perturbation⁆⁆
      (hRaise i (by omega)) (hRaise (i + 2) (by omega))
      (hSecond i (by omega)) (hSecond (i + 1) hi)
    rw [hRank, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hThird
    have hCoeff := hThird.resolve_right (hState (i + 3) hi)
    have hProduct : ladder i * ladder (i + 1) * ladder (i + 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hLadder i (by omega)) (hLadder (i + 1) (by omega)))
        (hLadder (i + 2) (by omega))
    apply (mul_eq_zero.mp (show ladder i * ladder (i + 1) * ladder (i + 2) *
      (mass (i + 3) - 3 * mass (i + 2) + 3 * mass (i + 1) - mass i) = 0 by
        dsimp [second, first, shift] at hCoeff
        linear_combination -hCoeff)).resolve_left hProduct
  let c := (mass 2 - 2 * mass 1 + mass 0) / 2
  let d := mass 1 - mass 0 - c
  have hSequence (i : ℕ) (hi : i ≤ n) : mass i = mass 0 + d * i + c * (i : ℝ)^2 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hsmall : i < 3
      · interval_cases i <;> norm_num [d, c] <;> ring
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 3 := ⟨i - 3, by omega⟩
        have h0 := ih j (by omega) (by omega)
        have h1 := ih (j + 1) (by omega) (by omega)
        have h2 := ih (j + 2) (by omega) (by omega)
        have h3 := hDifference j hi
        push_cast at h1 h2 ⊢
        linear_combination h3 + h0 - 3 * h1 + 3 * h2
  let T := (n : ℝ) / 2
  refine ⟨mass 0 + d * T + c * T^2, d + 2 * c * T, c, fun i hi => ?_⟩
  rw [hSequence i hi]
  change mass 0 + d * i + c * (i : ℝ)^2 =
    mass 0 + d * T + c * T^2 + (d + 2 * c * T) * ((i : ℝ) - T) + c * ((i : ℝ) - T)^2
  ring

end Coelestis.NuclearPhysics
