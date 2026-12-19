import Mathlib

/-!
# NE-16 · Exact finite-path moments for a corrected network current

The recursive path expectation sums all paths of n transitions
using an initial law and transition weights. For a stationary
law and a corrected increment with zero conditional drift,
the expectation of accumulated current is zero and its second
moment is n times the stationary one-step second moment.
A continuous-time statement additionally needs the Poisson clock
and a comparison with the original uncorrected current.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.Nonequilibrium

noncomputable def networkPathExpectation {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ) :
    ℕ → (V → ℝ → ℝ) → ℝ
  | 0, f => ∑ i, π i * f i 0
  | n + 1, f => networkPathExpectation P π d n
      (fun i s => ∑ j, P i j * f j (s + d i j))

private theorem networkPathExpectation_add {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (n : ℕ) (f g : V → ℝ → ℝ) :
    networkPathExpectation P π d n (fun i s => f i s + g i s) =
      networkPathExpectation P π d n f + networkPathExpectation P π d n g := by
  induction n generalizing f g with
  | zero => simp only [networkPathExpectation, mul_add, Finset.sum_add_distrib]
  | succ n ih =>
    simp only [networkPathExpectation, mul_add, Finset.sum_add_distrib]
    exact ih _ _

theorem network_path_stationary_marginal {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hstat : ∀ j, (∑ i, π i * P i j) = π j) (n : ℕ) (f : V → ℝ) :
    networkPathExpectation P π d n (fun i _ => f i) = ∑ i, π i * f i := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [networkPathExpectation]
    rw [ih]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul, hstat]

theorem network_path_corrected_moments {V : Type*} [Fintype V]
    (P : V → V → ℝ) (π : V → ℝ) (d : V → V → ℝ)
    (hrow : ∀ i, (∑ j, P i j) = 1)
    (hstat : ∀ j, (∑ i, π i * P i j) = π j)
    (hcenter : ∀ i, (∑ j, P i j * d i j) = 0) (n : ℕ) :
    networkPathExpectation P π d n (fun _ s => s) = 0 ∧
    networkPathExpectation P π d n (fun _ s => s ^ 2) =
      (n : ℝ) * ∑ i, π i * ∑ j, P i j * d i j ^ 2 := by
  let b (i : V) := ∑ j, P i j * d i j ^ 2
  have hlin (i : V) (s : ℝ) : (∑ j, P i j * (s + d i j)) = s := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow, hcenter,
      one_mul, add_zero]
  have hsq (i : V) (s : ℝ) : (∑ j, P i j * (s + d i j) ^ 2) = s ^ 2 + b i := by
    calc
      _ = ∑ j, (P i j * s ^ 2 + (2 * s) * (P i j * d i j) + P i j * d i j ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hrow, hcenter, one_mul, mul_zero, add_zero, b]
  induction n with
  | zero => simp [networkPathExpectation]
  | succ n ih =>
    simp only [networkPathExpectation, hlin, hsq]
    refine ⟨ih.1, ?_⟩
    rw [networkPathExpectation_add, network_path_stationary_marginal P π d hstat, ih.2]
    push_cast
    dsimp [b]
    ring

end Coelestis.Nonequilibrium