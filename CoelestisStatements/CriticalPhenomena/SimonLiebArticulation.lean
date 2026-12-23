import Mathlib

/-!
# CP-21 · Correlation factorization at an articulation spin

At zero external field, conditioning on one separating Ising spin
factorizes the two sides. Global spin flip on each side interchanges
the two conditional distributions and reverses odd observables.
For arbitrary finite sides, the two-point function is then the exact
product of the correlations with the articulation spin. The general
separator with several spins needs an inequality in place of this
one-spin factorization.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

theorem simon_lieb_articulation_factorization {L R : Type*} [Fintype L] [Fintype R]
    (flipL : L ≃ L) (flipR : R ≃ R)
    (u : L → ℝ) (v : R → ℝ) (wL : Bool → L → ℝ) (wR : Bool → R → ℝ)
    (hL : ∀ x, wL false x = wL true (flipL x))
    (hR : ∀ y, wR false y = wR true (flipR y))
    (hu : ∀ x, u (flipL x) = -u x) (hv : ∀ y, v (flipR y) = -v y)
    (hZL : ∑ x, wL true x ≠ 0) (hZR : ∑ y, wR true y ≠ 0) :
    let Z := ∑ b : Bool, (∑ x, wL b x) * (∑ y, wR b y)
    let AB := (∑ b : Bool, (∑ x, wL b x * u x) * (∑ y, wR b y * v y)) / Z
    let AM := (∑ b : Bool, (if b then 1 else -1) *
      (∑ x, wL b x * u x) * ∑ y, wR b y) / Z
    let MB := (∑ b : Bool, (if b then 1 else -1) *
      (∑ x, wL b x) * ∑ y, wR b y * v y) / Z
    AB = AM * MB := by
  sorry

theorem simon_lieb_articulation_zero_observable {L R : Type*} [Fintype L] [Fintype R]
    (flipL : L ≃ L) (flipR : R ≃ R)
    (wL : Bool → L → ℝ) (wR : Bool → R → ℝ)
    (hL : ∀ x, wL false x = wL true (flipL x))
    (hR : ∀ y, wR false y = wR true (flipR y))
    (hZL : ∑ x, wL true x ≠ 0) (hZR : ∑ y, wR true y ≠ 0) :
    ((∑ b : Bool, (if b then 1 else -1) * (∑ x, wL b x) * ∑ y, wR b y) /
      (∑ b : Bool, (∑ x, wL b x) * (∑ y, wR b y))) = 0 ∧
      (∑ b : Bool, (∑ x, wL b x) * (∑ y, wR b y)) ≠ 0 := by
  sorry
end Coelestis.CriticalPhenomena
