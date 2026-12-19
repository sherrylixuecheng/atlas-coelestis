import Mathlib

/-!
# CD-09 · Twist orthogonality for a half-odd-integer spin chain

A spin (q/2) site has a local integer occupation in `Fin (q+1)`.
For odd `q` and zero total magnetization, translation reverses the sign
of the fundamental twist independently of the occupation of the wrapped site.
A translation-invariant probability distribution then gives zero twist overlap.
The higher-spin exchange-energy estimate and ground-sector selection are separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Occupation coordinates (S-S^z_j) at every site of the ring. -/
abbrev LSMHigherSpinConfig (n q : ℕ) := Fin (n + 1) → Fin (q + 1)

def lsmSpinShift {n q : ℕ} (σ : LSMHigherSpinConfig n q) : LSMHigherSpinConfig n q :=
  Fin.snoc (fun i : Fin n => σ i.succ) (σ 0)

def lsmSpinOccupation {n q : ℕ} (σ : LSMHigherSpinConfig n q) : ℕ := ∑ i, (σ i).val

def lsmSpinTwistExponent {n q : ℕ} (σ : LSMHigherSpinConfig n q) : ℕ :=
  ∑ i, i.val * (σ i).val

noncomputable def lsmSpinTwistRoot (N : ℕ) : ℂ :=
  Complex.exp ((((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) * Complex.I)

/-- At zero magnetization, the translated twist has the opposite phase. -/
theorem lsm_higher_spin_twist_sign {n q : ℕ} (hq : Odd q) (σ : LSMHigherSpinConfig n q)
    (hM : 2 * lsmSpinOccupation σ = q * (n + 1)) :
    lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent (lsmSpinShift σ) =
      -(lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ) := by
  sorry

/-- Orthogonality obtained by translating the weighted overlap sum. -/
theorem lsm_higher_spin_twist_overlap {n q : ℕ} (hq : Odd q)
    (w : LSMHigherSpinConfig n q → ℂ) (hInv : ∀ σ, w (lsmSpinShift σ) = w σ)
    (hZero : ∀ σ, w σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) :
    (∑ σ, w σ * lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ) = 0 := by
  sorry

end Coelestis.CondensedMatter
