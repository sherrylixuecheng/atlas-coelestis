import CoelestisStatements.ClassicalMechanics.RestrictedThreeBodyCollinearAssembly
import Mathlib.Tactic

/-!
# CM-27 equal-mass check

The midpoint between the two equal primaries is the unique central collinear
equilibrium, and the assembly gives it a positive real linearized eigenvalue.
-/

set_option autoImplicit false

namespace CoelestisTest.ClassicalMechanics

open Coelestis.ClassicalMechanics

example :
    (∀ x : ℝ, -(1 / 2) < x → x < 1 / 2 →
        (crtbpPotentialX (1 / 2) x 0 = 0 ↔ x = 0)) ∧
      (∃ ν : ℝ, 0 < ν ∧ (crtbpLinearization (1 / 2) 0 0).charpoly.IsRoot ν) := by
  obtain ⟨left, middle, right, hLeft, hMid₁, hMid₂, hRight, hRoots, hUnstable⟩ :=
    crtbp_collinear_equilibria (1 / 2) (by norm_num) (by norm_num)
  have hX₀ : crtbpPotentialX (1 / 2) 0 0 = 0 := by
    have hEqual : crtbpR₁ (1 / 2) 0 0 = crtbpR₂ (1 / 2) 0 0 := by
      unfold crtbpR₁ crtbpR₂
      congr 1
      norm_num
    rw [crtbpPotentialX, hEqual]
    ring
  have hY (x : ℝ) : crtbpPotentialY (1 / 2) x 0 = 0 := by simp [crtbpPotentialY]
  have hZero := (hRoots 0).mp ⟨by norm_num, by norm_num, hX₀, hY _⟩
  have hMiddle : (0 : ℝ) = middle := by
    rcases hZero with h | h | h
    · linarith
    · exact h
    · linarith
  refine ⟨fun x hx₁ hx₂ => ?_, hUnstable 0 (Or.inr (Or.inl hMiddle))⟩
  constructor
  · intro hX
    rcases (hRoots x).mp ⟨hx₁.ne', (show x < 1 - (1 / 2 : ℝ) by linarith).ne, hX, hY _⟩
      with h | h | h
    · linarith
    · exact h.trans hMiddle.symm
    · linarith
  · rintro rfl
    exact hX₀

end CoelestisTest.ClassicalMechanics
