import Coelestis.NuclearPhysics.ShellModelMagicNumbers
import Mathlib.Tactic.NormNum

/-!
# Tests for NP-09 · Shell model with spin–orbit coupling (`ShellModelMagicNumbers`)

Known answers for the generated level list, capacities and energies, and witnesses that the
hypotheses of the headline theorems hold together (a gap threshold inside both windows, an
appended higher shell).
-/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics

/-! ### Known answers -/

/-- Shell `N = 1` is the `1p` doublet `p₃/₂, p₁/₂`. -/
example : shellLevels 1 = [⟨1, 1, 3⟩, ⟨1, 1, 1⟩] := by decide

/-- Shell `N = 2`: `2s₁/₂`, `1d₅/₂`, `1d₃/₂`. -/
example : shellLevels 2 = [⟨2, 0, 1⟩, ⟨2, 2, 5⟩, ⟨2, 2, 3⟩] := by decide

/-- The shells `N ≤ 7` contain 36 levels holding `Σ (N + 1)(N + 2) = 240` nucleons. -/
example : (spectrum 7).length = 36 ∧ ((spectrum 7).map Level.capacity).sum = 240 := by
  decide

/-- `⟨l·s⟩` for `1f₇/₂` and `1f₅/₂`. -/
example : (⟨3, 3, 7⟩ : Level).lDotS = 3 / 2 ∧ (⟨3, 3, 5⟩ : Level).lDotS = -2 := by
  norm_num [Level.lDotS]

/-- Energy of the `1f₇/₂` intruder: `9/2 − D·3 − C·3/2 = 1059/250` (in `ħω`). -/
example : (⟨3, 3, 7⟩ : Level).energy spinOrbitC orbitalD = 1059 / 250 := by
  norm_num [Level.energy, Level.lDotS, spinOrbitC, orbitalD]

/-- In the pure oscillator the energy is `N + 3/2`. -/
example : (⟨5, 5, 11⟩ : Level).energy 0 0 = 13 / 2 := by
  norm_num [Level.energy, Level.lDotS]

/-- Directly from the definition: the `1f₇/₂` level closes `28` with a gap larger than `1/3`. -/
example : HasGapAbove spinOrbitC orbitalD (1 / 3) (spectrum 7) ⟨3, 3, 7⟩ ∧
    occupationBelow spinOrbitC orbitalD (spectrum 7) ⟨3, 3, 7⟩ = 28 := by
  unfold HasGapAbove
  decide +kernel

/-! ### Witnesses for the headline theorems -/

/-- `g = 1/3` lies in both gap windows; with spin–orbit `28` is a closure and `40` is not. -/
example : IsShellClosure spinOrbitC orbitalD (1 / 3) (spectrum 7) 28 ∧
    ¬ IsShellClosure spinOrbitC orbitalD (1 / 3) (spectrum 7) 40 := by
  refine ⟨(magic_numbers_of_spin_orbit_spectrum (1 / 3) (by norm_num) (by norm_num) 28
    (by norm_num)).2 (by decide), fun hClosure => ?_⟩
  have := (magic_numbers_of_spin_orbit_spectrum (1 / 3) (by norm_num) (by norm_num) 40
    (by norm_num)).1 hClosure
  exact absurd this (by decide)

/-- With the same `g = 1/3` but no spin–orbit, `40` is a closure and `28` is not. -/
example : IsShellClosure 0 orbitalD (1 / 3) (spectrum 7) 40 ∧
    ¬ IsShellClosure 0 orbitalD (1 / 3) (spectrum 7) 28 := by
  refine ⟨(closures_without_spin_orbit (1 / 3) (by norm_num) (by norm_num) 40
    (by norm_num)).2 (by decide), fun hClosure => ?_⟩
  have := (closures_without_spin_orbit (1 / 3) (by norm_num) (by norm_num) 28
    (by norm_num)).1 hClosure
  exact absurd this (by decide)

/-- Appending the `N = 8` intruder `1j₁₇/₂` satisfies the higher-shell hypothesis and keeps `126`. -/
example : IsShellClosure spinOrbitC orbitalD (1 / 3) (spectrum 7 ++ [⟨8, 8, 17⟩]) 126 :=
  (magic_numbers_stable_under_higher_shells [⟨8, 8, 17⟩]
    (by intro w hw; simp at hw; subst hw; decide) (1 / 3) (by norm_num) (by norm_num) 126
    (by norm_num)).2 (by decide)

/-- The pure oscillator has closure `112` for `g = 1/2`. -/
example : IsShellClosure 0 0 (1 / 2) (spectrum 7) 112 :=
  (oscillator_closures (1 / 2) (by norm_num) 112 (by norm_num)).2 (by decide)

end CoelestisTest.NuclearPhysics
