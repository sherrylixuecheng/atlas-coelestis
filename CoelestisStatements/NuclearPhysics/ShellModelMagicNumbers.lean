import Mathlib.Data.Finset.Insert
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# NP-09 · Shell model with spin–orbit coupling: the magic numbers from a spectrum

The nuclear shell model with a strong spin–orbit force (Mayer 1949; Haxel, Jensen and Suess 1949)
reproduces the magic numbers `2, 8, 20, 28, 50, 82, 126`. Here the magic numbers are an *output*:
they are read off from the gaps of an explicit single-particle spectrum, not built into the
definitions.

## Setting (finite spectrum, exact rationals)

* Levels of one kind of nucleon in an isotropic harmonic oscillator, recorded as `(N, l, 2j)`:
  shells `N = 0, …, 7`, orbitals `l = N, N − 2, …, 0 or 1`, and `j = l ± 1/2` (only `j = 1/2` for
  `l = 0`). `spectrum Nmax` generates this list from the rule; no ordering is supplied.
* Energy in units of `ħω` (oscillator plus the Nilsson `l²` and spin–orbit terms):
  `ε(N, l, j) = N + 3/2 − D (l(l + 1) − N(N + 3)/2) − C ⟨l·s⟩`, with `⟨l·s⟩ = l/2` for
  `j = l + 1/2` and `−(l + 1)/2` for `j = l − 1/2`. `l(l + 1) − N(N + 3)/2` is `l(l + 1)` minus its
  average over shell `N`.
* The model inputs are the parameters, fixed explicitly: `C = 13/100` (`spinOrbitC`, Nilsson
  `κ = 0.065`) and `D = 23/1000` (`orbitalD`, `κμ = 0.023`), in the usual range of the Nilsson
  model. A level holds `2j + 1` nucleons (Pauli principle).
* A *shell closure with gap larger than `g`* at particle number `n` (`IsShellClosure`) means: some
  level `v` has no level with energy in `(ε v, ε v + g]`, and the levels with energy at most `ε v`
  hold `n` nucleons in all. This definition does not depend on any sorting of the levels and
  treats degenerate levels together.

## Results

* `magic_numbers_of_spin_orbit_spectrum`: for every gap threshold `311/1000 ≤ g < 357/1000`, the
  shell closures up to `126` are exactly `2, 8, 20, 28, 50, 82, 126`.
* `magic_numbers_stable_under_higher_shells`: the same holds after appending any levels of
  oscillator shells `8 ≤ N ≤ 74`, so the truncation at `N = 7` does not change the result.
  `higher_shell_energy_gt`: all such levels lie above energy `8 ħω`.
* `oscillator_closures`: without spin–orbit and `l²` terms (`C = D = 0`), for any `g < 1`, the
  closures up to `168` are the oscillator numbers `2, 8, 20, 40, 70, 112, 168`.
* `closures_without_spin_orbit`: with `C = 0` and the same `D`, for `161/500 ≤ g < 207/500`, the
  closures up to `126` are `2, 8, 20, 40, 70, 92`: the `l²` term alone does not produce
  `28, 50, 82, 126`.

Proof sketch: the energies are explicit rationals; the closure sets at the two ends of each gap
window are computed by kernel evaluation (`decide +kernel`) and transported to every threshold
inside the window by monotonicity of the gap condition. Shells above `N = 7` are bounded below
by `N + 3/2 − D N(N − 1)/2 − C N/2 > 8`.

## Not covered

Woods–Saxon or other realistic potentials and the diagonalization that gives single-particle
energies; a whole region of parameters `(C, D)` (only one point is proved); the full oscillator
tower (the `l²` term makes the energy unbounded below for very large `N`, so shells beyond
`N = 74` are excluded); magic numbers above `126` (such as the predicted `184`); differences
between protons and neutrons (Coulomb term) and subshell closures.

Catalogue id: NP-09. Written by Claude Opus 5.5 medium.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/NuclearPhysics/ShellModelMagicNumbers.lean` under the same names.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- A single-particle level `(N, l, 2j)`: oscillator shell `N`, orbital angular momentum `l` and
twice the total angular momentum `twoJ = 2j`. -/
structure Level where
  N : ℕ
  l : ℕ
  twoJ : ℕ
deriving DecidableEq

/-- Pauli capacity `2j + 1` of a level. -/
def Level.capacity (v : Level) : ℕ := v.twoJ + 1

/-- Expectation value `⟨l·s⟩`: `l/2` for `j = l + 1/2` and `−(l + 1)/2` for `j = l − 1/2`. -/
def Level.lDotS (v : Level) : ℚ :=
  if v.twoJ = 2 * v.l + 1 then (v.l : ℚ) / 2 else -((v.l : ℚ) + 1) / 2

/-- Single-particle energy in units of `ħω`:
`N + 3/2 − D (l(l + 1) − N(N + 3)/2) − C ⟨l·s⟩`. -/
def Level.energy (C D : ℚ) (v : Level) : ℚ :=
  (v.N : ℚ) + 3 / 2 - D * ((v.l : ℚ) * ((v.l : ℚ) + 1) - (v.N : ℚ) * ((v.N : ℚ) + 3) / 2)
    - C * v.lDotS

/-- The levels of oscillator shell `N`: `l = N, N − 2, …` and `j = l ± 1/2` (`j = 1/2` for
`l = 0`). -/
def shellLevels (N : ℕ) : List Level :=
  ((List.range (N + 1)).filter fun l => l % 2 = N % 2).flatMap fun l =>
    if l = 0 then [⟨N, 0, 1⟩] else [⟨N, l, 2 * l + 1⟩, ⟨N, l, 2 * l - 1⟩]

/-- All levels of oscillator shells `0, …, Nmax`. -/
def spectrum (Nmax : ℕ) : List Level := (List.range (Nmax + 1)).flatMap shellLevels

/-- Spin–orbit strength `C = 13/100` (in units of `ħω`). -/
def spinOrbitC : ℚ := 13 / 100

/-- Strength `D = 23/1000` of the centred `l²` term (in units of `ħω`). -/
def orbitalD : ℚ := 23 / 1000

/-- Number of nucleons that fill all levels of `L` with energy at most that of `v`. -/
def occupationBelow (C D : ℚ) (L : List Level) (v : Level) : ℕ :=
  ((L.filter fun w => w.energy C D ≤ v.energy C D).map Level.capacity).sum

/-- No level of `L` has energy in `(ε v, ε v + g]`. -/
def HasGapAbove (C D g : ℚ) (L : List Level) (v : Level) : Prop :=
  ∀ w ∈ L, w.energy C D ≤ v.energy C D ∨ v.energy C D + g < w.energy C D

/-- `n` is a shell closure of the spectrum `L` with gap larger than `g`. -/
def IsShellClosure (C D g : ℚ) (L : List Level) (n : ℕ) : Prop :=
  ∃ v ∈ L, HasGapAbove C D g L v ∧ occupationBelow C D L v = n

/-! ### Results -/

/-- **Higher shells lie above.** Every level of an oscillator shell `8 ≤ N ≤ 74` (any `l ≤ N`, any
`j`) has energy above `8 ħω` for the parameters `C = 13/100`, `D = 23/1000`. -/
theorem higher_shell_energy_gt (v : Level) (hShellLow : 8 ≤ v.N) (hShellHigh : v.N ≤ 74)
    (hOrbital : v.l ≤ v.N) : 8 < v.energy spinOrbitC orbitalD := by
  sorry

/-- **Magic numbers with higher shells included.** Append to the `N ≤ 7` spectrum any levels of
oscillator shells `8 ≤ N ≤ 74`. With `C = 13/100`, `D = 23/1000` and any gap threshold
`311/1000 ≤ g < 357/1000`, the shell closures up to `126` are exactly `2, 8, 20, 28, 50, 82, 126`. -/
theorem magic_numbers_stable_under_higher_shells (M : List Level)
    (hHigher : ∀ w ∈ M, 8 ≤ w.N ∧ w.N ≤ 74 ∧ w.l ≤ w.N) (g : ℚ) (hLow : 311 / 1000 ≤ g)
    (hHigh : g < 357 / 1000) (n : ℕ) (hn : n ≤ 126) :
    IsShellClosure spinOrbitC orbitalD g (spectrum 7 ++ M) n ↔
      n ∈ ({2, 8, 20, 28, 50, 82, 126} : Finset ℕ) := by
  sorry

/-- **Magic numbers from the spin–orbit spectrum.** For the oscillator shells `N ≤ 7` with
`C = 13/100`, `D = 23/1000` and any gap threshold `311/1000 ≤ g < 357/1000`, the shell closures up
to `126` are exactly `2, 8, 20, 28, 50, 82, 126`. -/
theorem magic_numbers_of_spin_orbit_spectrum (g : ℚ) (hLow : 311 / 1000 ≤ g)
    (hHigh : g < 357 / 1000) (n : ℕ) (hn : n ≤ 126) :
    IsShellClosure spinOrbitC orbitalD g (spectrum 7) n ↔
      n ∈ ({2, 8, 20, 28, 50, 82, 126} : Finset ℕ) := by
  sorry

/-- **Pure oscillator.** Without spin–orbit and `l²` terms (`C = D = 0`), for any gap threshold
`g < 1`, the shell closures of the shells `N ≤ 7` up to `168` are exactly the oscillator numbers
`2, 8, 20, 40, 70, 112, 168`. -/
theorem oscillator_closures (g : ℚ) (hg : g < 1) (n : ℕ) (hn : n ≤ 168) :
    IsShellClosure 0 0 g (spectrum 7) n ↔
      n ∈ ({2, 8, 20, 40, 70, 112, 168} : Finset ℕ) := by
  sorry

/-- **No spin–orbit, same `l²` term.** With `C = 0`, `D = 23/1000` and any gap threshold
`161/500 ≤ g < 207/500`, the shell closures of the shells `N ≤ 7` up to `126` are exactly
`2, 8, 20, 40, 70, 92`; in particular `28, 50, 82, 126` are not closures. -/
theorem closures_without_spin_orbit (g : ℚ) (hLow : 161 / 500 ≤ g) (hHigh : g < 207 / 500)
    (n : ℕ) (hn : n ≤ 126) :
    IsShellClosure 0 orbitalD g (spectrum 7) n ↔
      n ∈ ({2, 8, 20, 40, 70, 92} : Finset ℕ) := by
  sorry

end Coelestis.NuclearPhysics
