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

/-! ### Computable closure lists (proof-only) -/

/-- Closure numbers with gap strictly larger than `g`, one entry per level. -/
private def closureNumbers (C D g : ℚ) (L : List Level) : List ℕ :=
  (L.filter fun v => L.all fun w =>
      decide (w.energy C D ≤ v.energy C D ∨ v.energy C D + g < w.energy C D)).map
    (occupationBelow C D L)

/-- Closure numbers with gap at least `b`, one entry per level. -/
private def closureNumbersGE (C D b : ℚ) (L : List Level) : List ℕ :=
  (L.filter fun v => L.all fun w =>
      decide (w.energy C D ≤ v.energy C D ∨ v.energy C D + b ≤ w.energy C D)).map
    (occupationBelow C D L)

/-- A closure with gap larger than `g` is a closure with gap larger than any `a ≤ g`. -/
private lemma mem_closureNumbers_of_le {C D a g : ℚ} {L : List Level} {n : ℕ}
    (hClosure : IsShellClosure C D g L n) (hLe : a ≤ g) : n ∈ closureNumbers C D a L := by
  obtain ⟨v, hv, hGap, rfl⟩ := hClosure
  simp only [closureNumbers, List.mem_map, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
  refine ⟨v, ⟨hv, fun w hw => ?_⟩, rfl⟩
  rcases hGap w hw with hBelow | hAbove
  · exact Or.inl hBelow
  · exact Or.inr (by linarith)

/-- A closure with gap at least `b` is a closure with gap larger than any `g < b`. -/
private lemma isShellClosure_of_mem_GE {C D b g : ℚ} {L : List Level} {n : ℕ}
    (hMem : n ∈ closureNumbersGE C D b L) (hLt : g < b) : IsShellClosure C D g L n := by
  simp only [closureNumbersGE, List.mem_map, List.mem_filter, List.all_eq_true,
    decide_eq_true_eq] at hMem
  obtain ⟨v, ⟨hv, hGap⟩, rfl⟩ := hMem
  refine ⟨v, hv, fun w hw => ?_, rfl⟩
  rcases hGap w hw with hBelow | hAbove
  · exact Or.inl hBelow
  · exact Or.inr (by linarith)

private lemma occupationBelow_append (C D : ℚ) (L M : List Level) (v : Level) :
    occupationBelow C D (L ++ M) v = occupationBelow C D L v + occupationBelow C D M v := by
  simp [occupationBelow, List.filter_append, List.map_append, List.sum_append]

private lemma occupationBelow_eq_zero {C D : ℚ} {M : List Level} {v : Level}
    (hAbove : ∀ w ∈ M, v.energy C D < w.energy C D) : occupationBelow C D M v = 0 := by
  have hNil : (M.filter fun w => w.energy C D ≤ v.energy C D) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w hw
    simpa using hAbove w hw
  simp [occupationBelow, hNil]

/-! ### Facts about the spectrum computed by kernel evaluation -/

private lemma so_closures_low :
    closureNumbers spinOrbitC orbitalD (311 / 1000) (spectrum 7) =
      [2, 8, 20, 28, 50, 126, 82, 240] := by
  decide +kernel

private lemma so_closures_high :
    closureNumbersGE spinOrbitC orbitalD (357 / 1000) (spectrum 7) =
      [2, 8, 20, 28, 50, 126, 82, 240] := by
  decide +kernel

/-- Every level whose closure number is at most `126` lies at least `357/1000` below `8`. -/
private lemma so_low_levels_below_eight :
    ∀ v ∈ spectrum 7, occupationBelow spinOrbitC orbitalD (spectrum 7) v ≤ 126 →
      v.energy spinOrbitC orbitalD + 357 / 1000 ≤ 8 := by
  decide +kernel

/-- The levels below energy `8` hold more than `126` nucleons. -/
private lemma so_occupation_below_eight :
    126 < (((spectrum 7).filter fun w => w.energy spinOrbitC orbitalD ≤ 8).map
      Level.capacity).sum := by
  decide +kernel

private lemma no_so_closures_low :
    closureNumbers 0 orbitalD (161 / 500) (spectrum 7) =
      [2, 8, 8, 20, 40, 40, 70, 92, 92, 198, 138, 138, 240, 240, 220, 220] := by
  decide +kernel

private lemma no_so_closures_high :
    closureNumbersGE 0 orbitalD (207 / 500) (spectrum 7) =
      [2, 8, 8, 20, 40, 40, 70, 92, 92, 198, 138, 138, 240, 240, 220, 220] := by
  decide +kernel

private lemma oscillator_gaps_at_least_one :
    ∀ v ∈ spectrum 7, ∀ w ∈ spectrum 7,
      w.energy 0 0 ≤ v.energy 0 0 ∨ v.energy 0 0 + 1 ≤ w.energy 0 0 := by
  decide +kernel

private lemma oscillator_occupations :
    (spectrum 7).map (occupationBelow 0 0 (spectrum 7)) =
      [2, 8, 8, 20, 20, 20, 40, 40, 40, 40, 70, 70, 70, 70, 70, 112, 112, 112, 112, 112, 112,
        168, 168, 168, 168, 168, 168, 168, 240, 240, 240, 240, 240, 240, 240, 240] := by
  decide +kernel

/-! ### Results -/

/-- **Higher shells lie above.** Every level of an oscillator shell `8 ≤ N ≤ 74` (any `l ≤ N`, any
`j`) has energy above `8 ħω` for the parameters `C = 13/100`, `D = 23/1000`. -/
theorem higher_shell_energy_gt (v : Level) (hShellLow : 8 ≤ v.N) (hShellHigh : v.N ≤ 74)
    (hOrbital : v.l ≤ v.N) : 8 < v.energy spinOrbitC orbitalD := by
  have hl0 : (0 : ℚ) ≤ v.l := by positivity
  have hlN : (v.l : ℚ) ≤ v.N := by exact_mod_cast hOrbital
  have hN8 : (8 : ℚ) ≤ v.N := by exact_mod_cast hShellLow
  have hN74 : (v.N : ℚ) ≤ 74 := by exact_mod_cast hShellHigh
  have hLS : v.lDotS ≤ (v.l : ℚ) / 2 := by
    unfold Level.lDotS
    split_ifs
    · exact le_rfl
    · linarith
  have hSq : (v.l : ℚ) * ((v.l : ℚ) + 1) ≤ (v.N : ℚ) * ((v.N : ℚ) + 1) :=
    mul_le_mul hlN (by linarith) (by linarith) (by linarith)
  have hWindow : 0 ≤ ((v.N : ℚ) - 8) * (74 - (v.N : ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold Level.energy spinOrbitC orbitalD
  nlinarith

/-- **Magic numbers with higher shells included.** Append to the `N ≤ 7` spectrum any levels of
oscillator shells `8 ≤ N ≤ 74`. With `C = 13/100`, `D = 23/1000` and any gap threshold
`311/1000 ≤ g < 357/1000`, the shell closures up to `126` are exactly `2, 8, 20, 28, 50, 82, 126`. -/
theorem magic_numbers_stable_under_higher_shells (M : List Level)
    (hHigher : ∀ w ∈ M, 8 ≤ w.N ∧ w.N ≤ 74 ∧ w.l ≤ w.N) (g : ℚ) (hLow : 311 / 1000 ≤ g)
    (hHigh : g < 357 / 1000) (n : ℕ) (hn : n ≤ 126) :
    IsShellClosure spinOrbitC orbitalD g (spectrum 7 ++ M) n ↔
      n ∈ ({2, 8, 20, 28, 50, 82, 126} : Finset ℕ) := by
  have hAboveEight : ∀ w ∈ M, 8 < w.energy spinOrbitC orbitalD := fun w hw =>
    higher_shell_energy_gt w (hHigher w hw).1 (hHigher w hw).2.1 (hHigher w hw).2.2
  -- A level at or above `8` already has more than `126` nucleons below it.
  have hBig : ∀ v : Level, 8 < v.energy spinOrbitC orbitalD →
      126 < occupationBelow spinOrbitC orbitalD (spectrum 7) v := by
    intro v hv
    refine lt_of_lt_of_le so_occupation_below_eight ?_
    unfold occupationBelow
    refine List.Sublist.sum_le_sum ((List.monotone_filter_right _ ?_).map _)
      (fun _ _ => Nat.zero_le _)
    intro w hw
    simp only [decide_eq_true_eq] at hw ⊢
    linarith
  -- For a level of `L` with closure number at most `126`, the appended levels change nothing.
  have hGapIff : ∀ v ∈ spectrum 7, occupationBelow spinOrbitC orbitalD (spectrum 7) v ≤ 126 →
      (HasGapAbove spinOrbitC orbitalD g (spectrum 7 ++ M) v ↔
        HasGapAbove spinOrbitC orbitalD g (spectrum 7) v) ∧
      occupationBelow spinOrbitC orbitalD (spectrum 7 ++ M) v =
        occupationBelow spinOrbitC orbitalD (spectrum 7) v := by
    intro v hv hOcc
    have hLowE := so_low_levels_below_eight v hv hOcc
    have hFar : ∀ w ∈ M, v.energy spinOrbitC orbitalD + g < w.energy spinOrbitC orbitalD :=
      fun w hw => by linarith [hAboveEight w hw]
    refine ⟨⟨fun hGap w hw => hGap w (List.mem_append_left _ hw), fun hGap w hw => ?_⟩, ?_⟩
    · rcases List.mem_append.1 hw with hwL | hwM
      · exact hGap w hwL
      · exact Or.inr (hFar w hwM)
    · rw [occupationBelow_append,
        occupationBelow_eq_zero (M := M) (fun w hw => by linarith [hFar w hw]), Nat.add_zero]
  constructor
  · rintro ⟨v, hv, hGap, hOccEq⟩
    rcases List.mem_append.1 hv with hvL | hvM
    · have hOccL : occupationBelow spinOrbitC orbitalD (spectrum 7) v ≤ 126 := by
        have := occupationBelow_append spinOrbitC orbitalD (spectrum 7) M v
        omega
      obtain ⟨hIff, hEq⟩ := hGapIff v hvL hOccL
      have hClosure : IsShellClosure spinOrbitC orbitalD g (spectrum 7) n :=
        ⟨v, hvL, hIff.1 hGap, hEq ▸ hOccEq⟩
      have hMem := mem_closureNumbers_of_le hClosure hLow
      rw [so_closures_low] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have h126 := hBig v (hAboveEight v hvM)
      have := occupationBelow_append spinOrbitC orbitalD (spectrum 7) M v
      omega
  · intro hMagic
    have hMem : n ∈ closureNumbersGE spinOrbitC orbitalD (357 / 1000) (spectrum 7) := by
      rw [so_closures_high]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hMagic
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    obtain ⟨v, hvL, hGap, hOccEq⟩ := isShellClosure_of_mem_GE hMem hHigh
    obtain ⟨hIff, hEq⟩ := hGapIff v hvL (hOccEq ▸ hn)
    exact ⟨v, List.mem_append_left _ hvL, hIff.2 hGap, hEq.trans hOccEq⟩

/-- **Magic numbers from the spin–orbit spectrum.** For the oscillator shells `N ≤ 7` with
`C = 13/100`, `D = 23/1000` and any gap threshold `311/1000 ≤ g < 357/1000`, the shell closures up
to `126` are exactly `2, 8, 20, 28, 50, 82, 126`. -/
theorem magic_numbers_of_spin_orbit_spectrum (g : ℚ) (hLow : 311 / 1000 ≤ g)
    (hHigh : g < 357 / 1000) (n : ℕ) (hn : n ≤ 126) :
    IsShellClosure spinOrbitC orbitalD g (spectrum 7) n ↔
      n ∈ ({2, 8, 20, 28, 50, 82, 126} : Finset ℕ) := by
  simpa using
    magic_numbers_stable_under_higher_shells [] (by simp) g hLow hHigh n hn

/-- **Pure oscillator.** Without spin–orbit and `l²` terms (`C = D = 0`), for any gap threshold
`g < 1`, the shell closures of the shells `N ≤ 7` up to `168` are exactly the oscillator numbers
`2, 8, 20, 40, 70, 112, 168`. -/
theorem oscillator_closures (g : ℚ) (hg : g < 1) (n : ℕ) (hn : n ≤ 168) :
    IsShellClosure 0 0 g (spectrum 7) n ↔
      n ∈ ({2, 8, 20, 40, 70, 112, 168} : Finset ℕ) := by
  have hGapAll : ∀ v ∈ spectrum 7, HasGapAbove 0 0 g (spectrum 7) v := by
    intro v hv w hw
    rcases oscillator_gaps_at_least_one v hv w hw with hBelow | hAbove
    · exact Or.inl hBelow
    · exact Or.inr (by linarith)
  have hOcc : n ∈ (spectrum 7).map (occupationBelow 0 0 (spectrum 7)) ↔
      n ∈ ({2, 8, 20, 40, 70, 112, 168} : Finset ℕ) := by
    rw [oscillator_occupations]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> intro hCase <;> omega
  rw [← hOcc, List.mem_map]
  constructor
  · rintro ⟨v, hv, -, hEq⟩
    exact ⟨v, hv, hEq⟩
  · rintro ⟨v, hv, hEq⟩
    exact ⟨v, hv, hGapAll v hv, hEq⟩

/-- **No spin–orbit, same `l²` term.** With `C = 0`, `D = 23/1000` and any gap threshold
`161/500 ≤ g < 207/500`, the shell closures of the shells `N ≤ 7` up to `126` are exactly
`2, 8, 20, 40, 70, 92`; in particular `28, 50, 82, 126` are not closures. -/
theorem closures_without_spin_orbit (g : ℚ) (hLow : 161 / 500 ≤ g) (hHigh : g < 207 / 500)
    (n : ℕ) (hn : n ≤ 126) :
    IsShellClosure 0 orbitalD g (spectrum 7) n ↔
      n ∈ ({2, 8, 20, 40, 70, 92} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hClosure
    have hMem := mem_closureNumbers_of_le hClosure hLow
    rw [no_so_closures_low] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    omega
  · intro hMagic
    apply isShellClosure_of_mem_GE _ hHigh
    rw [no_so_closures_high]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end Coelestis.NuclearPhysics
