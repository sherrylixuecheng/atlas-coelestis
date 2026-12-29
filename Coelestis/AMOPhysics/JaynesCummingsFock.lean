import Coelestis.AMOPhysics.JaynesCummings

/-!
# AM-11 · Jaynes–Cummings Hamiltonian on atom ⊗ Fock space: block decomposition

Theory: the rotating-wave Jaynes–Cummings Hamiltonian (ħ = 1)
`H = ω_c a†a + (ω_a/2) σ_z + g (a σ₊ + a† σ₋)` on `ℂ² ⊗ Fock` conserves the excitation number
`N = a†a + σ₊σ₋`. It is block diagonal: the `N = 0` block is the single state `|g, 0⟩` with
energy `−ω_a/2`, and for `N = n + 1` the block on `{|e, n⟩, |g, n + 1⟩}` is the 2×2 matrix
`jcBlock` of AM-11.1–AM-11.5.

Setting and assumptions: the Fock basis is indexed by `Bool × ℕ` (`true` = excited atom `e`,
`false` = ground `g`; photon number `n`). `jcEntry p q = ⟨p|H|q⟩` are the matrix elements of `H`
in this basis, computed from `a|n⟩ = √n |n−1⟩`, `a†|n⟩ = √(n+1)|n+1⟩`, `σ_z|e⟩ = |e⟩`,
`σ_z|g⟩ = −|g⟩`, `σ₊|g⟩ = |e⟩`, `σ₋|e⟩ = |g⟩`; each row has at most two nonzero entries.
Version: matrix elements in the number basis (no Hilbert-space closure or domain questions).
Proof sketch: case analysis on the atomic state and photon numbers.
Not covered: self-adjointness on ℓ², the counter-rotating (Rabi) terms, dissipation.
Catalogue id: AM-11 (proposed AM-11.6–AM-11.9). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Matrix elements `⟨p|H|q⟩` of the Jaynes–Cummings Hamiltonian in the atom ⊗ number basis
(`true` = `e`, `false` = `g`). -/
noncomputable def jcEntry (ωc ωa g : ℝ) : Bool × ℕ → Bool × ℕ → ℝ
  | (true, n), (true, m) => if n = m then n * ωc + ωa / 2 else 0
  | (false, n), (false, m) => if n = m then n * ωc - ωa / 2 else 0
  | (true, n), (false, m) => if m = n + 1 then g * Real.sqrt (n + 1) else 0
  | (false, m), (true, n) => if m = n + 1 then g * Real.sqrt (n + 1) else 0

/-- Excitation number `a†a + σ₊σ₋` of a basis state. -/
def jcExcitation : Bool × ℕ → ℕ
  | (true, n) => n + 1
  | (false, n) => n

/-- The basis of the excitation-`(n + 1)` block: index `0` is `|e, n⟩`, index `1` is `|g, n + 1⟩`. -/
def jcBlockState (n : ℕ) : Fin 2 → Bool × ℕ :=
  ![(true, n), (false, n + 1)]

/-- **Excitation-number conservation.** `H` has no matrix element between states of different
excitation number. -/
theorem jcEntry_eq_zero_of_excitation_ne (ωc ωa g : ℝ) (p q : Bool × ℕ)
    (hNe : jcExcitation p ≠ jcExcitation q) : jcEntry ωc ωa g p q = 0 := by
  obtain ⟨a, n⟩ := p
  obtain ⟨b, m⟩ := q
  cases a <;> cases b <;> simp only [jcEntry, jcExcitation] at hNe ⊢
  · rw [if_neg (fun h => hNe h)]
  · rw [if_neg (fun h => hNe (by omega))]
  · rw [if_neg (fun h => hNe (by omega))]
  · rw [if_neg (fun h => hNe (by omega))]

/-- **The excitation sectors.** The states of excitation number `0` are `|g, 0⟩` alone; those
of excitation number `n + 1` are exactly `|e, n⟩` and `|g, n + 1⟩`. -/
theorem jcExcitation_sectors (p : Bool × ℕ) (n : ℕ) :
    (jcExcitation p = 0 ↔ p = (false, 0)) ∧
      (jcExcitation p = n + 1 ↔ ∃ i : Fin 2, p = jcBlockState n i) := by
  obtain ⟨a, m⟩ := p
  cases a
  · refine ⟨by simp [jcExcitation], ?_⟩
    constructor
    · intro h
      exact ⟨1, by simp [jcExcitation] at h; simp [jcBlockState, h]⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all [jcBlockState, jcExcitation]
  · refine ⟨by simp [jcExcitation], ?_⟩
    constructor
    · intro h
      exact ⟨0, by simp [jcExcitation] at h; simp [jcBlockState, h]⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all [jcBlockState, jcExcitation]

/-- **Each excitation block is `jcBlock`.** On `{|e, n⟩, |g, n + 1⟩}` the Jaynes–Cummings matrix
elements are those of the 2×2 block of AM-11.1–AM-11.5. -/
theorem jcEntry_block (ωc ωa g : ℝ) (n : ℕ) (i j : Fin 2) :
    jcEntry ωc ωa g (jcBlockState n i) (jcBlockState n j) = jcBlock ωc ωa g n i j := by
  fin_cases i <;> fin_cases j <;> simp [jcEntry, jcBlockState, jcBlock]

/-- **The ground block.** `|g, 0⟩` is the only state of excitation number `0`, and
`H|g, 0⟩ = −(ω_a/2)|g, 0⟩`: every matrix element `⟨q|H|g, 0⟩` vanishes except the diagonal one. -/
theorem jcEntry_ground (ωc ωa g : ℝ) (q : Bool × ℕ) :
    jcEntry ωc ωa g q (false, 0) = if q = (false, 0) then -(ωa / 2) else 0 := by
  obtain ⟨b, m⟩ := q
  cases b
  · by_cases hm : m = 0
    · subst hm
      simp [jcEntry]
    · simp [jcEntry, hm]
  · simp [jcEntry]

end Coelestis.AMOPhysics
