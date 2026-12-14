import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# IC-01 · Russell–Saunders terms of equivalent electrons and Hund's rules

**Theory.** In Russell–Saunders (LS) coupling, the states of a configuration `lⁿ` of `n`
equivalent electrons group into terms `^{2S+1}L`, each spanning the `(2L+1)(2S+1)` combinations of
`M_L ∈ {−L, …, L}` and `M_S ∈ {−S, …, S}`. The terms are found by the textbook microstate method:
list every Pauli-allowed microstate, tabulate how many have each `(M_L, M_S)`, and peel off the
term boxes. For `p²` the 15 microstates give `¹S + ¹D + ³P` (`1 + 5 + 9 = 15`). Hund's rules then
pick the ground term (largest `S`, then largest `L`) and its level (`J = |L − S|` below half
filling, `J = L + S` above): `³P₀` for `p²`.

**Setting.** Finite and combinatorial. A spin-orbital of the subshell `l` is a pair
`(i, σ) : Fin (2l+1) × Bool` with `m_l = i − l` and `σ` the spin; spin projections are doubled
(`2 m_s = ±1`) so that all quantum numbers are integers, and a term `(L, 2S) : ℕ × ℕ` stands for
`^{2S+1}L`. A microstate of `lⁿ` is an `n`-element `Finset` of spin-orbitals: this encodes the
Pauli principle (no spin-orbital twice) and the indistinguishability of electrons. The
`(M_L, M_S)` table is the multiset of `(M_L, 2 M_S)` over the microstates, and "the terms are `T`"
means that this multiset equals the multiset sum of the boxes of the terms in `T`.

**Hund's rules are empirical.** They are encoded here as an explicit selection rule on a list of
terms (`IsHundGround`, `hundTwoJ`), not as a statement about energies. Nothing in this file
says that the selected level is the lowest in energy of any Hamiltonian.

**Statements.**
* the number of microstates of `lⁿ` is `C(2(2l+1), n)`;
* a multiset of terms is recovered from its `(M_L, 2 M_S)` table by the count
  `N(L,q) − N(L+1,q) − N(L,q+2) + N(L+1,q+2)` at `q = 2S`, where `N(a,b)` is the table
  multiplicity at `(M_L, 2 M_S) = (a,b)`, so a term decomposition is unique;
* `p²`: terms `¹S, ¹D, ³P` (and no other decomposition), Hund ground level `³P₀`;
* also `p³` (`⁴S, ²D, ²P`; `⁴S_{3/2}`), `p⁴` (`¹S, ¹D, ³P`; `³P₂`), `d²` (`¹S, ¹D, ¹G, ³P, ³F`;
  `³F₂`).

**Not covered.** The quantum-mechanical content of LS coupling: that the `(M_L, M_S)` table
counts the joint eigenspaces of `L_z, S_z` on the antisymmetrized space, and that each term is a
simultaneous `L²`, `S²` eigenspace (Clebsch–Gordan coupling, QM-11, and antisymmetry, QM-13, are
not used); term energies (Slater–Condon or Racah parameters, IC-02); spin–orbit splitting and the
Landé interval rule; jj coupling; exceptions to Hund's rules; configurations other than
`p²`, `p³`, `p⁴`, `d²` (the general machinery applies, but the decompositions are only computed
for these four).

**Proof sketch.** The microstate count is `Finset.card_powersetCard`. For the term-extraction
count, a box `(L', 2S')` contains `(a, b)` iff `|a| ≤ L'`, `|b| ≤ 2S'` and `b ≡ 2S' (mod 2)`, so the
four-corner count of one box at `(L, 2S)` is `1` exactly when `(L', 2S') = (L, 2S)`; the count is
additive, which gives the multiset formula by induction, and uniqueness by `Multiset.ext`. The
four tables are compared with the term boxes by kernel evaluation (`decide +kernel`, no
`native_decide`), and Hund's rules are then checked by `decide` on the (unique) term list.
Catalogue id IC-01.
-/

namespace Coelestis.Inorganic

/-- A spin-orbital of a subshell with orbital quantum number `l`: an orbital index `i : Fin (2l+1)`,
standing for `m_l = i − l ∈ {−l, …, l}`, and a spin (`true` = α, `m_s = +½`; `false` = β). -/
abbrev SpinOrbital (l : ℕ) := Fin (2 * l + 1) × Bool

/-- Magnetic quantum number `m_l = i − l` of a spin-orbital. -/
def SpinOrbital.ml {l : ℕ} (o : SpinOrbital l) : ℤ := (o.1 : ℤ) - l

/-- Twice the spin projection, `2 m_s = ±1`, of a spin-orbital (doubled to stay in `ℤ`). -/
def SpinOrbital.twoMs {l : ℕ} (o : SpinOrbital l) : ℤ := if o.2 then 1 else -1

/-- The microstates of the configuration `lⁿ` of equivalent electrons: the `n`-element sets of
spin-orbitals of the subshell. Using sets (not lists) of distinct spin-orbitals is the Pauli
principle: no spin-orbital is occupied twice, and the electrons are indistinguishable. -/
def microstates (l n : ℕ) : Finset (Finset (SpinOrbital l)) := Finset.univ.powersetCard n

/-- Total `M_L = Σ m_l` of a microstate. -/
def totalML {l : ℕ} (s : Finset (SpinOrbital l)) : ℤ := ∑ o ∈ s, o.ml

/-- Twice the total `M_S`, `2 M_S = Σ 2 m_s`, of a microstate. -/
def totalTwoMS {l : ℕ} (s : Finset (SpinOrbital l)) : ℤ := ∑ o ∈ s, o.twoMs

/-- The `(M_L, 2 M_S)` table of `lⁿ`: the multiset of `(M_L, 2 M_S)` over all microstates, so the
multiplicity of `(a, b)` is the number of microstates with `M_L = a` and `M_S = b/2`. -/
def microstateTable (l n : ℕ) : Multiset (ℤ × ℤ) :=
  (microstates l n).val.map fun s => (totalML s, totalTwoMS s)

/-- The values of `2 M_S` in a spin multiplet of total spin `S = twoS/2`:
`−2S, −2S + 2, …, 2S`. -/
def spinProjections (twoS : ℕ) : Finset ℤ :=
  (Finset.range (twoS + 1)).image fun k : ℕ => 2 * (k : ℤ) - twoS

/-- The box of a Russell–Saunders term `t = (L, 2S)`, i.e. the term `^{2S+1}L`: every pair
`(M_L, 2 M_S)` with `M_L ∈ {−L, …, L}` and `M_S ∈ {−S, …, S}`, each once. It has
`(2L + 1)(2S + 1)` entries. -/
def termBox (t : ℕ × ℕ) : Multiset (ℤ × ℤ) :=
  (Finset.Icc (-(t.1 : ℤ)) t.1 ×ˢ spinProjections t.2).val

/-- The union (multiset sum) of the boxes of a multiset `T` of terms `(L, 2S)`. -/
def termBoxSum (T : Multiset (ℕ × ℕ)) : Multiset (ℤ × ℤ) := (T.map termBox).sum

/-- The standard term-extraction count of a `(M_L, 2 M_S)` table `m` at `t = (L, q)`:
`N(L, q) − N(L+1, q) − N(L, q+2) + N(L+1, q+2)`, where `q = 2S` and `N(a,b)` is the
table multiplicity at `(M_L, 2 M_S) = (a,b)`. -/
def termCount (m : Multiset (ℤ × ℤ)) (t : ℕ × ℕ) : ℤ :=
  (m.count ((t.1 : ℤ), (t.2 : ℤ)) : ℤ) - m.count ((t.1 : ℤ) + 1, (t.2 : ℤ))
    - m.count ((t.1 : ℤ), (t.2 : ℤ) + 2) + m.count ((t.1 : ℤ) + 1, (t.2 : ℤ) + 2)

/-- **Hund's first and second rules, as a selection rule on a list of terms.** The term
`t = (L, 2S)` is selected from `T` if it belongs to `T`, has the largest `S` in `T`, and, among the
terms of that `S`, the largest `L`. This is the empirical rule as a combinatorial choice; no energy
is computed. -/
def IsHundGround (T : Multiset (ℕ × ℕ)) (t : ℕ × ℕ) : Prop :=
  t ∈ T ∧ ∀ t' ∈ T, t'.2 < t.2 ∨ (t'.2 = t.2 ∧ t'.1 ≤ t.1)

instance (T : Multiset (ℕ × ℕ)) (t : ℕ × ℕ) : Decidable (IsHundGround T t) :=
  inferInstanceAs (Decidable (t ∈ T ∧ ∀ t' ∈ T, t'.2 < t.2 ∨ (t'.2 = t.2 ∧ t'.1 ≤ t.1)))

/-- **Hund's third rule, as a selection rule.** Twice the `J` of the ground level of the term
`t = (L, 2S)` of `lⁿ`: `J = |L − S|` when the subshell is less than half filled (`n < 2l + 1`),
`J = L + S` otherwise. (At exactly half filling the Hund term has `L = 0`, where both agree.) -/
def hundTwoJ (l n : ℕ) (t : ℕ × ℕ) : ℕ :=
  if n < 2 * l + 1 then Int.natAbs (2 * (t.1 : ℤ) - t.2) else 2 * t.1 + t.2

/-- The configuration `lⁿ` has `C(2(2l+1), n)` microstates (for `p²`: `C(6, 2) = 15`). -/
theorem microstates_card (l n : ℕ) : (microstates l n).card = Nat.choose (2 * (2 * l + 1)) n := by
  simp [microstates, Finset.card_powersetCard, Nat.mul_comm]

theorem mem_spinProjections (twoS : ℕ) (b : ℤ) :
    b ∈ spinProjections twoS ↔ -(twoS : ℤ) ≤ b ∧ b ≤ twoS ∧ (b + twoS) % 2 = 0 := by
  simp only [spinProjections, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((b + twoS) / 2).toNat, by omega, by omega⟩

theorem count_termBox (t : ℕ × ℕ) (a b : ℤ) :
    (termBox t).count (a, b) =
      if -(t.1 : ℤ) ≤ a ∧ a ≤ t.1 ∧ -(t.2 : ℤ) ≤ b ∧ b ≤ t.2 ∧ (b + t.2) % 2 = 0 then 1 else 0 := by
  rw [termBox, Multiset.count_eq_of_nodup (Finset.nodup _)]
  simp only [Finset.mem_val, Finset.mem_product, Finset.mem_Icc, mem_spinProjections, and_assoc]

/-- The term-extraction count of a single box detects exactly that term. -/
theorem termCount_termBox (t s : ℕ × ℕ) :
    termCount (termBox s) t = if s = t then 1 else 0 := by
  obtain ⟨L, S⟩ := t; obtain ⟨L', S'⟩ := s
  simp only [termCount, count_termBox, Prod.mk.injEq]
  split_ifs <;> push_cast <;> omega

theorem termCount_add (m m' : Multiset (ℤ × ℤ)) (t : ℕ × ℕ) :
    termCount (m + m') t = termCount m t + termCount m' t := by
  simp only [termCount, Multiset.count_add]; push_cast; omega

/-- **The terms are determined by the `(M_L, M_S)` table.** For every multiset `T` of terms
`(L, 2S)`, the term-extraction count of the union of their boxes at `(L, 2S)` is the number of
times `(L, 2S)` occurs in `T`. Hence a decomposition of a table into term boxes, if it exists, is
unique. -/
theorem termCount_termBoxSum (T : Multiset (ℕ × ℕ)) (t : ℕ × ℕ) :
    termCount (termBoxSum T) t = T.count t := by
  induction T using Multiset.induction_on with
  | empty => simp [termBoxSum, termCount]
  | cons s T ih =>
    rw [termBoxSum, Multiset.map_cons, Multiset.sum_cons, termCount_add, ← termBoxSum, ih,
      termCount_termBox, Multiset.count_cons]
    by_cases hst : s = t
    · subst hst; simp; omega
    · simp [hst, Ne.symm hst]

theorem termBoxSum_injective {T T' : Multiset (ℕ × ℕ)} (h : termBoxSum T = termBoxSum T') :
    T = T' := by
  ext t
  have := termCount_termBoxSum T t
  rw [h, termCount_termBoxSum] at this
  exact_mod_cast this.symm

theorem isHundGround_iff_of_mem {T : Multiset (ℕ × ℕ)} {g : ℕ × ℕ} (hg : g ∈ T)
    (h : ∀ t ∈ T, IsHundGround T t ↔ t = g) (t : ℕ × ℕ) : IsHundGround T t ↔ t = g :=
  ⟨fun ht => (h t ht.1).1 ht, fun e => e ▸ (h g hg).2 rfl⟩

/-- **Terms of `p²`.** The `(M_L, M_S)` table of the 15 microstates of `p²` is the union of the
boxes of `¹S (L=0, S=0)`, `¹D (L=2, S=0)` and `³P (L=1, S=1)`: `1 + 5 + 9 = 15`. -/
theorem p2_terms : microstateTable 1 2 = termBoxSum {(0, 0), (2, 0), (1, 2)} := by
  decide +kernel

/-- **The terms of `p²` are exactly `¹S, ¹D, ³P`.** A multiset of terms reproduces the `p²`
`(M_L, M_S)` table if and only if it is `{¹S, ¹D, ³P}`. -/
theorem p2_terms_unique (T : Multiset (ℕ × ℕ)) :
    termBoxSum T = microstateTable 1 2 ↔ T = {(0, 0), (2, 0), (1, 2)} := by
  rw [p2_terms]
  exact ⟨termBoxSum_injective, fun h => h ▸ rfl⟩

/-- **Hund ground level of `p²`: `³P₀`.** For the terms `T` of `p²`, Hund's first two rules select
exactly `³P` (`L = 1`, `2S = 2`), and the third rule (less than half filled) gives `J = 0`. -/
theorem p2_ground_level (T : Multiset (ℕ × ℕ)) (hT : termBoxSum T = microstateTable 1 2) :
    (∀ t, IsHundGround T t ↔ t = (1, 2)) ∧ hundTwoJ 1 2 (1, 2) = 0 := by
  obtain rfl := termBoxSum_injective (hT.trans p2_terms)
  exact ⟨isHundGround_iff_of_mem (by decide) (by decide), by decide⟩

/-- **Terms of `p³`:** `⁴S, ²D, ²P` (`4 + 10 + 6 = 20` microstates). -/
theorem p3_terms : microstateTable 1 3 = termBoxSum {(0, 3), (2, 1), (1, 1)} := by
  decide +kernel

/-- **Hund ground level of `p³`: `⁴S_{3/2}`** (`2J = 3`; half filled, `L = 0`). -/
theorem p3_ground_level (T : Multiset (ℕ × ℕ)) (hT : termBoxSum T = microstateTable 1 3) :
    (∀ t, IsHundGround T t ↔ t = (0, 3)) ∧ hundTwoJ 1 3 (0, 3) = 3 := by
  obtain rfl := termBoxSum_injective (hT.trans p3_terms)
  exact ⟨isHundGround_iff_of_mem (by decide) (by decide), by decide⟩

/-- **Terms of `p⁴`:** the same as `p²`, `¹S, ¹D, ³P` (hole–electron equivalence, 15 microstates). -/
theorem p4_terms : microstateTable 1 4 = termBoxSum {(0, 0), (2, 0), (1, 2)} := by
  decide +kernel

/-- **Hund ground level of `p⁴`: `³P₂`** (more than half filled, `J = L + S = 2`). -/
theorem p4_ground_level (T : Multiset (ℕ × ℕ)) (hT : termBoxSum T = microstateTable 1 4) :
    (∀ t, IsHundGround T t ↔ t = (1, 2)) ∧ hundTwoJ 1 4 (1, 2) = 4 := by
  obtain rfl := termBoxSum_injective (hT.trans p4_terms)
  exact ⟨isHundGround_iff_of_mem (by decide) (by decide), by decide⟩

/-- **Terms of `d²`:** `¹S, ¹D, ¹G, ³P, ³F` (`1 + 5 + 9 + 9 + 21 = 45` microstates). -/
theorem d2_terms : microstateTable 2 2 =
    termBoxSum {(0, 0), (2, 0), (4, 0), (1, 2), (3, 2)} := by
  decide +kernel

/-- **Hund ground level of `d²`: `³F₂`** (less than half filled, `J = |L − S| = 2`). -/
theorem d2_ground_level (T : Multiset (ℕ × ℕ)) (hT : termBoxSum T = microstateTable 2 2) :
    (∀ t, IsHundGround T t ↔ t = (3, 2)) ∧ hundTwoJ 2 2 (3, 2) = 4 := by
  obtain rfl := termBoxSum_injective (hT.trans d2_terms)
  exact ⟨isHundGround_iff_of_mem (by decide) (by decide), by decide⟩

end Coelestis.Inorganic
