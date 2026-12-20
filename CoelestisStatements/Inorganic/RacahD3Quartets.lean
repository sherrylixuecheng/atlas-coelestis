import CoelestisStatements.Inorganic.RacahParameters

/-!
# IC-02 extension · the quartet terms `⁴F` and `⁴P` of `d³` from the diagonal-sum rule (statement)

**Theory.** In a free ion with a `d³` configuration the terms of maximal spin `S = 3/2` are `⁴F`
and `⁴P`. In the central-field model their electron-repulsion energies, written with Racah's
parameters `A = F₀ − 49F₄`, `B = F₂ − 5F₄`, `C = 35F₄` (IC-02), are

  `E(⁴F) = 3A − 15B = 3F⁰ − 15F₂ − 72F₄`,  `E(⁴P) = 3A = 3F⁰ − 147F₄`,

so `E(⁴P) − E(⁴F) = 15B`, the same separation as `³P − ³F` of `d²`, and neither depends on `C`.

**Which version.** The maximal-spin row `M_S = 3/2` of `d³` only, derived by Slater's
diagonal-sum method exactly as IC-02 does for `d²`. The 120 microstates are IC-01's
`microstates 2 3`; the diagonal repulsion of a three-electron determinant is IC-02's
`microstateRepulsion`, the sum over the three unordered pairs of the two-electron Slater–Condon
direct-minus-exchange terms, with IC-02's Gaunt coefficients `dGaunt` (built on Physlib's
`threeJR`). The rule is imposed on the blocks `(M_L, 2M_S) = (a, 3)`, `a ∈ ℤ`; only the boxes of
`⁴F` and `⁴P` reach `2M_S = 3` (`d3_quartet_row`), and no microstate has `2M_S > 3`
(`d3_twoMS_le`). The block `(3, 3)` holds one determinant `|2α 1α 0α|` (pure `⁴F`); the block
`(1, 3)` holds `|2α 1α −2α|` and `|2α 0α −1α|`, whose sum is `E(⁴F) + E(⁴P)`.

**Assumptions taken as given, not proved here** (as in IC-02).
* The Slater–Condon diagonal rule and the multipole expansion behind `F^k` and `c^k`; the `F^k`
  are free real numbers.
* The diagonal-sum rule (trace invariance on an `(M_L, M_S)` block, repulsion diagonal in `L, S`
  with an `M_L`-independent energy). It enters as the hypothesis linking the unknown term
  energies `E` to the determinant energies.
* The one-electron energy is common to all microstates and is omitted.

**Statements.**
* `d3_twoMS_le`: every `d³` microstate has `2M_S ≤ 3`;
* `d3_quartet_row`: the `2M_S = 3` row of the `d³` `(M_L, 2M_S)` table is the `2M_S = 3` row of
  the boxes of `⁴F` and `⁴P`;
* `d3_quartet_energies`: quartet energies `E` satisfy the diagonal-sum rule in every block
  `(a, 3)` iff `E(⁴F) = 3A − 15B` and `E(⁴P) = 3A`;
* `d3_quartet_separation`: `E(⁴P) − E(⁴F) = 15B`;
* `d3_quartet_hund`: for `B > 0`, `⁴F` lies strictly below `⁴P`;
* `d3_d2_separation_eq`: the `⁴P − ⁴F` gap of `d³` equals the `³P − ³F` gap of `d²` (IC-02).

**Not covered.** The doublet terms of `d³` (`²P, ²D (twice), ²F, ²G, ²H`; the two `²D` are not
separated by diagonal sums); the full term list of `d³` as an IC-01-style decomposition of the whole
120-microstate table (only its `2M_S = 3` row is checked); `dⁿ` for `n ≥ 4`; off-diagonal
elements, configuration interaction, spin–orbit coupling and crystal fields (Tanabe–Sugano,
IC-05); the Slater–Condon rule and the trace argument themselves.

**Proof sketch.** IC-02's `microstateRepulsion_eq` writes each determinant energy as
`F⁰ r₀ + F² r₂ + F⁴ r₄` with rational `r_k` (`repQ`). The block sums over `2M_S = 3` are then
rational numbers computed by `decide +kernel` (`(3,3)`: `3, −15/49, −72/441`; `(1,3)`:
`6, −15/49, −219/441`), which fix `E(⁴F)` and `E(⁴F) + E(⁴P)`. Conversely the Racah energies
satisfy the rule in the nine blocks with `|M_L| ≤ 4` (kernel check) and trivially outside them,
where both sides vanish. No `native_decide`.
This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Inorganic/RacahD3Quartets.lean` under the same names.

Catalogue id: IC-02 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- Sum of the diagonal repulsion energies of the `d³` microstates with
`(M_L, 2 M_S) = (a, b)`. -/
noncomputable def d3BlockSum (F0 F2 F4 : ℝ) (a b : ℤ) : ℝ :=
  ∑ s ∈ (microstates 2 3).filter (fun s => (totalML s, totalTwoMS s) = (a, b)),
    microstateRepulsion F0 F2 F4 s

/-- The maximal-spin terms `(L, 2S)` of `d³`: `⁴F` and `⁴P`. -/
def d3QuartetTerms : Multiset (ℕ × ℕ) := {(3, 3), (1, 3)}

/-- **No `d³` microstate has `M_S > 3/2`.** -/
theorem d3_twoMS_le : ∀ s ∈ microstates 2 3, totalTwoMS s ≤ 3 := by
  sorry

/-- **The maximal-spin row of `d³` is that of `⁴F + ⁴P`.** The entries of the `(M_L, 2M_S)` table
of the 120 microstates of `d³` with `2M_S = 3` are exactly those of the boxes of `⁴F` and `⁴P`. -/
theorem d3_quartet_row :
    (microstateTable 2 3).filter (fun p => p.2 = 3) =
      (termBoxSum d3QuartetTerms).filter (fun p => p.2 = 3) := by
  sorry

/-- Block sum over `ℚ`, coefficient of `F^k`. -/
def d3BlockQ (k : ℕ) (a b : ℤ) : ℚ :=
  ∑ s ∈ (microstates 2 3).filter (fun s => (totalML s, totalTwoMS s) = (a, b)), repQ k s

theorem d3BlockSum_eq (F0 F2 F4 : ℝ) (a b : ℤ) :
    d3BlockSum F0 F2 F4 a b =
      F0 * d3BlockQ 0 a b + F2 * d3BlockQ 2 a b + F4 * d3BlockQ 4 a b := by
  sorry

/-- Coefficient of `F^k` in the Racah energy of the quartet term `t` of `d³`:
`E(⁴F) = 3F⁰ − 15F²/49 − 72F⁴/441`, `E(⁴P) = 3F⁰ − 147F⁴/441`. -/
def quartetEQ (k : ℕ) (t : ℕ × ℕ) : ℚ :=
  if k = 0 then 3
  else if k = 2 then (if t = (3, 3) then -15 else 0) / 49
  else if k = 4 then (if t = (3, 3) then -72 else if t = (1, 3) then -147 else 0) / 441
  else 0

/-- Right-hand side of the diagonal-sum rule at `(a, 3)` for the Racah energies, coefficient of
`F^k`. -/
def d3RhsQ (k : ℕ) (a : ℤ) : ℚ :=
  (d3QuartetTerms.map fun t => ((termBox t).count (a, 3) : ℚ) * quartetEQ k t).sum

theorem d3QuartetTerms_sum {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    (d3QuartetTerms.map f).sum = f (3, 3) + f (1, 3) := by
  sorry

theorem d3BlockQ_eq_rhsQ_of_mem : ∀ k ∈ ({0, 2, 4} : Finset ℕ), ∀ a ∈ Finset.Icc (-4 : ℤ) 4,
    d3BlockQ k a 3 = d3RhsQ k a := by
  sorry

theorem d3_quartet_key_mem : ∀ s ∈ microstates 2 3,
    totalTwoMS s = 3 → totalML s ∈ Finset.Icc (-4 : ℤ) 4 := by
  sorry

theorem d3QuartetTerms_key_mem : ∀ t ∈ d3QuartetTerms, ∀ p ∈ termBox t,
    p.1 ∈ Finset.Icc (-4 : ℤ) 4 := by
  sorry

theorem d3BlockQ_eq_rhsQ {k : ℕ} (hk : k ∈ ({0, 2, 4} : Finset ℕ)) (a : ℤ) :
    d3BlockQ k a 3 = d3RhsQ k a := by
  sorry

/-- **Quartet term energies of `d³` from the diagonal-sum rule.** For any Slater–Condon integrals
`F⁰, F², F⁴`, an assignment `E` of energies to terms `(L, 2S)` reproduces, in every block
`(M_L, 2M_S) = (a, 3)`, the sum of the diagonal three-electron determinant repulsions as the sum
of `E` over the quartet terms whose box contains the block, if and only if
`E(⁴F) = 3A − 15B` and `E(⁴P) = 3A`. -/
theorem d3_quartet_energies (F0 F2 F4 : ℝ) (E : ℕ × ℕ → ℝ) :
    (∀ a : ℤ, d3BlockSum F0 F2 F4 a 3 =
        (d3QuartetTerms.map fun t => ((termBox t).count (a, 3) : ℝ) * E t).sum) ↔
      (E (3, 3) = 3 * racahA F0 F2 F4 - 15 * racahB F0 F2 F4 ∧
        E (1, 3) = 3 * racahA F0 F2 F4) := by
  sorry

/-- **The `⁴F–⁴P` separation of `d³` is `15B`**, independent of `A` and `C`. -/
theorem d3_quartet_separation (F0 F2 F4 : ℝ) (E : ℕ × ℕ → ℝ)
    (hRule : ∀ a : ℤ, d3BlockSum F0 F2 F4 a 3 =
        (d3QuartetTerms.map fun t => ((termBox t).count (a, 3) : ℝ) * E t).sum) :
    E (1, 3) - E (3, 3) = 15 * racahB F0 F2 F4 := by
  sorry

/-- **Hund's second rule for the `d³` quartets as an energy statement.** If `B > 0`, then `⁴F`
lies strictly below `⁴P`. -/
theorem d3_quartet_hund (F0 F2 F4 : ℝ) (E : ℕ × ℕ → ℝ)
    (hRule : ∀ a : ℤ, d3BlockSum F0 F2 F4 a 3 =
        (d3QuartetTerms.map fun t => ((termBox t).count (a, 3) : ℝ) * E t).sum)
    (hB : 0 < racahB F0 F2 F4) : E (3, 3) < E (1, 3) := by
  sorry

/-- **The `⁴P − ⁴F` gap of `d³` equals the `³P − ³F` gap of `d²`.** For the same `F⁰, F², F⁴`,
quartet energies `E` of `d³` and term energies `E₂` of `d²` that satisfy their diagonal-sum rules
(IC-02's `d2_term_energies` hypothesis for `E₂`) have equal spin-allowed `P–F` separations. -/
theorem d3_d2_separation_eq (F0 F2 F4 : ℝ) (E E₂ : ℕ × ℕ → ℝ)
    (hRule : ∀ a : ℤ, d3BlockSum F0 F2 F4 a 3 =
        (d3QuartetTerms.map fun t => ((termBox t).count (a, 3) : ℝ) * E t).sum)
    (hRule₂ : ∀ a b : ℤ, d2BlockSum F0 F2 F4 a b =
        (d2Terms.map fun t => ((termBox t).count (a, b) : ℝ) * E₂ t).sum) :
    E (1, 3) - E (3, 3) = E₂ (1, 2) - E₂ (3, 2) := by
  sorry

end Coelestis.Inorganic
