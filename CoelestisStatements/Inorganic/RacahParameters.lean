import CoelestisStatements.Inorganic.TermSymbols
import PhyslibAlpha.QuantumMechanics.AngularMomentum.Wigner3jRational

/-!
# IC-02 · Racah parameters and the term energies of `d²` (statement)

**Theory.** In a free atom or ion with a `dⁿ` configuration, the electron repulsion splits the
configuration into Russell–Saunders terms. In the central-field model every repulsion matrix
element is a combination of three radial Slater–Condon integrals `F⁰, F², F⁴`. Racah (1942)
regrouped them into the parameters

  `A = F₀ − 49 F₄`, `B = F₂ − 5 F₄`, `C = 35 F₄`, with `F₀ = F⁰`, `F₂ = F²/49`, `F₄ = F⁴/441`,

in which the term energies of `d²` take the familiar form

  `E(³F) = A − 8B`, `E(³P) = A + 7B`, `E(¹G) = A + 4B + 2C`, `E(¹D) = A − 3B + 2C`,
  `E(¹S) = A + 14B + 7C`.

**Which version.** The `d²` configuration only, derived by Slater's diagonal-sum method. The
`(M_L, M_S)` microstates of `d²` and the term boxes are those of IC-01 (`microstates 2 2`,
`termBox`; the terms of `d²` are `¹S, ¹D, ¹G, ³P, ³F`, IC-01's `d2_terms`). Each microstate
(a two-electron Slater determinant `|m_l σ, m_l' σ'|`) is given its diagonal electron-repulsion
energy by the Slater–Condon rule,

  `⟨D|1/r₁₂|D⟩ = Σ_k F^k (c^k(m,m) c^k(m',m') − δ_{σσ'} c^k(m,m')²)`,  `k = 0, 2, 4`,

the direct (`a^k`) minus the exchange (`b^k`) part, where `c^k` is the Condon–Shortley Gaunt
coefficient of `d` orbitals,

  `c^k(m, m') = (−1)^m · 5 · (2 k 2; 0 0 0) · (2 k 2; −m, m − m', m')`,

written with Physlib's Wigner 3j symbol (`PhyslibAlpha.Sl2.threeJR`, Racah's formula on the
Regge square). The diagonal-sum rule says that, in each `(M_L, M_S)` block, the sum of the
diagonal determinant energies equals the sum of the energies of the terms whose box contains
`(M_L, M_S)`. The theorem proves that the five Racah formulas are the **unique** term energies
satisfying this rule in every block: the rule determines them, and they satisfy it.

**Assumptions taken as given, not proved here.**
* The Slater–Condon diagonal rule and the multipole (Laplace) expansion of `1/r₁₂` that turn
  the repulsion of two `d` spin-orbitals into the `F^k` and `c^k` above; the `F^k` are free
  real numbers (no radial functions appear).
* The diagonal-sum rule itself (the trace of the repulsion on an `(M_L, M_S)` block is invariant
  under the change to the `L, S` coupled basis, and the repulsion is diagonal in `L, S` with an
  energy independent of `M_L, M_S`). It enters as the hypothesis linking the unknown term
  energies `E` to the determinant energies.
* The one-electron (kinetic and nuclear) energy is the same for all microstates of `d²` and is
  omitted; energies are repulsion energies only.

**Statements.**
* `dGaunt_zero`: `c⁰(m, m') = δ_{mm'}` (a check of the Gaunt coefficients);
* `d2_term_energies`: term energies `E` satisfy the diagonal-sum rule in every `(M_L, 2M_S)`
  block iff they are the five Racah formulas;
* `d2_triplet_separation`: `E(³P) − E(³F) = 15B`, independent of `A` and `C`;
* `d2_hund_ground`: for `B > 0` and `C ≥ 0`, `³F` lies strictly below every other term of `d²`
  (Hund's first two rules, now as an energy statement in this model);
* `d2_barycentre`: the sum of the repulsion energies of the 45 microstates is
  `45A − 70B + 35C`, the `(2S+1)(2L+1)`-weighted sum of the term energies.

**Not covered.** `dⁿ` for `n ≥ 3` (where the diagonal-sum method no longer separates the terms
that occur twice, e.g. `²D` of `d³`); off-diagonal repulsion elements and term mixing;
spin–orbit coupling; crystal-field effects (Tanabe–Sugano, IC-05); the derivation of the `c^k`
from integrals of spherical harmonics; the Slater–Condon rule and the trace argument
themselves (see above).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Inorganic/RacahParameters.lean` under the same names. Catalogue
id IC-02.
-/

namespace Coelestis.Inorganic

open PhyslibAlpha.Sl2

/-- The Regge square of the Wigner 3j symbol `(2 k 2; −m, m − m', m')`: rows
`(−j₁+j₂+j₃, j₁−j₂+j₃, j₁+j₂−j₃)`, `(jᵢ − mᵢ)`, `(jᵢ + mᵢ)` with `j = (2, k, 2)`. -/
def dReggeSquare (k : ℕ) (m m' : ℤ) : Fin 3 → Fin 3 → ℕ :=
  ![![k, 4 - k, k],
    ![(2 + m).toNat, ((k : ℤ) - (m - m')).toNat, (2 - m').toNat],
    ![(2 - m).toNat, ((k : ℤ) + (m - m')).toNat, (2 + m').toNat]]

/-- The Wigner 3j symbol `(2 k 2; −m, m − m', m')` (Physlib's `threeJR`), set to `0` outside the
range `k ≤ 4`, `|m|, |m'| ≤ 2`, `|m − m'| ≤ k` where it vanishes. -/
noncomputable def dThreeJ (k : ℕ) (m m' : ℤ) : ℝ :=
  if k ≤ 4 ∧ |m| ≤ 2 ∧ |m'| ≤ 2 ∧ |m - m'| ≤ k then threeJR (dReggeSquare k m m') else 0

/-- The Condon–Shortley Gaunt coefficient of two `d` orbitals,
`c^k(m, m') = (−1)^m · 5 · (2 k 2; 0 0 0) · (2 k 2; −m, m − m', m')`. -/
noncomputable def dGaunt (k : ℕ) (m m' : ℤ) : ℝ :=
  (-1 : ℝ) ^ m * 5 * dThreeJ k 0 0 * dThreeJ k m m'

/-- **`c⁰` is the Kronecker delta.** For `d` orbitals, `c⁰(m, m') = δ_{mm'}`, so the `F⁰` part of the
repulsion of any two electrons is `F⁰` minus `F⁰` for exchange in the same orbital. -/
theorem dGaunt_zero (m m' : ℤ) (hm : |m| ≤ 2) (hm' : |m'| ≤ 2) :
    dGaunt 0 m m' = if m = m' then 1 else 0 := by
  sorry

/-- The `k`-th direct-minus-exchange coefficient of two `d` spin-orbitals,
`a^k − δ_{σσ'} b^k = c^k(m,m) c^k(m',m') − δ_{σσ'} c^k(m,m')²`. -/
noncomputable def dCoulombExchange (k : ℕ) (o o' : SpinOrbital 2) : ℝ :=
  dGaunt k o.ml o.ml * dGaunt k o'.ml o'.ml - if o.2 = o'.2 then dGaunt k o.ml o'.ml ^ 2 else 0

/-- Electron repulsion between two occupied `d` spin-orbitals in terms of the Slater–Condon
integrals `F⁰, F², F⁴` (Slater–Condon rule, taken as the model). -/
noncomputable def pairRepulsion (F0 F2 F4 : ℝ) (o o' : SpinOrbital 2) : ℝ :=
  F0 * dCoulombExchange 0 o o' + F2 * dCoulombExchange 2 o o' + F4 * dCoulombExchange 4 o o'

/-- Diagonal repulsion energy of the Slater determinant of a microstate: the sum over unordered
pairs of occupied spin-orbitals. -/
noncomputable def microstateRepulsion (F0 F2 F4 : ℝ) (s : Finset (SpinOrbital 2)) : ℝ :=
  (1 / 2) * ∑ o ∈ s, ∑ o' ∈ s.erase o, pairRepulsion F0 F2 F4 o o'

/-- Sum of the diagonal repulsion energies of the `d²` microstates with
`(M_L, 2 M_S) = (a, b)`. -/
noncomputable def d2BlockSum (F0 F2 F4 : ℝ) (a b : ℤ) : ℝ :=
  ∑ s ∈ (microstates 2 2).filter (fun s => (totalML s, totalTwoMS s) = (a, b)),
    microstateRepulsion F0 F2 F4 s

/-- The terms `(L, 2S)` of `d²`: `¹S, ¹D, ¹G, ³P, ³F` (IC-01, `d2_terms`). -/
def d2Terms : Multiset (ℕ × ℕ) := {(0, 0), (2, 0), (4, 0), (1, 2), (3, 2)}

/-- Racah's `A = F₀ − 49 F₄` with `F₀ = F⁰`, `F₄ = F⁴/441`. -/
noncomputable def racahA (F0 _F2 F4 : ℝ) : ℝ := F0 - 49 * (F4 / 441)

/-- Racah's `B = F₂ − 5 F₄` with `F₂ = F²/49`, `F₄ = F⁴/441`. -/
noncomputable def racahB (_F0 F2 F4 : ℝ) : ℝ := F2 / 49 - 5 * (F4 / 441)

/-- Racah's `C = 35 F₄` with `F₄ = F⁴/441`. -/
noncomputable def racahC (_F0 _F2 F4 : ℝ) : ℝ := 35 * (F4 / 441)

def dThreeJSqQ (k : ℕ) (m m' : ℤ) : ℚ :=
  if k ≤ 4 ∧ |m| ≤ 2 ∧ |m'| ≤ 2 ∧ |m - m'| ≤ k then threeJRSqQ (dReggeSquare k m m') else 0

def dThreeJSgnSqQ (k : ℕ) (m m' : ℤ) : ℚ :=
  if k ≤ 4 ∧ |m| ≤ 2 ∧ |m'| ≤ 2 ∧ |m - m'| ≤ k then threeJRSgnSqQ (dReggeSquare k m m') else 0

/-- Proof auxiliary · IC-02.6. -/
theorem cast_dThreeJSqQ (k : ℕ) (m m' : ℤ) : (dThreeJSqQ k m m' : ℝ) = dThreeJ k m m' ^ 2 := by
  sorry

/-- Proof auxiliary · IC-02.7. -/
theorem cast_dThreeJSgnSqQ (k : ℕ) (m m' : ℤ) :
    (dThreeJSgnSqQ k m m' : ℝ) = dThreeJ k m m' * |dThreeJ k m m'| := by
  sorry

/-- Proof auxiliary · IC-02.8. -/
theorem neg_one_zpow_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  sorry

theorem dGaunt_sq (k : ℕ) (m m' : ℤ) :
    dGaunt k m m' ^ 2 = ((25 * dThreeJSqQ k 0 0 * dThreeJSqQ k m m' : ℚ) : ℝ) := by
  sorry

/-- Formalization result · IC-02.9. -/
theorem dGaunt_sgnSq (k : ℕ) (m m' : ℤ) :
    dGaunt k m m' * |dGaunt k m m'| =
      ((negOnePowQ m * 25 * dThreeJSgnSqQ k 0 0 * dThreeJSgnSqQ k m m' : ℚ) : ℝ) := by
  sorry

/-- Formalization result · IC-02.10. -/
theorem eq_of_mul_abs_eq {x y : ℝ} (h : x * |x| = y * |y|) : x = y := by
  sorry

def dGauntDiagQ (k : ℕ) (i : Fin 5) : ℚ :=
  if k = 0 then 1 else if k = 2 then ![-2, 1, 2, 1, -2] i / 7
  else if k = 4 then ![1, -4, 6, -4, 1] i / 21 else 0

/-- Proof auxiliary · IC-02.11. -/
theorem dGauntDiagQ_check : ∀ k ∈ ({0, 2, 4} : Finset ℕ), ∀ i : Fin 5,
    negOnePowQ ((i : ℤ) - 2) * 25 * dThreeJSgnSqQ k 0 0 * dThreeJSgnSqQ k ((i : ℤ) - 2) ((i : ℤ) - 2) =
      dGauntDiagQ k i * |dGauntDiagQ k i| := by
  sorry

theorem dGaunt_diag_eq {k : ℕ} (hk : k ∈ ({0, 2, 4} : Finset ℕ)) (o : SpinOrbital 2) :
    dGaunt k o.ml o.ml = dGauntDiagQ k o.1 := by
  sorry

def dGauntSqQ (k : ℕ) (i j : Fin (2 * 2 + 1)) : ℚ :=
  if k = 0 then (if i = j then 1 else 0)
  else if k = 2 then !![4, 6, 4, 0, 0; 6, 1, 1, 6, 0; 4, 1, 4, 1, 4; 0, 6, 1, 1, 6; 0, 0, 4, 6, 4] i j / 49
  else if k = 4 then !![1, 5, 15, 35, 70; 5, 16, 30, 40, 35; 15, 30, 36, 30, 15; 35, 40, 30, 16, 5;
    70, 35, 15, 5, 1] i j / 441 else 0

/-- Proof auxiliary · IC-02.12. -/
theorem dGauntSqQ_check : ∀ k ∈ ({0, 2, 4} : Finset ℕ), ∀ i j : Fin (2 * 2 + 1),
    25 * dThreeJSqQ k 0 0 * dThreeJSqQ k ((i : ℤ) - 2) ((j : ℤ) - 2) = dGauntSqQ k i j := by
  sorry

/-- Formalization result · IC-02.13. -/
theorem dGaunt_sq_eq {k : ℕ} (hk : k ∈ ({0, 2, 4} : Finset ℕ)) (o o' : SpinOrbital 2) :
    dGaunt k o.ml o'.ml ^ 2 = dGauntSqQ k o.1 o'.1 := by
  sorry

def coulQ (k : ℕ) (o o' : SpinOrbital 2) : ℚ :=
  dGauntDiagQ k o.1 * dGauntDiagQ k o'.1 - if o.2 = o'.2 then dGauntSqQ k o.1 o'.1 else 0

/-- Scientific result · IC-02.14. -/
theorem dCoulombExchange_eq {k : ℕ} (hk : k ∈ ({0, 2, 4} : Finset ℕ)) (o o' : SpinOrbital 2) :
    dCoulombExchange k o o' = coulQ k o o' := by
  sorry

def repQ (k : ℕ) (s : Finset (SpinOrbital 2)) : ℚ :=
  (1 / 2) * ∑ o ∈ s, ∑ o' ∈ s.erase o, coulQ k o o'

/-- Scientific result · IC-02.15. -/
theorem microstateRepulsion_eq (F0 F2 F4 : ℝ) (s : Finset (SpinOrbital 2)) :
    microstateRepulsion F0 F2 F4 s = F0 * repQ 0 s + F2 * repQ 2 s + F4 * repQ 4 s := by
  sorry

def blockQ (k : ℕ) (a b : ℤ) : ℚ :=
  ∑ s ∈ (microstates 2 2).filter (fun s => (totalML s, totalTwoMS s) = (a, b)), repQ k s

theorem d2BlockSum_eq (F0 F2 F4 : ℝ) (a b : ℤ) :
    d2BlockSum F0 F2 F4 a b = F0 * blockQ 0 a b + F2 * blockQ 2 a b + F4 * blockQ 4 a b := by
  sorry

def eQ (k : ℕ) (t : ℕ × ℕ) : ℚ :=
  if k = 0 then 1
  else if k = 2 then
    (if t = (3, 2) then -8 else if t = (1, 2) then 7 else if t = (4, 0) then 4
      else if t = (2, 0) then -3 else if t = (0, 0) then 14 else 0) / 49
  else if k = 4 then
    (if t = (3, 2) then -9 else if t = (1, 2) then -84 else if t = (4, 0) then 1
      else if t = (2, 0) then 36 else if t = (0, 0) then 126 else 0) / 441
  else 0

def rhsQ (k : ℕ) (a b : ℤ) : ℚ :=
  (d2Terms.map fun t => ((termBox t).count (a, b) : ℚ) * eQ k t).sum

/-- Proof auxiliary · IC-02.16. -/
theorem d2Terms_sum {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    (d2Terms.map f).sum = f (0, 0) + f (2, 0) + f (4, 0) + f (1, 2) + f (3, 2) := by
  sorry

/-- Proof auxiliary · IC-02.17. -/
theorem blockQ_eq_rhsQ_of_mem : ∀ k ∈ ({0, 2, 4} : Finset ℕ), ∀ a ∈ Finset.Icc (-4 : ℤ) 4,
    ∀ b ∈ Finset.Icc (-2 : ℤ) 2, blockQ k a b = rhsQ k a b := by
  sorry

/-- Proof auxiliary · IC-02.18. -/
theorem microstate_key_mem : ∀ s ∈ microstates 2 2,
    totalML s ∈ Finset.Icc (-4 : ℤ) 4 ∧ totalTwoMS s ∈ Finset.Icc (-2 : ℤ) 2 := by
  sorry

/-- Proof auxiliary · IC-02.19. -/
theorem termBox_key_mem : ∀ t ∈ d2Terms, ∀ p ∈ termBox t,
    p.1 ∈ Finset.Icc (-4 : ℤ) 4 ∧ p.2 ∈ Finset.Icc (-2 : ℤ) 2 := by
  sorry

/-- Formalization result · IC-02.20. -/
theorem blockQ_eq_rhsQ {k : ℕ} (hk : k ∈ ({0, 2, 4} : Finset ℕ)) (a b : ℤ) :
    blockQ k a b = rhsQ k a b := by
  sorry

/-- **Term energies of `d²` from the diagonal-sum rule.** For any Slater–Condon integrals
`F⁰, F², F⁴`, an assignment `E` of energies to terms `(L, 2S)` reproduces, in every
`(M_L, 2 M_S)` block, the sum of the diagonal determinant repulsions as the sum of `E` over the
terms of `d²` whose box contains the block, if and only if
`E(³F) = A − 8B`, `E(³P) = A + 7B`, `E(¹G) = A + 4B + 2C`, `E(¹D) = A − 3B + 2C` and
`E(¹S) = A + 14B + 7C`. -/
theorem d2_term_energies (F0 F2 F4 : ℝ) (E : ℕ × ℕ → ℝ) :
    (∀ a b : ℤ, d2BlockSum F0 F2 F4 a b =
        (d2Terms.map fun t => ((termBox t).count (a, b) : ℝ) * E t).sum) ↔
      (E (3, 2) = racahA F0 F2 F4 - 8 * racahB F0 F2 F4 ∧
        E (1, 2) = racahA F0 F2 F4 + 7 * racahB F0 F2 F4 ∧
        E (4, 0) = racahA F0 F2 F4 + 4 * racahB F0 F2 F4 + 2 * racahC F0 F2 F4 ∧
        E (2, 0) = racahA F0 F2 F4 - 3 * racahB F0 F2 F4 + 2 * racahC F0 F2 F4 ∧
        E (0, 0) = racahA F0 F2 F4 + 14 * racahB F0 F2 F4 + 7 * racahC F0 F2 F4) := by
  sorry

/-- **The spin-allowed `³F–³P` separation of `d²` is `15B`**, independent of `A` and `C`. -/
theorem d2_triplet_separation (F0 F2 F4 : ℝ) (E : ℕ × ℕ → ℝ)
    (hRule : ∀ a b : ℤ, d2BlockSum F0 F2 F4 a b =
        (d2Terms.map fun t => ((termBox t).count (a, b) : ℝ) * E t).sum) :
    E (1, 2) - E (3, 2) = 15 * racahB F0 F2 F4 := by
  sorry

/-- **Hund's rule for `d²` as an energy statement.** If `B > 0` and `C ≥ 0`, then `³F` is strictly
the lowest term of `d²`. -/
theorem d2_hund_ground (F0 F2 F4 : ℝ) (E : ℕ × ℕ → ℝ)
    (hRule : ∀ a b : ℤ, d2BlockSum F0 F2 F4 a b =
        (d2Terms.map fun t => ((termBox t).count (a, b) : ℝ) * E t).sum)
    (hB : 0 < racahB F0 F2 F4) (hC : 0 ≤ racahC F0 F2 F4) :
    ∀ t ∈ d2Terms, t ≠ (3, 2) → E (3, 2) < E t := by
  sorry

/-- Formalization result · IC-02.21. -/
theorem repQ_total : ∀ k ∈ ({0, 2, 4} : Finset ℕ),
    ∑ s ∈ microstates 2 2, repQ k s = if k = 0 then 45 else if k = 2 then -70 / 49 else -630 / 441 := by
  sorry

/-- **Barycentre of `d²`.** The diagonal repulsions of the 45 microstates add up to
`45A − 70B + 35C`; with the term energies of `d2_term_energies` this is
`Σ (2S+1)(2L+1) E(^{2S+1}L)`, so the weighted mean term energy is `A − 14B/9 + 7C/9`. -/
theorem d2_barycentre (F0 F2 F4 : ℝ) :
    ∑ s ∈ microstates 2 2, microstateRepulsion F0 F2 F4 s =
      45 * racahA F0 F2 F4 - 70 * racahB F0 F2 F4 + 35 * racahC F0 F2 F4 := by
  sorry

end Coelestis.Inorganic
