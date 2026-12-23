import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# OR-12 · Woodward–Hoffmann rules for thermal suprafacial cycloadditions

**Theory.** Woodward and Hoffmann's orbital-symmetry selection rule for concerted
cycloadditions: in the ground state the suprafacial–suprafacial [2+2] cycloaddition is
symmetry-forbidden and the suprafacial–suprafacial [4+2] (Diels–Alder) cycloaddition is
allowed. This file states the rule in the orbital-correlation form for a Hückel model.

**Setting.** One π (p) orbital per carbon, energies in a frame with the Coulomb integral
`α = 0`. A Hückel Hamiltonian is a real matrix; a bond carries a negative resonance integral.

* [2+2]. Sites `0, 1` are ethylene A (`a₁, a₂`) and sites `2, 3` are ethylene B (`b₁, b₂`),
  with `a₁` above `b₁` and `a₂` above `b₂` (suprafacial on both components). The reactant has
  the two π bonds `a₁a₂`, `b₁b₂` with integral `β < 0`; the product cyclobutane has the two
  new σ bonds `a₁b₁`, `a₂b₂` with integral `β' < 0`. The two mirror planes of the
  supra-supra approach are `σ₁` (bisects both π bonds: `a₁ ↔ a₂`, `b₁ ↔ b₂`) and `σ₂`
  (between the molecules: `a₁ ↔ b₁`, `a₂ ↔ b₂`). The symmetry-adapted orbitals are
  `SA = (1, 1, -1, -1)` (symmetric under `σ₁`, antisymmetric under `σ₂`) and
  `AS = (1, -1, 1, -1)`.
* [4+2]. Sites `0..3` are butadiene C1–C4 and sites `4, 5` are ethylene C5, C6. The reactant
  has the bonds C1C2, C2C3, C3C4 and C5C6 with integral `β < 0`; the product cyclohexene has
  the new σ bonds C1C5, C4C6 and the new π bond C2C3 with integral `β' < 0`. The preserved
  mirror swaps C1 ↔ C4, C2 ↔ C3 and C5 ↔ C6.

**Results.**
* `cycloaddition22_forced_crossing` (forbidden): along *every* continuous path of 4 × 4
  Hamiltonians from the [2+2] reactant to the product that keeps both mirror symmetries, the
  `SA` and `AS` orbitals stay eigenvectors and become degenerate at some point of the path.
  `SA` is bonding (`β`) in the reactant and antibonding (`-β'`) in the product, `AS` the
  reverse, so an occupied reactant orbital must cross an empty one. Because the two orbitals
  have opposite `σ₂` parity, their coupling vanishes along the path (SY-19), so the crossing
  is not avoided: the ground configuration correlates with a doubly excited product
  configuration.
* `cycloaddition42_linear_path_gapped` (allowed): the straight-line symmetric path from the
  [4+2] reactant to the product has a nonsingular Hamiltonian at every point. For a real
  symmetric path this means no orbital crosses the nonbonding level `α = 0`, so the three
  occupied (negative-energy) orbitals of the six-electron reactant pass continuously into the
  three occupied product orbitals. The determinant is `-(M₁ + M₂)²` with `M₁, M₂` the weights
  of the two perfect matchings of the six-cycle, which never vanishes for `β, β' < 0`.

**Assumptions as hypotheses.** Signs of the resonance integrals (`hβ`, `hβ'`), continuity of
the path (`hCont`) and the preserved mirror symmetries (`hSym₁`, `hSym₂`) are explicit
hypotheses. Hermiticity of the path is not needed for the [2+2] theorem.

**Version.** Orbital-correlation (Longuet-Higgins–Abrahamson / Woodward–Hoffmann) form in a
nearest-neighbour Hückel model, with the electron count fixed by the physical system (four
electrons for [2+2], six for [4+2]) and occupation in order of orbital energy; the occupation
rule itself is not formalized. This formulation was chosen by the project owner
(2026-12-19).

**Not covered.** The aromatic-transition-state (Dewar–Zimmerman) form, where the cyclic
transition-state array is a Hückel 4-cycle (antiaromatic) or 6-cycle (aromatic) as in OR-02;
the frontier-orbital (Fukui) form; the state-correlation form (compare OR-03.4).
Photochemical [2+2], suprafacial–antarafacial modes, the general
`4q + 2` / `4r` rule for `[m+n]` with arbitrary `m, n`, sigmatropic shifts, real orbital
overlaps, σ-framework orbitals, electron interaction, activation energies and geometry. The
[4+2] theorem exhibits one symmetric gapped path; it does not show that every symmetric
path is gapped (that is false in general).

References: Hoffmann and Woodward, J. Am. Chem. Soc. 87, 2046 (1965),
doi:10.1021/ja01087a034; Hoffmann and Woodward, Acc. Chem. Res. 1, 17 (1968),
doi:10.1021/ar50001a003. Catalogue id: not yet assigned (extends SY-13, SY-19, OR-03).
Statement draft by Claude Opus 5.5 medium.

**Proof sketch.** [2+2]: the joint `(σ₁, σ₂)` symmetry sectors spanned by `SA` and `AS` are
one-dimensional, so a matrix commuting with both mirrors maps `SA` to `(H SA)₀ • SA` and `AS` to
`(H AS)₀ • AS`. The difference of these coordinate eigenvalues is continuous on `[0, 1]`, equals
`2β < 0` at `t = 0` and `-2β' > 0` at `t = 1`; the intermediate value theorem gives the
crossing. [4+2]: the path matrix is the weighted six-cycle with determinant
`-(p³ + q r²)²`, `p = (1 - t)β`, `q = (1 - t)β + tβ'`, `r = tβ'`, and `p³ + q r² < 0`.
Proof written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Organic

open Matrix Set

/-! ### [2+2]: two ethylenes, sites `a₁ a₂ b₁ b₂` -/

/-- Mirror `σ₁` bisecting both π bonds: `a₁ ↔ a₂`, `b₁ ↔ b₂`. -/
def mirrorBisect22 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Mirror `σ₂` between the two ethylenes: `a₁ ↔ b₁`, `a₂ ↔ b₂`. -/
def mirrorBetween22 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

/-- Reactant Hückel matrix: π bonds `a₁a₂` and `b₁b₂` with resonance integral `β`. -/
def reactant22 (β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, β, 0, 0;
     β, 0, 0, 0;
     0, 0, 0, β;
     0, 0, β, 0]

/-- Product (cyclobutane) Hückel matrix: new σ bonds `a₁b₁` and `a₂b₂` with integral `β'`. -/
def product22 (β' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, β', 0;
     0, 0, 0, β';
     β', 0, 0, 0;
     0, β', 0, 0]

/-- Orbital symmetric under `σ₁` and antisymmetric under `σ₂`: `π_A - π_B` in the reactant
(bonding) and `σ₁* + σ₂*`-type in the product (antibonding). -/
def orbitalSA22 : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Orbital antisymmetric under `σ₁` and symmetric under `σ₂`. -/
def orbitalAS22 : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- A matrix commuting with both [2+2] mirrors maps `SA` to a multiple of itself. -/
private lemma mulVec_orbitalSA22 (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hSym₁ : Commute mirrorBisect22 M) (hSym₂ : Commute mirrorBetween22 M) :
    M *ᵥ orbitalSA22 = (M *ᵥ orbitalSA22) 0 • orbitalSA22 := by
  have hσ₁ : mirrorBisect22 *ᵥ orbitalSA22 = orbitalSA22 := by
    ext i; fin_cases i <;>
      simp [mirrorBisect22, orbitalSA22, mulVec, dotProduct, Fin.sum_univ_four]
  have hσ₂ : mirrorBetween22 *ᵥ orbitalSA22 = -orbitalSA22 := by
    ext i; fin_cases i <;>
      simp [mirrorBetween22, orbitalSA22, mulVec, dotProduct, Fin.sum_univ_four]
  have e₁ : mirrorBisect22 *ᵥ (M *ᵥ orbitalSA22) = M *ᵥ orbitalSA22 := by
    rw [mulVec_mulVec, hSym₁.eq, ← mulVec_mulVec, hσ₁]
  have e₂ : mirrorBetween22 *ᵥ (M *ᵥ orbitalSA22) = -(M *ᵥ orbitalSA22) := by
    rw [mulVec_mulVec, hSym₂.eq, ← mulVec_mulVec, hσ₂, mulVec_neg]
  generalize M *ᵥ orbitalSA22 = w at e₁ e₂ ⊢
  have a₁ := congrFun e₁ 1
  have a₃ := congrFun e₁ 3
  have a₂ := congrFun e₂ 2
  have a₄ := congrFun e₂ 3
  simp [mirrorBisect22, mirrorBetween22, mulVec, dotProduct, Fin.sum_univ_four] at a₁ a₂ a₃ a₄
  ext i; fin_cases i <;> simp [orbitalSA22] <;> linarith

/-- A matrix commuting with both [2+2] mirrors maps `AS` to a multiple of itself. -/
private lemma mulVec_orbitalAS22 (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hSym₁ : Commute mirrorBisect22 M) (hSym₂ : Commute mirrorBetween22 M) :
    M *ᵥ orbitalAS22 = (M *ᵥ orbitalAS22) 0 • orbitalAS22 := by
  have hσ₁ : mirrorBisect22 *ᵥ orbitalAS22 = -orbitalAS22 := by
    ext i; fin_cases i <;>
      simp [mirrorBisect22, orbitalAS22, mulVec, dotProduct, Fin.sum_univ_four]
  have hσ₂ : mirrorBetween22 *ᵥ orbitalAS22 = orbitalAS22 := by
    ext i; fin_cases i <;>
      simp [mirrorBetween22, orbitalAS22, mulVec, dotProduct, Fin.sum_univ_four]
  have e₁ : mirrorBisect22 *ᵥ (M *ᵥ orbitalAS22) = -(M *ᵥ orbitalAS22) := by
    rw [mulVec_mulVec, hSym₁.eq, ← mulVec_mulVec, hσ₁, mulVec_neg]
  have e₂ : mirrorBetween22 *ᵥ (M *ᵥ orbitalAS22) = M *ᵥ orbitalAS22 := by
    rw [mulVec_mulVec, hSym₂.eq, ← mulVec_mulVec, hσ₂]
  generalize M *ᵥ orbitalAS22 = w at e₁ e₂ ⊢
  have a₁ := congrFun e₁ 1
  have a₃ := congrFun e₁ 3
  have a₂ := congrFun e₂ 2
  have a₄ := congrFun e₂ 3
  simp [mirrorBisect22, mirrorBetween22, mulVec, dotProduct, Fin.sum_univ_four] at a₁ a₂ a₃ a₄
  ext i; fin_cases i <;> simp [orbitalAS22] <;> linarith

/-- **[2+2] supra-supra is thermally forbidden (orbital correlation).** Along any continuous
path of Hückel Hamiltonians from two ethylenes (`β < 0`) to cyclobutane (`β' < 0`) that keeps
both mirror symmetries, the `SA` and `AS` orbitals have the same energy at some point. -/
theorem cycloaddition22_forced_crossing (β β' : ℝ) (hβ : β < 0) (hβ' : β' < 0)
    (H : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (hCont : ContinuousOn H (Icc 0 1))
    (hSym₁ : ∀ t ∈ Icc (0 : ℝ) 1, Commute mirrorBisect22 (H t))
    (hSym₂ : ∀ t ∈ Icc (0 : ℝ) 1, Commute mirrorBetween22 (H t))
    (hReactant : H 0 = reactant22 β) (hProduct : H 1 = product22 β') :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ e : ℝ,
      H t *ᵥ orbitalSA22 = e • orbitalSA22 ∧ H t *ᵥ orbitalAS22 = e • orbitalAS22 := by
  have hcoord : ∀ v : Fin 4 → ℝ,
      Continuous fun M : Matrix (Fin 4) (Fin 4) ℝ => (M *ᵥ v) 0 :=
    fun v => (continuous_apply 0).comp (continuous_id.matrix_mulVec continuous_const)
  set f : ℝ → ℝ := fun t => (H t *ᵥ orbitalSA22) 0 - (H t *ᵥ orbitalAS22) 0 with hf
  have hfCont : ContinuousOn f (Icc 0 1) :=
    ((hcoord _).comp_continuousOn hCont).sub ((hcoord _).comp_continuousOn hCont)
  have hf0 : f 0 = 2 * β := by
    simp [hf, hReactant, reactant22, orbitalSA22, orbitalAS22, mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  have hf1 : f 1 = -2 * β' := by
    simp [hf, hProduct, product22, orbitalSA22, orbitalAS22, mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  have hzero : (0 : ℝ) ∈ Icc (f 0) (f 1) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hfCont hzero
  refine ⟨t, ht, (H t *ᵥ orbitalSA22) 0, mulVec_orbitalSA22 _ (hSym₁ t ht) (hSym₂ t ht), ?_⟩
  have hEq : (H t *ᵥ orbitalAS22) 0 = (H t *ᵥ orbitalSA22) 0 := by
    simp only [hf] at hft; linarith
  rw [← hEq]
  exact mulVec_orbitalAS22 _ (hSym₁ t ht) (hSym₂ t ht)

/-! ### [4+2]: butadiene C1–C4 (sites 0–3) and ethylene C5, C6 (sites 4, 5) -/

/-- The mirror of the supra-supra Diels–Alder approach: C1 ↔ C4, C2 ↔ C3, C5 ↔ C6. -/
def mirror42 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0]

/-- Reactant Hückel matrix: butadiene bonds C1C2, C2C3, C3C4 and ethylene C5C6, integral `β`. -/
def reactant42 (β : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, β, 0, 0, 0, 0;
     β, 0, β, 0, 0, 0;
     0, β, 0, β, 0, 0;
     0, 0, β, 0, 0, 0;
     0, 0, 0, 0, 0, β;
     0, 0, 0, 0, β, 0]

/-- Product (cyclohexene) Hückel matrix: σ bonds C1C5, C4C6 and π bond C2C3, integral `β'`. -/
def product42 (β' : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 0, β', 0;
     0, 0, β', 0, 0, 0;
     0, β', 0, 0, 0, 0;
     0, 0, 0, 0, 0, β';
     β', 0, 0, 0, 0, 0;
     0, 0, 0, β', 0, 0]

/-- Straight-line interpolation `(1 - t) R + t P` between two Hückel matrices. -/
def linearPath {ι : Type*} (R P : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ :=
  (1 - t) • R + t • P

/-- Determinant of the weighted six-cycle `1-2-3-4-6-5-1` with weights `p, q, p, r, p, r`. -/
private lemma det_sixCycle (p q r : ℝ) :
    (!![0, p, 0, 0, r, 0;
        p, 0, q, 0, 0, 0;
        0, q, 0, p, 0, 0;
        0, 0, p, 0, 0, r;
        r, 0, 0, 0, 0, p;
        0, 0, 0, r, p, 0] : Matrix (Fin 6) (Fin 6) ℝ).det = -(p ^ 3 + q * r ^ 2) ^ 2 := by
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **[4+2] supra-supra is thermally allowed (orbital correlation).** The straight-line path
from butadiene + ethylene to cyclohexene keeps the mirror symmetry, stays real symmetric, and
is nonsingular at every point: no orbital crosses the nonbonding level. -/
theorem cycloaddition42_linear_path_gapped (β β' : ℝ) (hβ : β < 0) (hβ' : β' < 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Commute mirror42 (linearPath (reactant42 β) (product42 β') t) ∧
      (linearPath (reactant42 β) (product42 β') t)ᵀ =
        linearPath (reactant42 β) (product42 β') t ∧
      (linearPath (reactant42 β) (product42 β') t).det ≠ 0 := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · unfold Commute SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearPath, mirror42, reactant42, product42]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [linearPath, reactant42, product42]
  · have hpath : linearPath (reactant42 β) (product42 β') t =
        !![0, (1 - t) * β, 0, 0, t * β', 0;
           (1 - t) * β, 0, (1 - t) * β + t * β', 0, 0, 0;
           0, (1 - t) * β + t * β', 0, (1 - t) * β, 0, 0;
           0, 0, (1 - t) * β, 0, 0, t * β';
           t * β', 0, 0, 0, 0, (1 - t) * β;
           0, 0, 0, t * β', (1 - t) * β, 0] := by
      simp only [linearPath, reactant42, product42, smul_of, of_add_of, smul_cons, Matrix.smul_empty,
        cons_add_cons, empty_add_empty, smul_eq_mul, mul_zero, add_zero, zero_add]
    rw [hpath, det_sixCycle]
    have hp : (1 - t) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hβ.le
    have hp3 : ((1 - t) * β) ^ 3 ≤ 0 := by
      have : ((1 - t) * β) ^ 3 = ((1 - t) * β) * ((1 - t) * β) ^ 2 := by ring
      rw [this]; exact mul_nonpos_of_nonpos_of_nonneg hp (sq_nonneg _)
    have hq : (1 - t) * β + t * β' < 0 := by
      rcases le_total β β' with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg ht0 (sub_nonneg.2 h)]
    have hsum : ((1 - t) * β) ^ 3 + ((1 - t) * β + t * β') * (t * β') ^ 2 < 0 := by
      rcases eq_or_lt_of_le ht0 with h0 | h0
      · subst h0
        nlinarith [pow_pos (neg_pos.mpr hβ) 3]
      · have hr : 0 < (t * β') ^ 2 := by nlinarith [mul_neg_of_pos_of_neg h0 hβ']
        nlinarith [mul_neg_of_neg_of_pos hq hr]
    have : 0 < (((1 - t) * β) ^ 3 + ((1 - t) * β + t * β') * (t * β') ^ 2) ^ 2 := by
      nlinarith [hsum]
    linarith

end Coelestis.Organic
