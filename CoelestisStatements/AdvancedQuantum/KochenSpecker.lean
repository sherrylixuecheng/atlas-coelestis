import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# QA-12 · Kochen–Specker theorem in every dimension `d ≥ 4` (statement)

**Theory.** Kochen and Specker (1967) showed that quantum mechanics admits no *noncontextual*
hidden-variable model: one cannot assign to every quantum yes/no question ("is the system in the
state `x`?", i.e. every rank-one projector or ray `x`) a definite answer 0 or 1, independent of
which other compatible questions are measured with it, such that in every complete orthonormal
measurement basis exactly one answer is "yes". This is the property quantum probabilities have
(`∑_{x ∈ B} |⟨x, ψ⟩|² = 1`), but a 0/1 assignment with it does not exist once `dim ≥ 3`.

**Setting.** `E` is a finite-dimensional real or complex inner-product space (`𝕜` with
`RCLike 𝕜`; e.g. `ℝ^d` or `ℂ^d` as `EuclideanSpace 𝕜 (Fin d)`). A Kochen–Specker value assignment
(`IsKSAssignment`) is a function `v : E → ℕ` with values in `{0, 1}` such that every orthonormal
basis `B` (a `Finset` of orthonormal vectors with `dim E` elements) satisfies `∑_{x ∈ B} v x = 1`.
The theorem `kochen_specker`: no such `v` exists when `dim E ≥ 4`.

`v` is defined on all vectors rather than on rays or unit vectors. This makes the theorem
stronger, not weaker: a value assignment on rays (or on the unit sphere) composed with the map
"vector ↦ its ray" (extended arbitrarily at `0`) is an `IsKSAssignment`, since only unit vectors
occur in orthonormal bases.

The proof uses the explicit 18-vector, 9-basis Kochen–Specker set of Cabello,
Estebaranz and García-Alcaine (1996) in ℝ⁴ (`cegVec`, `cegBasis`); `ceg_no_coloring` (QA-12.2) is
its parity core: no 0/1 assignment gives each of its 9 bases exactly one 1.

**Not covered here.** Dimension 3 (the original Kochen–Specker setting, with 117 vectors; or the
sets of Peres (33) and Conway–Kochen (31)) is *not* proved: the theorem needs `4 ≤ finrank 𝕜 E`.
Dimensions 1 and 2 are not counterexamples to anything: there value assignments do exist (in
dimension 1, `v ≡ 1`; see the tests). Not covered either: state-independent inequalities,
the statistical (Gleason-type) version, and infinite dimension.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/AdvancedQuantum/KochenSpecker.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id QA-12
(propositions QA-12.1, QA-12.2).
-/

namespace Coelestis.AdvancedQuantum

open Module

/-- A **Kochen–Specker value assignment** (noncontextual 0/1 hidden-variable assignment) on a
finite-dimensional real or complex inner-product space `E`: a function `v` giving each vector a value
in `{0, 1}` (here `v x ≤ 1` in `ℕ`) such that every orthonormal basis `B` of `E` (a finite set of
orthonormal vectors with `dim E` elements) contains exactly one vector of value 1:
`∑_{x ∈ B} v x = 1`. Noncontextuality is built in: the value of `x` is the same in every basis that
contains `x`. -/
def IsKSAssignment (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v : E → ℕ) : Prop :=
  (∀ x, v x ≤ 1) ∧
    ∀ B : Finset E, Orthonormal 𝕜 ((↑) : B → E) → B.card = finrank 𝕜 E → ∑ x ∈ B, v x = 1

/-- The 18 (unnormalized) vectors of ℝ⁴ of the Cabello–Estebaranz–García-Alcaine Kochen–Specker set
(Phys. Lett. A 212 (1996) 183, doi:10.1016/0375-9601(96)00134-x), with entries `0, ±1`. -/
def cegVec : Fin 18 → Fin 4 → ℤ :=
  ![![0, 0, 0, 1], ![0, 0, 1, 0], ![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0],
    ![1, 0, -1, 0], ![1, -1, 1, -1], ![1, -1, -1, 1], ![0, 0, 1, 1], ![1, 1, 1, 1],
    ![0, 1, 0, -1], ![1, 0, 0, 1], ![1, 0, 0, -1], ![0, 1, -1, 0], ![1, 1, -1, 1],
    ![1, 1, 1, -1], ![-1, 1, 1, 1]]

/-- The 9 orthogonal bases of the CEG set, as lists of four indices into `cegVec`. Each of the
18 vectors occurs in exactly two bases. -/
def cegBasis : Fin 9 → Fin 4 → Fin 18 :=
  ![![0, 1, 2, 3], ![0, 4, 5, 6], ![7, 8, 2, 9], ![7, 10, 6, 11], ![1, 4, 12, 13],
    ![8, 10, 13, 14], ![15, 16, 3, 9], ![15, 17, 5, 11], ![16, 17, 12, 14]]

theorem cegBasis_orthogonal : ∀ b : Fin 9, ∀ i j : Fin 4, i ≠ j →
    ∑ l, cegVec (cegBasis b i) l * cegVec (cegBasis b j) l = 0 := by
  sorry

/-- Proof auxiliary · QA-12.3. -/
theorem cegVec_normSq_ne_zero : ∀ k : Fin 18, ∑ l, cegVec k l ^ 2 ≠ 0 := by
  sorry

/-- **QA-12.2 · The CEG set admits no Kochen–Specker colouring.** There is no assignment of
values `w k ∈ ℕ` to the 18 CEG vectors with exactly value-sum 1 in each of the 9 bases (in
particular no 0/1 assignment with exactly one 1 per basis). -/
theorem ceg_no_coloring (w : Fin 18 → ℕ) : ¬ ∀ b, ∑ i, w (cegBasis b i) = 1 := by
  sorry

noncomputable def cegCoeff (k : Fin 18) (l : Fin 4) : ℝ :=
  (cegVec k l : ℝ) / √(∑ l, (cegVec k l : ℝ) ^ 2)

/-- Formalization result · QA-12.4. -/
theorem cegCoeff_inner (b : Fin 9) (i j : Fin 4) :
    ∑ l, cegCoeff (cegBasis b i) l * cegCoeff (cegBasis b j) l = if i = j then 1 else 0 := by
  sorry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

noncomputable def cegEmb (e : Fin 4 → E) (k : Fin 18) : E :=
  ∑ l, ((cegCoeff k l : ℝ) : 𝕜) • e l

/-- Formalization result · QA-12.5. -/
theorem inner_cegEmb {e : Fin 4 → E} (he : Orthonormal 𝕜 e) (k k' : Fin 18) :
    inner 𝕜 (cegEmb (𝕜 := 𝕜) e k) (cegEmb (𝕜 := 𝕜) e k') =
      ((∑ l, cegCoeff k l * cegCoeff k' l : ℝ) : 𝕜) := by
  sorry

noncomputable def cegFamily {m : ℕ} (e : Fin 4 ⊕ Fin m → E) (b : Fin 9) : Fin 4 ⊕ Fin m → E :=
  Sum.elim (fun i => cegEmb (𝕜 := 𝕜) (e ∘ Sum.inl) (cegBasis b i)) (e ∘ Sum.inr)

/-- Scientific result · QA-12.6. -/
theorem cegFamily_orthonormal {m : ℕ} {e : Fin 4 ⊕ Fin m → E} (he : Orthonormal 𝕜 e)
    (b : Fin 9) : Orthonormal 𝕜 (cegFamily (𝕜 := 𝕜) e b) := by
  sorry

theorem IsKSAssignment.sum_eq_one {v : E → ℕ} (hv : IsKSAssignment 𝕜 v) {ι : Type*}
    [Fintype ι] {f : ι → E} (hf : Orthonormal 𝕜 f) (hcard : Fintype.card ι = finrank 𝕜 E) :
    ∑ i, v (f i) = 1 := by
  sorry

/-- **QA-12.1 · Kochen–Specker theorem, `dim ≥ 4`.** On a real or complex inner-product space of
finite dimension at least 4 there is no Kochen–Specker value assignment. -/
theorem kochen_specker [FiniteDimensional 𝕜 E] (hdim : 4 ≤ finrank 𝕜 E) (v : E → ℕ) :
    ¬ IsKSAssignment 𝕜 v := by
  sorry

end Coelestis.AdvancedQuantum
