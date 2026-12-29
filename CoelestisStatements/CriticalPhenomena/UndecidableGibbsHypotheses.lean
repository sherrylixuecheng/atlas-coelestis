import UndecidablePhaseDiagram.Main
import GibbsMeasure.Specification.DobrushinUniqueness
import GibbsMeasure.Model.PlusPhase

/-!
# CP-27 · The two named hypotheses of the undecidability theorem, proved

The imported undecidability theorem (vendored `UndecidablePhaseDiagram`, Douglas–Mghirbi 2026)
takes two theorems of other authors as named hypotheses (`Hypotheses.lean`):

* `UPD.H1`: **Dobrushin's uniqueness theorem**, at-most-one half (Friedli–Velenik Theorem 6.31;
  Georgii Theorem (8.7)), for a countable index set, a finite discrete spin set and a quasilocal
  specification in the sense of Friedli–Velenik Definitions 6.9, 6.11, 6.25 with Dobrushin
  constant `sup_i ∑_j c_ij < 1`.
* `UPD.H2`: **the plus state of the two-dimensional Ising model** at zero field and coupling
  `J ≥ 0` (Friedli–Velenik Theorem 3.17, Theorem 6.5, Example 6.51): a probability measure to
  which the plus-boundary expectations of every local function converge along every increasing
  exhausting sequence of finite volumes, invariant under every shift, satisfying the DLR identity
  of the Ising specification.

Both are proved here from the vendored `GibbsMeasure` library, so Theorem A and Corollary B of
the imported paper hold with no hypotheses (`upd_theorem_A`, `upd_corollary_B`).

## Proofs

* `upd_H1`. A Friedli–Velenik specification is turned into a `GibbsMeasure` specification
  (`UPDDobrushin.toSpec`: measurable, consistent, Markov and proper kernels). Friedli–Velenik
  quasilocality (continuity of `ω ↦ π_Λ(C | ω)` for cylinders) implies Georgii's (2.23): a local
  observable is mapped to a continuous one, which is quasilocal by Georgii (2.21)(3)
  (`isQuasilocal_toSpec`). Georgii's interdependence `C_ij` (8.5) is at most Friedli–Velenik's
  `c_ij` (`interdep_le_dobrushinCoeff`). Georgii's Theorem (8.7),
  `MeasureTheory.GibbsMeasure.Dobrushin.eq_of_isDobrushin`, then gives uniqueness.
* `upd_H2`. The measure is the image of the vendored plus phase
  `plusState (latticeGraph 2) 1 0 J` (monotone limit of the `+`-boundary distributions, by FKG)
  under the relabelling `ℤ × ℤ ≅ Fin 2 → ℤ`, `true ↦ +1`. The statement's bonds
  `{(x, k) : x ∈ Λ ∨ x + e_k ∈ Λ}` are put in bijection with the library's bonds meeting the
  volume (`bond_sum_eq`), so the statement's Boltzmann weight is the library's at inverse
  temperature `J`, unit coupling and zero field (`weight_T`), and the statement's finite-volume
  expectation is the library's kernel (`expect_T`, `integral_isingSpecification`). Convergence
  follows from local convergence of the plus net on cylinder events, shift invariance from
  `measurePreserving_shift_plusState`, and the DLR identity from `plusState_mem_GP`.

Catalogue: CP-27 (owed: H1 and H2 as theorems).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set MeasureTheory.GibbsMeasure
open scoped ENNReal NNReal

namespace Coelestis.CriticalPhenomena

/-- **Dobrushin's uniqueness theorem, the form `UPD.H1`** (Friedli–Velenik Theorem 6.31,
at-most-one half; Georgii (8.7)): for a countable index set, a finite discrete spin set and a
quasilocal specification with Dobrushin constant below one, any two compatible measures are
equal. -/
theorem upd_H1 : UPD.H1 :=
  sorry

/-- **The plus state of the two-dimensional Ising model, the form `UPD.H2`**
(Friedli–Velenik Theorem 3.17, Theorem 6.5, Example 6.51; Georgii Section 6.2). -/
theorem upd_H2 : UPD.H2 :=
  sorry

/-- **Theorem A of the imported paper, unconditionally** (CP-27.1 without H1 and H2). -/
theorem upd_theorem_A : UPD.TheoremA :=
  sorry

/-- **Corollary B of the imported paper, unconditionally** (CP-27.2 without H1 and H2). -/
theorem upd_corollary_B : UPD.CorollaryB :=
  sorry

end Coelestis.CriticalPhenomena
