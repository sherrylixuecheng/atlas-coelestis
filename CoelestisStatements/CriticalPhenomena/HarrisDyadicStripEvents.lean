import CoelestisStatements.CriticalPhenomena.HarrisAnnulusStripCrossings
import CoelestisStatements.CriticalPhenomena.HarrisFiniteEnclosures
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Tactic

/-!
# CP-123 · Harris–Kesten conditional on concrete annular strip crossing bounds

At density one half, a uniform positive probability for each of four specified
dual-open strip crossings at every dyadic scale implies the critical threshold.
Each crossing uses only the primal bonds dual to bonds inside its strip. The
annular coordinate blocks are disjoint, and Harris–FKG gives a common lower
bound for the joint crossing event. The four walks then close a finite primal
boundary about the origin.

The individual rectangular crossing probability bound is the remaining
probabilistic input. See Bollobás and Riordan, arXiv:math/0410359,
Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- Keep only dual bonds whose two ends belong to the indicated region. -/
noncomputable def harrisStripConfig (region : Set (ℤ × ℤ)) (ω : HarrisConfig) : HarrisConfig :=
  fun e ↦ by
    classical
    exact if ∀ x ∈ e.val, x ∈ region then planarDualConfigEquiv ω e else false

/-- A dual-open walk from the start side to the finish side inside the region. -/
def harrisDualStripEvent (region start finish : Set (ℤ × ℤ)) : Set HarrisConfig :=
  {ω | ∃ u ∈ region ∩ start, ∃ v ∈ region ∩ finish,
    (gridGraphZ2.bondOpenGraph (harrisStripConfig region ω)).Reachable u v}

/-- Left, bottom, right and top strip crossing events in a square annulus. -/
def harrisAnnulusStripEvent (R r : ℤ) : Fin 4 → Set HarrisConfig
  | 0 => harrisDualStripEvent {x | -R ≤ x.1 ∧ x.1 ≤ -r ∧ -R ≤ x.2 ∧ x.2 ≤ R}
      {x | x.2 = -R} {x | x.2 = R}
  | 1 => harrisDualStripEvent {x | -R ≤ x.2 ∧ x.2 ≤ -r ∧ -R ≤ x.1 ∧ x.1 ≤ R}
      {x | x.1 = -R} {x | x.1 = R}
  | 2 => harrisDualStripEvent {x | r ≤ x.1 ∧ x.1 ≤ R ∧ -R ≤ x.2 ∧ x.2 ≤ R}
      {x | x.2 = -R} {x | x.2 = R}
  | 3 => harrisDualStripEvent {x | r ≤ x.2 ∧ x.2 ≤ R ∧ -R ≤ x.1 ∧ x.1 ≤ R}
      {x | x.1 = -R} {x | x.1 = R}

/-- A crossing event supplies a dual-open walk with support entirely inside the strip. -/
theorem harris_dualStrip_walk {region start finish : Set (ℤ × ℤ)} {ω : HarrisConfig}
    (h : ω ∈ harrisDualStripEvent region start finish) :
    ∃ u ∈ start, ∃ v ∈ finish, ∃ P : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk u v,
      ∀ x ∈ P.support, x ∈ region := by
  sorry

/-- Uniform positive probabilities of the four actual dual-open strip crossings at each
dyadic scale imply criticality at one half. -/
theorem harris_half_threshold_of_dyadic_strip_events {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hProb : ∀ n : ℕ, ∀ j : Fin 4,
      ε ≤ gridGraphZ2.bondMeasure harrisHalf
        (harrisAnnulusStripEvent (((2 : ℕ) ^ (n + 1) : ℕ) - 1) ((2 : ℕ) ^ n : ℕ) j))
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
