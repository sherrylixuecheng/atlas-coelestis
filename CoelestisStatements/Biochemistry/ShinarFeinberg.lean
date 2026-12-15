import CRNT.Deficiency.LogMonomialRatio
import CRNT.Deficiency.SignedDrainage
import CRNT.Deficiency.SteadyStateKernel
import CRNT.Equilibria.ComplexBalanceStructure

/-!
# BC-12 · Shinar–Feinberg absolute concentration robustness

For a finite mass-action network with deficiency one and fixed positive rates, the kinetic
images of positive equilibria lie on a line. A positive equilibrium with a nonterminal
complex has nonzero kinetic image, since the kernel vanishes on nonterminal complexes.
Subtracting a suitable multiple of one monomial vector from another thus gives a vector
vanishing on every nonterminal complex. Proportionality there yields the log-monomial
identity of Shinar–Feinberg (2010), Theorem S3.15, and the single-species conclusion of
Corollary S3.16. The result compares equilibria across compatibility classes and does not
assert their existence in each class or their dynamical stability.
-/

namespace Coelestis.Biochemistry

open CRNT

variable {S : Type} [DecidableEq S] [Fintype S]

/-- The log-monomial ratio between two positive equilibria is constant over all
nonterminal complexes of a deficiency-one network. -/
theorem shinar_feinberg_log_monomial_ratio (N : Network S) (κ : N.RateConstants)
    (hDeficiency : N.deficiencyInt = 1) {c d : N.ComplexIdx}
    (hc : ¬ N.IsTerminalSLC c.val) (hd : ¬ N.IsTerminalSLC d.val)
    {x y : Concentration S} (hx : x.Positive) (hy : y.Positive)
    (hxSteady : N.IsMassActionSteadyState κ x) (hySteady : N.IsMassActionSteadyState κ y) :
    N.logMonomialRatio x y c = N.logMonomialRatio x y d := by
  sorry

/-- Two nonterminal complexes differing only at species `s` force one common positive
concentration at `s` across all positive equilibria of this fixed-rate system. -/
theorem shinar_feinberg_absolute_concentration_robustness (N : Network S)
    (κ : N.RateConstants) (hDeficiency : N.deficiencyInt = 1)
    {c d : N.ComplexIdx} (hc : ¬ N.IsTerminalSLC c.val) (hd : ¬ N.IsTerminalSLC d.val)
    {s : S} (hAgree : ∀ t, t ≠ s → c.val t = d.val t)
    (hDiffer : c.val s ≠ d.val s)
    (hExists : ∃ x : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x) :
    ∃ q : ℝ, 0 < q ∧ ∀ y : Concentration S,
      y.Positive → N.IsMassActionSteadyState κ y → y s = q := by
  sorry

end Coelestis.Biochemistry
