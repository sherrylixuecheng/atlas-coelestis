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
  let u := N.complexMonomialVector x
  let v := N.complexMonomialVector y
  let A := N.kineticMap κ
  have hLine : Module.finrank ℝ N.deficiencySubspace = 1 := by
    rw [N.deficiencyInt_eq_finrank_deficiencySubspace] at hDeficiency
    exact_mod_cast hDeficiency
  let U : N.deficiencySubspace :=
    ⟨A u, N.kineticMap_complexMonomial_mem_deficiencySubspace κ hxSteady⟩
  let V : N.deficiencySubspace :=
    ⟨A v, N.kineticMap_complexMonomial_mem_deficiencySubspace κ hySteady⟩
  have hU : U ≠ 0 := by
    intro hZero
    have hAu : A u = 0 := congrArg Subtype.val hZero
    exact (N.complexMonomialVector_pos hx c).ne'
      (N.kineticMap_eq_zero_of_not_terminal κ hAu hc)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hLine hU V
  have hKernel : A (v - a • u) = 0 := by
    have hImage : a • A u = A v := congrArg Subtype.val ha
    rw [map_sub, map_smul, hImage, sub_self]
  have hProportional (i : N.ComplexIdx) (hi : ¬ N.IsTerminalSLC i.val) :
      v i = a * u i := by
    apply sub_eq_zero.mp
    exact N.kineticMap_eq_zero_of_not_terminal κ hKernel hi
  have hPos : 0 < a := pos_of_mul_pos_left
    (hProportional c hc ▸ N.complexMonomialVector_pos hy c)
    (N.complexMonomialVector_pos hx c).le
  change Real.log (u c) - Real.log (v c) = Real.log (u d) - Real.log (v d)
  rw [hProportional c hc, hProportional d hd,
    Real.log_mul hPos.ne' (N.complexMonomialVector_pos hx c).ne',
    Real.log_mul hPos.ne' (N.complexMonomialVector_pos hx d).ne']
  ring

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
  obtain ⟨x, hx, hxSteady⟩ := hExists
  refine ⟨x s, hx s, fun y hy hySteady => ?_⟩
  have hDifferReal : (c.val s : ℝ) ≠ (d.val s : ℝ) := by exact_mod_cast hDiffer
  exact (N.logMonomialRatio_eq_iff_of_differOnlyAt hx hy hAgree hDifferReal).mp
    (shinar_feinberg_log_monomial_ratio N κ hDeficiency hc hd hx hy hxSteady hySteady) |>.symm

end Coelestis.Biochemistry
