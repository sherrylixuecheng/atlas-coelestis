import Coelestis.Biochemistry.ShinarFeinberg

/-!
# BC-12 tests

The abstract one-coordinate network 0 → 1 ← 2 has three vertices, one linkage
class and stoichiometric rank one. At unit rates its balance equation is 1 − x² = 0,
with the positive steady value one.
-/

namespace Coelestis.Biochemistry.Test

open CRNT

private def toy : Network Unit where
  R := Bool
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction := fun r => ⟨fun _ => if r then 2 else 0, fun _ => 1⟩

private def rates : toy.RateConstants :=
  ⟨fun _ => 1, fun _ => zero_lt_one⟩

private theorem toyNumComplexes : toy.numComplexes = 3 := by decide

private theorem toyLinkage : toy.numLinkageClasses = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quotient.mk _ (toy.targetIdx false), ?_⟩
  intro q
  refine Quotient.inductionOn q ?_
  intro i
  apply Quotient.sound
  change toy.Linked i.val (toy.reaction false).target
  have hi := i.property
  simp only [Network.complexes, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hi
  obtain ⟨r, hr⟩ | ⟨r, hr⟩ := hi
  · rw [← hr]
    exact toy.linked_of_reaction r
  · rw [← hr]
    exact Network.Linked.refl toy _

private theorem toyRank : toy.stoichRank = 1 := by
  have hUpper : toy.stoichRank ≤ 1 := toy.stoichRank_le_card
  have hPositive : 0 < toy.stoichRank := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨toy.reactionVector false, toy.reactionVector_mem_stoichSubspace false⟩, ?_⟩
    intro hZero
    have h := congrArg (fun w : toy.stoichSubspace => w.val ()) hZero
    change (1 : ℝ) - 0 = 0 at h
    norm_num at h
  omega

private theorem toyNonterminal (r : toy.R) :
    ¬ toy.IsTerminalSLC (toy.sourceIdx r).val := by
  intro hTerminal
  have hBack := (hTerminal r (Network.StronglyLinked.refl toy _)).2
  have hSink (t : Complex Unit) (hReach : toy.Reaches (fun _ => 1) t) :
      t = (fun _ => 1) := by
    induction hReach with
    | refl => rfl
    | tail _ hEdge hPrevious =>
        obtain ⟨b, hb, _⟩ := hEdge
        rw [hPrevious] at hb
        cases b <;> cases congrFun hb ()
  have h := congrFun (hSink _ hBack) ()
  cases r <;> cases h

private theorem unitPositive : Concentration.Positive (fun _ : Unit => 1) :=
  fun _ => zero_lt_one

private theorem unitSteady : toy.IsMassActionSteadyState rates (fun _ => 1) := by
  rw [Network.isMassActionSteadyState_iff]
  intro s
  change (∑ r : Bool, toy.massActionRate rates r (fun _ => 1) * toy.reactionVector r s) = 0
  rw [Fintype.sum_bool]
  simp only [Network.massActionRate, rates, Complex.massActionMonomial, one_pow,
    Finset.prod_const_one, mul_one, one_mul]
  change (1 : ℝ) - 2 + (1 - 0) = 0
  norm_num

/-- All hypotheses hold together and the concentration given by BC-12 is one. -/
example : ∀ x : Concentration Unit,
    x.Positive → toy.IsMassActionSteadyState rates x → x () = 1 := by
  have hDeficiency : toy.deficiencyInt = 1 := by
    norm_num [Network.deficiencyInt, toyNumComplexes, toyLinkage, toyRank]
  have hAgree : ∀ t : Unit, t ≠ () → (toy.sourceIdx false).val t = (toy.sourceIdx true).val t :=
    fun t ht => (ht (Subsingleton.elim t ())).elim
  have hDiffer : (toy.sourceIdx false).val () ≠ (toy.sourceIdx true).val () := by decide
  obtain ⟨q, _, hq⟩ := shinar_feinberg_absolute_concentration_robustness toy rates
    hDeficiency (toyNonterminal false) (toyNonterminal true) hAgree hDiffer
    ⟨_, unitPositive, unitSteady⟩
  have hOne : (1 : ℝ) = q := hq _ unitPositive unitSteady
  intro x hx hSteady
  exact (hq x hx hSteady).trans hOne.symm

end Coelestis.Biochemistry.Test
