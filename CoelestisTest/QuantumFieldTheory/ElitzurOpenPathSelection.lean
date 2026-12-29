import CoelestisStatements.QuantumFieldTheory.ElitzurOpenPathSelection

/-! QF-29 · A nonzero open-link probe averages to zero on a two-site torus. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

noncomputable local instance : Fintype (LatticeLink 1 2) :=
  Fintype.ofEquiv (FinLatticeSites 1 2 × Fin 1)
    { toFun := fun pair => ⟨pair.1, pair.2⟩
      invFun := fun link => (link.site, link.dir)
      left_inv := fun pair => by cases pair; rfl
      right_inv := fun link => by cases link; rfl }

private abbrev G := Equiv.Perm Bool
private abbrev Links := GaugeConnection G 1 2

private def start : FinLatticeSites 1 2 := fun _ => 0
private def finish : FinLatticeSites 1 2 := fun _ => 1
private def link : LatticeLink 1 2 := ⟨start, 0⟩
private def line : List (PathStep 1 2) := [⟨link, true⟩]

private theorem line_chain : PathChain start line finish := by
  change link.site = start ∧ link.target = finish
  refine ⟨rfl, ?_⟩
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change Function.update start (0 : Fin 1) (start 0 + 1) 0 = 1
  simp [start]

private theorem line_open : start ≠ finish := by
  intro h
  have hAt := congrFun h 0
  have h01 : (0 : ZMod 2) = 1 := hAt
  exact zero_ne_one h01

private def probe (g : G) : ℝ := if g false = false then 1 else -1

private theorem probe_flip (g : G) : probe (Equiv.swap false true * g) = (-1) * probe g := by
  change (if Equiv.swap false true (g false) = false then (1 : ℝ) else -1) =
    (-1) * (if g false = false then 1 else -1)
  cases h : g false <;> norm_num [h, Equiv.swap_apply_left, Equiv.swap_apply_right]

example :
    (∑ _ : Links, (1 : ℝ)) ≠ 0 ∧
      probe (pathHol (fun _ => (1 : G)) line) = 1 ∧
      finiteGaugeExpectation (fun _ : Links => 1) (fun U => probe (pathHol U line)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hCard : (Fintype.card Links : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Links ≠ 0)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hCard
  · simp [line, pathHol, PathStep.hol, probe]
  · simpa only [one_mul] using finite_elitzur_open_path_selection start finish line
      line_chain line_open (Equiv.swap false true) (-1) (by norm_num)
      (fun _ => 1) (fun _ => 1) probe (fun _ => rfl) (fun _ => rfl) probe_flip

end Coelestis.QuantumFieldTheory
