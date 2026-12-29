import Coelestis.CondensedMatter.NagaokaComplexPhase
import Coelestis.CondensedMatter.OneHoleCompleteGraph

/-! CD-11 · Tests for the complex-amplitude Nagaoka theorem: the triangle witness of
`NagaokaOneHole` (three sites, six spin orbitals ordered site by site, unit hopping) satisfies
the hypotheses; a non-real state `i · p` is a ground state; a global phase does not change the
energy formula; real amplitudes give the real state. -/

set_option autoImplicit false
open scoped Matrix ComplexConjugate

namespace Coelestis.CondensedMatter

/-- Orbital `m` of the triangle is site `m / 2` with spin bit `m % 2`. -/
private def cpTriangleModes : Fin 6 ≃ Fin 3 × Bool where
  toFun m := (⟨m.val / 2, by omega⟩, decide (m.val % 2 = 1))
  invFun p := ⟨2 * p.1.val + (if p.2 then 1 else 0), by
    have := p.1.isLt
    split <;> omega⟩
  left_inv := by
    intro m
    fin_cases m <;> rfl
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> cases b <;> rfl

/-- Unit hopping between distinct sites of the triangle. -/
private def cpTriangleHopping (i j : Fin 3) : ℝ := if i = j then 0 else 1

private theorem cpTriangleModes_order : ∀ a b : Fin 6, (cpTriangleModes a).1 < (cpTriangleModes b).1 → a < b := by
  decide

private theorem cp_triangle_enum_card (i : Fin 3) : Fintype.card {j : Fin 3 // j ≠ i} = Fintype.card (Fin 2) := by
  fin_cases i <;> rfl

/-- An enumeration of the two occupied sites around each hole. -/
private noncomputable def cpTriangleEnum (i : Fin 3) : Fin 2 ≃ {j : Fin 3 // j ≠ i} :=
  (Fintype.equivOfCardEq (cp_triangle_enum_card i)).symm

private instance cp_triangle_sector_nonempty : Nonempty (OneHoleDownSector (ι := Fin 3) 0) :=
  ⟨⟨0, ⟨fun _ => false, by simp [oneHoleDownCount]⟩⟩⟩

private theorem cpTriangleHopping_symm (i j : Fin 3) : cpTriangleHopping i j = cpTriangleHopping j i := by
  unfold cpTriangleHopping
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem cpTriangleHopping_nonneg (i j : Fin 3) : 0 ≤ cpTriangleHopping i j := by
  unfold cpTriangleHopping
  split <;> norm_num

private theorem cpTriangleHopping_pos (i j : Fin 3) (hij : i ≠ j) : 0 < cpTriangleHopping i j := by
  simp [cpTriangleHopping, hij]

private theorem cp_triangle_site_connected (i j : Fin 3) :
    Relation.ReflTransGen (fun a b => 0 < cpTriangleHopping a b) i j := by
  by_cases h : i = j
  · subst h
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (cpTriangleHopping_pos i j h)

/-- Non-vacuity: every hypothesis of the complex headline holds on the triangle in the
sector with no `true` spins, and the non-real amplitude `i · p` attains the minimum. -/
example : ∃ (k : ℝ) (p : Fin 3 → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, cpTriangleHopping i j * p j = k * p i) ∧
      let w : OneHoleDownSector (ι := Fin 3) 0 → ℂ := fun x => Complex.I * (p x.1 : ℂ)
      let ψ := nagaokaStateC cpTriangleModes w
      let E := star ψ ⬝ᵥ (nagaokaHamiltonian cpTriangleModes cpTriangleHopping *ᵥ ψ)
      E.re = -k * ∑ s, ‖ψ s‖ ^ 2 := by
  obtain ⟨k, p, hp, hk, hall⟩ := nagaoka_one_hole_ground_state_complex cpTriangleModes
    cpTriangleModes_order cpTriangleHopping cpTriangleHopping_symm cpTriangleHopping_nonneg
    (fun i => by simp [cpTriangleHopping]) 2 0 cpTriangleEnum cp_triangle_site_connected
    (oneHole_complete_graph_sector_connected cpTriangleHopping cpTriangleHopping_pos 0)
  refine ⟨k, p, hp, hk, ?_⟩
  exact ((hall fun x => Complex.I * (p x.1 : ℂ)).2.2).2 ⟨Complex.I, fun _ => rfl⟩

/-- Known answer: a global phase `i` leaves the energy formula unchanged. -/
example {sites modes : ℕ} (e : Fin modes ≃ Fin sites × Bool)
    (horder : ∀ a b, (e a).1 < (e b).1 → a < b) (T : Fin sites → Fin sites → ℝ)
    (hdiag : ∀ i, T i i = 0) {r : ℕ} (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    star (nagaokaStateC e (fun x => Complex.I * (v x : ℂ))) ⬝ᵥ
        (nagaokaHamiltonian e T *ᵥ nagaokaStateC e (fun x => Complex.I * (v x : ℂ))) =
      -∑ x, ∑ y, (oneHoleSectorWeight T x y : ℂ) * (v x : ℂ) * (v y : ℂ) := by
  rw [nagaoka_stateC_energy e horder T hdiag]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination (-(oneHoleSectorWeight T x y : ℂ) * (v x : ℂ) * (v y : ℂ)) * Complex.I_sq

/-- Known answer: the norm of a real amplitude's complex state is `∑ v²`, as in `nagaoka_state_norm_sq`. -/
example {sites modes : ℕ} (e : Fin modes ≃ Fin sites × Bool) {r : ℕ}
    (v : OneHoleDownSector (ι := Fin sites) r → ℝ) :
    ∑ s, ‖nagaokaStateC e (fun x => (v x : ℂ)) s‖ ^ 2 = ∑ x, v x ^ 2 := by
  rw [nagaokaStateC_ofReal, nagaoka_state_norm_sq]

end Coelestis.CondensedMatter
