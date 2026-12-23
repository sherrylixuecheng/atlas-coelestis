import Coelestis.CondensedMatter.NagaokaOneHole
import Coelestis.CondensedMatter.OneHoleCompleteGraph

/-! CD-11 · Tests for the Nagaoka assembly on the triangle: three sites, six spin orbitals
ordered site by site (orbital `2i + s` is site `i`, spin bit `s`), unit hopping between
distinct sites. The hypotheses of `nagaoka_one_hole_ground_state` hold together for the
fully polarized sector, and a known projected matrix element is computed. -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.CondensedMatter

/-- Orbital `m` of the triangle is site `m / 2` with spin bit `m % 2`. -/
private def triangleModes : Fin 6 ≃ Fin 3 × Bool where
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
private def triangleHopping (i j : Fin 3) : ℝ := if i = j then 0 else 1

private theorem triangleModes_order : ∀ a b : Fin 6, (triangleModes a).1 < (triangleModes b).1 → a < b := by
  decide

private theorem triangle_enum_card (i : Fin 3) : Fintype.card {j : Fin 3 // j ≠ i} = Fintype.card (Fin 2) := by
  fin_cases i <;> rfl

/-- An enumeration of the two occupied sites around each hole. -/
private noncomputable def triangleEnum (i : Fin 3) : Fin 2 ≃ {j : Fin 3 // j ≠ i} :=
  (Fintype.equivOfCardEq (triangle_enum_card i)).symm

private instance triangle_sector_nonempty : Nonempty (OneHoleDownSector (ι := Fin 3) 0) :=
  ⟨⟨0, ⟨fun _ => false, by simp [oneHoleDownCount]⟩⟩⟩

private theorem triangleHopping_symm (i j : Fin 3) : triangleHopping i j = triangleHopping j i := by
  unfold triangleHopping
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem triangleHopping_nonneg (i j : Fin 3) : 0 ≤ triangleHopping i j := by
  unfold triangleHopping
  split <;> norm_num

private theorem triangleHopping_pos (i j : Fin 3) (hij : i ≠ j) : 0 < triangleHopping i j := by
  simp [triangleHopping, hij]

private theorem triangle_site_connected (i j : Fin 3) :
    Relation.ReflTransGen (fun a b => 0 < triangleHopping a b) i j := by
  by_cases h : i = j
  · subst h
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (triangleHopping_pos i j h)

/-- Non-vacuity: every hypothesis of the headline holds on the triangle in the
sector with no `true` spins. -/
private theorem nagaoka_triangle_applies :
    ∃ (k : ℝ) (p : Fin 3 → ℝ), (∀ i, 0 < p i) ∧
      (∀ i, ∑ j, triangleHopping i j * p j = k * p i) ∧
      ∀ v : OneHoleDownSector (ι := Fin 3) 0 → ℝ,
        let ψ := nagaokaState triangleModes v
        let E := star ψ ⬝ᵥ (nagaokaHamiltonian triangleModes triangleHopping *ᵥ ψ)
        let n := ∑ s, ‖ψ s‖ ^ 2
        E.im = 0 ∧ -k * n ≤ E.re ∧
          (E.re = -k * n ↔ ∃ c : ℝ, ∀ x, v x = c * p x.1) ∧
          (E.re = -k * n → ∀ i,
            totalSpinSq (oneHoleFiberAmplitude v i (triangleEnum i)) =
              (((2 : ℕ) : ℂ) / 2 * (((2 : ℕ) : ℂ) / 2 + 1)) •
                oneHoleFiberAmplitude v i (triangleEnum i)) :=
  nagaoka_one_hole_ground_state triangleModes triangleModes_order triangleHopping
    triangleHopping_symm triangleHopping_nonneg (fun i => by simp [triangleHopping]) 2 0
    triangleEnum triangle_site_connected
    (oneHole_complete_graph_sector_connected triangleHopping triangleHopping_pos 0)

/-- Hole at site 0, spins `false` on sites 1 and 2. -/
private def triangleSource : (i : Fin 3) × oneHoleSpinConfig i := ⟨0, fun _ => false⟩

/-- Hole at site 1, spins `false` on sites 0 and 2. -/
private def triangleTarget : (i : Fin 3) × oneHoleSpinConfig i := ⟨1, fun _ => false⟩

private theorem triangleSource_occupation : oneHoleOccupation triangleModes triangleSource = {2, 4} := by
  ext m
  rw [mem_oneHoleOccupation]
  fin_cases m <;> simp [triangleModes, triangleSource]

private theorem triangleTarget_occupation : oneHoleOccupation triangleModes triangleTarget = {0, 4} := by
  ext m
  rw [mem_oneHoleOccupation]
  fin_cases m <;> simp [triangleModes, triangleTarget]

/-- Known answer: the electron on orbital 2 (site 1) hops into the hole at site 0.
The projected U = ∞ Hamiltonian has matrix element `+T = 1` between the occupation sets
`{2, 4}` and `{0, 4}`; in the hole gauge `(-1)^1 (-1)^0` this is `-1`. -/
private theorem nagaoka_triangle_known_entry :
    nagaokaHamiltonian triangleModes triangleHopping {0, 4} {2, 4} = 1 := by
  have h := nagaoka_hamiltonian_entry triangleModes triangleModes_order triangleHopping
    (fun i => by simp [triangleHopping]) triangleSource triangleTarget
  rw [triangleSource_occupation, triangleTarget_occupation] at h
  have hW : oneHoleConfigWeight triangleHopping triangleSource triangleTarget = 1 := by
    unfold oneHoleConfigWeight
    rw [if_pos]
    · simp [triangleHopping, triangleSource, triangleTarget]
    · funext k
      rfl
  rw [hW] at h
  change (-1 : ℂ) ^ (1 : ℕ) * (-1 : ℂ) ^ (0 : ℕ) * _ = _ at h
  rw [Complex.ofReal_one] at h
  linear_combination -h

end Coelestis.CondensedMatter
