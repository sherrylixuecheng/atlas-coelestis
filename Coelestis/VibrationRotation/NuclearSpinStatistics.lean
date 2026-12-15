import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# VR-11 · Nuclear-spin statistical weights

The two identical spin spaces have dimension `2I+1`. In the product basis the exchange action
transposes the coefficient array. A symmetric array is determined by its strictly upper entries
and its diagonal, while an antisymmetric array is determined by the strictly upper entries alone.
Their dimensions are therefore `d.choose 2 + d` and `d.choose 2` for `d = 2I+1`.

For a symmetric electronic-vibrational factor, take the rotational exchange sign to be
`(-1)^J` and the required total exchange sign to be `(-1)^(2I)`. The dimension of the compatible
spin sector is the nuclear-spin statistical weight. The rotational sign and the spin-statistics
assignment are physical inputs. Population ratios, line intensities, and the rotational factor
`2J+1` are outside this count.
-/

namespace Coelestis.VibrationRotation

/-- The eigenvalue of nuclear exchange for the chosen symmetry sector. -/
def spinSign (symmetric : Bool) : ℂ := if symmetric then 1 else -1

/-- Eigenspace of nuclear exchange in the product spin basis. -/
def spinExchangeSector (d : ℕ) (symmetric : Bool) :
    Submodule ℂ (Fin d → Fin d → ℂ) where
  carrier := {M | ∀ i j, M j i = spinSign symmetric * M i j}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN i j
    change M j i + N j i = _
    rw [hM i j, hN i j]
    exact (mul_add ..).symm
  smul_mem' := by
    intro c M hM i j
    change c * M j i = spinSign symmetric * (c * M i j)
    rw [hM i j]
    ring

private abbrev Upper (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private def Coordinates (d : ℕ) (symmetric : Bool) :=
  {p : Fin d × Fin d // p.1 < p.2 ∨ symmetric = true ∧ p.1 = p.2}

private noncomputable instance (d : ℕ) (symmetric : Bool) :
    Fintype (Coordinates d symmetric) := by
  unfold Coordinates
  infer_instance

private def restrictSpin (d : ℕ) (s : Bool) :
    spinExchangeSector d s →ₗ[ℂ] (Coordinates d s → ℂ) where
  toFun M p := M.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictSpin_bijective (d : ℕ) (s : Bool) :
    Function.Bijective (restrictSpin d s) := by
  constructor
  · intro M N h
    have coord (i j : Fin d) (hp : i < j ∨ s = true ∧ i = j) :
        M.val i j = N.val i j := congrFun h ⟨(i, j), hp⟩
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact coord i j (Or.inl hij)
    · cases s
      · have hM := M.property i i
        have hN := N.property i i
        simp [spinSign] at hM hN
        linear_combination (hM - hN) / 2
      · exact coord i i (Or.inr ⟨rfl, rfl⟩)
    · exact (M.property j i).trans <| by rw [coord j i (Or.inl hji), N.property j i]
  · intro f
    let M (i j : Fin d) : ℂ :=
      if hi : i < j then f ⟨(i, j), Or.inl hi⟩
      else if hj : j < i then spinSign s * f ⟨(j, i), Or.inl hj⟩
      else if hs : s = true then f ⟨(i, j), Or.inr ⟨hs, le_antisymm (le_of_not_gt hj)
        (le_of_not_gt hi)⟩⟩ else 0
    have heigen : M ∈ spinExchangeSector d s := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [M, hij, not_lt_of_ge (le_of_lt hij)]
      · cases s <;> simp [M, spinSign]
      · simp [M, hji, not_lt_of_ge (le_of_lt hji)]
        cases s <;> simp [spinSign]
    refine ⟨⟨M, heigen⟩, ?_⟩
    funext p
    obtain ⟨⟨i, j⟩, h | ⟨hs, heq⟩⟩ := p
    · simp [restrictSpin, M, h]
    · change i = j at heq
      subst j
      simp [restrictSpin, M, hs]

private theorem cardUpper (d : ℕ) : Fintype.card (Upper d) = d.choose 2 := by
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))
  rw [Finset.univ_product_univ, Finset.card_univ] at h
  simpa [Upper, Fintype.card_subtype] using h

private theorem cardCoordinates (d : ℕ) (s : Bool) :
    Fintype.card (Coordinates d s) = d.choose 2 + if s then d else 0 := by
  cases s
  · rw [show Fintype.card (Coordinates d false) = Fintype.card (Upper d) from
          Fintype.card_congr {
            toFun := fun ⟨p, h⟩ => ⟨p, by simpa using h⟩
            invFun := fun ⟨p, h⟩ => ⟨p, Or.inl h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }, cardUpper]
    simp
  · let e : Coordinates d true ≃ Upper d ⊕ Fin d :=
      { toFun := fun ⟨p, h⟩ =>
          if hp : p.1 < p.2 then Sum.inl ⟨p, hp⟩ else Sum.inr p.1
        invFun := fun
          | Sum.inl ⟨p, h⟩ => ⟨p, Or.inl h⟩
          | Sum.inr i => ⟨(i, i), Or.inr ⟨rfl, rfl⟩⟩
        left_inv := by
          rintro ⟨⟨i, j⟩, h | ⟨_, heq⟩⟩
          · simp [h]; rfl
          · change i = j at heq
            subst j
            simp; rfl
        right_inv := by
          rintro (⟨⟨i, j⟩, h⟩ | i)
          · simp [h]
          · simp }
    simp [Fintype.card_congr e, cardUpper]

/-- The symmetric sector includes a free diagonal, and both sectors include one coordinate per
strictly ordered pair. For `d = 2I+1` these counts are `(I+1)(2I+1)` and `I(2I+1)`. -/
theorem finrank_spinExchangeSector (d : ℕ) (symmetric : Bool) :
    Module.finrank ℂ (spinExchangeSector d symmetric) =
      d.choose 2 + if symmetric then d else 0 := by
  rw [(LinearEquiv.ofBijective _ (restrictSpin_bijective d symmetric)).finrank_eq,
    Module.finrank_pi, cardCoordinates]

/-- If the electronic-vibrational factor is exchange-even, the rotational sign and the required
total exchange sign select the nuclear-spin sector. The input `twoI` is twice the single-nucleus
spin. -/
def rotationalSpinSector (twoI J : ℕ) : Submodule ℂ (Fin (twoI + 1) → Fin (twoI + 1) → ℂ) :=
  spinExchangeSector (twoI + 1) (decide ((twoI + J) % 2 = 0))

/-- Nuclear-spin weight of rotational level `J`, with the spin-statistics and rotor signs fixed
as above. The symmetric sector contributes its extra diagonal precisely when the parities of
`2I` and `J` agree. -/
theorem finrank_rotationalSpinSector (twoI J : ℕ) :
    Module.finrank ℂ (rotationalSpinSector twoI J) =
      (twoI + 1).choose 2 + if twoI % 2 = J % 2 then twoI + 1 else 0 := by
  rw [rotationalSpinSector, finrank_spinExchangeSector]
  have h : (twoI + J) % 2 = 0 ↔ twoI % 2 = J % 2 := by omega
  simp only [decide_eq_true_eq, h]

end Coelestis.VibrationRotation
