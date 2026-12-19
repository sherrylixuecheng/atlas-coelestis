import Coelestis.ManyBody.SlaterCondon

/-! # Slater–Condon rules: known answers and a joint witness of the MB-32.13 hypotheses. -/
namespace CoelestisTest.ManyBody

open Coelestis.ManyBody Coelestis.Correlation QM.ManyBody

/-- Known answer: a single direct integral `V_{23,01} = 1` on four spin-orbitals gives
`⟨23||01⟩ = ½` in the direct-minus-exchange convention. -/
example :
    antisymmetrizedIntegral
      (fun x y => if x = ((2 : Fin 4), (3 : Fin 4)) ∧ y = ((0 : Fin 4), (1 : Fin 4)) then
        (1 : ℂ) else 0) 0 1 2 3 = 2⁻¹ := by
  simp [antisymmetrizedIntegral]

/-- Known answer: a constant two-body tensor has vanishing antisymmetrized integrals. -/
example (c : ℂ) (i j a b : Fin 3) :
    antisymmetrizedIntegral (fun _ _ => c) i j a b = 0 := by
  simp [antisymmetrizedIntegral]

/-- The reference determinant `{0}` with one electron in two spin-orbitals. -/
def g₀ : Determinant (Fin 2) 1 := ⟨{0}, Finset.card_singleton 0⟩

/-- Witness: with `h = 0`, `V = 0`, `ε = (0, 1)` and the reference `{0}`, the hypotheses
`hHerm`, `haufbau` and `hFockBlock` of `moller_plesset_of_slaterCondon` hold together. -/
example :
    (ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).IsHermitian ∧
      (∀ i ∈ g₀.val, ∀ a ∉ g₀.val, (![0, 1] : Fin 2 → ℝ) i < ![0, 1] a) ∧
      (∀ i ∈ g₀.val, ∀ a ∉ g₀.val,
        fockMatrix (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 g₀.val a i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
      simp [ham, oneBody, twoBody]
    rw [h0]
    exact Matrix.isHermitian_zero
  · intro i hi a ha
    simp [g₀] at hi ha
    subst hi
    rw [Fin.eq_one_of_ne_zero a ha]
    simp
  · intro i _ a _
    simp [fockMatrix]

end CoelestisTest.ManyBody
