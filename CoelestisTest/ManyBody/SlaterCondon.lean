import Coelestis.ManyBody.SlaterCondon

/-! # Slater–Condon rules: known answers and a joint witness of the MB-32.13 hypotheses.

The witness hypotheses are fed to `mp2_spinOrbital_of_slaterCondon` (with a nonzero core
Hamiltonian), and `hamDet_diag` gives the known diagonal element.
Not covered: a concrete Rayleigh–Schrödinger solution for `moller_plesset_of_slaterCondon`. -/

set_option autoImplicit false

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
private def g₀ : Determinant (Fin 2) 1 := ⟨{0}, Finset.card_singleton 0⟩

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

/-- A nonzero diagonal core Hamiltonian `diag(3, 5)`. -/
private def hcore : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, 5]

/-- Known answer through `hamDet_diag`: the one-electron reference energy is `h₀₀ = 3`. -/
example : hamDet hcore 0 g₀ g₀ = 3 := by
  rw [hamDet_diag]
  simp [g₀, hcore]

private theorem fock_block : ∀ i ∈ g₀.val, ∀ a ∉ g₀.val, fockMatrix hcore 0 g₀.val a i = 0 := by
  intro i hi a ha
  simp [g₀] at hi ha
  subst hi
  rw [Fin.eq_one_of_ne_zero a ha]
  simp [fockMatrix, hcore]

/-- Through the theorem: with no two-body interaction the spin-orbital MP2 energy vanishes. -/
example : mp2Energy (detEnergy (![3, 5] : Fin 2 → ℝ)) (mpFluctuation hcore 0 ![3, 5]) g₀ = 0 := by
  rw [mp2_spinOrbital_of_slaterCondon hcore 0 ![3, 5] g₀ fock_block]
  simp [antisymmetrizedIntegral]

end CoelestisTest.ManyBody
