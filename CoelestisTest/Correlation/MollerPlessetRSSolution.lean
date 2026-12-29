import Coelestis.Correlation.MollerPlessetRSSolution

/-! # Møller–Plesset with constructed Rayleigh–Schrödinger coefficients: witness and known answers

* Witness: with `h = 0`, `V = 0` on two spin orbitals, `ε = (0, 1)` and the reference `{0}`, the
  hypotheses `hHerm`, `haufbau` and `hmin` of `moller_plesset_of_hartreeFock_min_rsEnergy` hold
  together, so the theorem applies.
* Known answers: for that witness `E⁽⁰⁾ = ε₀ = 0`, `E⁽⁰⁾ + E⁽¹⁾ = 0` and `E⁽²⁾ = 0` (no two-body
  interaction, so every antisymmetrized integral vanishes); and `E⁽⁰⁾` of the recursive
  coefficients is the reference energy by definition. -/

set_option autoImplicit false

namespace CoelestisTest.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.Correlation Coelestis.QuantumFoundations

/-- The reference determinant `{0}` with one electron in two spin orbitals. -/
private def g₁ : Determinant (Fin 2) 1 := ⟨{0}, Finset.card_singleton 0⟩

private theorem hHerm₁ : (ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).IsHermitian := by
  have h0 : ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
    simp [ham, oneBody, twoBody]
  rw [h0]
  exact Matrix.isHermitian_zero

private theorem haufbau₁ :
    ∀ i ∈ g₁.val, ∀ a ∉ g₁.val, (![0, 1] : Fin 2 → ℝ) i < ![0, 1] a := by
  intro i hi a ha
  simp [g₁] at hi ha
  subst hi
  rw [Fin.eq_one_of_ne_zero a ha]
  simp

private theorem hmin₁ : ∀ u ∈ unitaryGroup (Fin 2) ℂ,
    hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (rdm1 (slaterState 1 g₁.val)) ≤
      hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (rdm1 (slaterState u g₁.val)) := by
  intro u _
  simp [hfEnergy, pairForm]

/-- Known answer: `E⁽⁰⁾` of the recursive coefficients is the reference energy, by definition. -/
example : rsEnergy (detEnergy (![0, 1] : Fin 2 → ℝ))
    (mpFluctuation (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ![0, 1]) g₁ 0 =
      ((detEnergy (![0, 1] : Fin 2 → ℝ) g₁ : ℝ) : ℂ) := rfl

/-- Witness and known answers: the theorem applies to the free two-orbital example, and gives
`E⁽⁰⁾ = 0`, `E⁽⁰⁾ + E⁽¹⁾ = 0` and `E⁽²⁾ = 0`. -/
example :
    rsEnergy (detEnergy (![0, 1] : Fin 2 → ℝ))
        (mpFluctuation (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ![0, 1]) g₁ 0 = 0 ∧
      rsEnergy (detEnergy (![0, 1] : Fin 2 → ℝ))
          (mpFluctuation (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ![0, 1]) g₁ 0 +
        rsEnergy (detEnergy (![0, 1] : Fin 2 → ℝ))
          (mpFluctuation (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ![0, 1]) g₁ 1 = 0 ∧
      rsEnergy (detEnergy (![0, 1] : Fin 2 → ℝ))
        (mpFluctuation (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ![0, 1]) g₁ 2 = 0 := by
  obtain ⟨h0, h1, h2, -⟩ :=
    moller_plesset_of_hartreeFock_min_rsEnergy 0 0 ![0, 1] g₁ hHerm₁ haufbau₁ hmin₁
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; simp [g₁]
  · rw [h1]; simp
  · rw [h2]; simp [antisymmetrizedIntegral]

end CoelestisTest.Correlation
