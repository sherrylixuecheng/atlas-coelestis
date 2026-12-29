import Coelestis.Correlation.HartreeFockMinimum

/-! # Existence of a Hartree–Fock minimum: witness and known answers

* Known answer (covariance): for `h = diag(0, 1)`, `V = 0` and the orbital swap
  `w = [[0, 1], [1, 0]]`, the rotated one-body integrals are `wᴴ h w = diag(1, 0)`, and the
  determinant `U(w)|{0}⟩` (the electron moved to orbital `1`) has Hartree–Fock energy `1`, computed
  through `hfEnergy_slaterState_mul` in the rotated basis.
* Known answer (minimum): for the same data the minimizing determinant of
  `exists_hartreeFock_minimum` has energy `≤ 0`, strictly below the swapped determinant.
* Witness: with `h = V = 0` on two spin orbitals, `ε = (0, 1)` and the reference `{0}`, the
  hypotheses `hHerm` and `haufbau` of `moller_plesset_of_hartreeFock_minimum` hold together; the
  rotated `E⁽²⁾` is `0` (no interaction). -/

set_option autoImplicit false

namespace CoelestisTest.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.Correlation Coelestis.QuantumFoundations
open scoped Kronecker

/-- The orbital swap on two spin orbitals. -/
private def wSwap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem wSwap_mem : wSwap ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wSwap, Matrix.mul_apply, Fin.sum_univ_two]

private theorem wSwap_rot :
    wSwapᴴ * diagonal ![(0 : ℂ), 1] * wSwap = diagonal ![(1 : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wSwap, Matrix.mul_apply, Fin.sum_univ_two]

/-- The swapped determinant `U(w)|{0}⟩` has Hartree–Fock energy `1` for `h = diag(0, 1)`. -/
example : hfEnergy (diagonal ![(0 : ℂ), 1]) 0 (rdm1 (slaterState wSwap {0})) = 1 := by
  have hcov := hfEnergy_slaterState_mul (diagonal ![(0 : ℂ), 1]) 0 wSwap_mem 1 {0}
  rw [Matrix.mul_one] at hcov
  rw [hcov, slaterState_one, rdm1_single, wSwap_rot]
  simp [hfEnergy, pairForm, diagonal_apply]

/-- The Hartree–Fock minimum for `h = diag(0, 1)`, `V = 0`, one electron, is at most `0`. -/
example : ∃ w ∈ unitaryGroup (Fin 2) ℂ,
    hfEnergy (diagonal ![(0 : ℂ), 1]) 0 (rdm1 (slaterState w {0})) ≤ 0 := by
  obtain ⟨w, hw, hmin⟩ := exists_hartreeFock_minimum (diagonal ![(0 : ℂ), 1]) 0 {0}
  refine ⟨w, hw, (hmin 1 (one_mem _)).trans_eq ?_⟩
  rw [slaterState_one, rdm1_single]
  simp [hfEnergy, pairForm, diagonal_apply]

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

/-- Witness: the corollary applies to `h = V = 0`, and the rotated `E⁽²⁾` vanishes. -/
example : ∃ w ∈ unitaryGroup (Fin 2) ℂ,
    rsEnergy (detEnergy ![0, 1])
      (mpFluctuation (wᴴ * 0 * w) ((w ⊗ₖ w)ᴴ * 0 * (w ⊗ₖ w)) ![0, 1]) g₁ 2 = 0 := by
  obtain ⟨w, hw, -, hmp⟩ := moller_plesset_of_hartreeFock_minimum 0 0 hHerm₁ g₁
  refine ⟨w, hw, ?_⟩
  rw [(hmp _ haufbau₁).2.2.1]
  simp [antisymmetrizedIntegral]

end CoelestisTest.Correlation
