import Coelestis.Correlation.MollerPlessetHartreeFock

/-! # Møller–Plesset for a Hartree–Fock reference: witness and known answers (CR-04.10–.14)

* Witness: with `h = 0`, `V = 0` on two spin orbitals, `ε = (0, 1)` and the reference `{0}`,
  the hypotheses `hHerm`, `haufbau` and `hmin` of `moller_plesset_of_hartreeFock_min` hold
  together, and `hartreeFock_stationary_of_isMin` yields the stationarity hypothesis `hstat`.
* Known answers: without two-body interaction the lean_dft Fock matrix is the core Hamiltonian,
  and the Hartree–Fock functional vanishes identically for `h = 0`, `V = 0`.
Not covered: a concrete Rayleigh–Schrödinger solution (as in the MB-32 tests). -/

set_option autoImplicit false

namespace CoelestisTest.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.Correlation

/-- The reference determinant `{0}` with one electron in two spin orbitals. -/
private def g₀ : Determinant (Fin 2) 1 := ⟨{0}, Finset.card_singleton 0⟩

/-- Known answer: the Hartree–Fock functional of the zero Hamiltonian is zero for every
one-body matrix. -/
example (γ : Matrix (Fin 2) (Fin 2) ℂ) :
    hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 γ = 0 := by
  simp [hfEnergy, pairForm]

/-- Known answer: with `V = 0` the Fock matrix of any determinant is the core Hamiltonian. -/
example (h : Matrix (Fin 3) (Fin 3) ℂ) (s : Finset (Fin 3)) : fockMatrix h 0 s = h := by
  ext p q
  simp [fockMatrix]

private theorem hmin₀ : ∀ u ∈ unitaryGroup (Fin 2) ℂ,
    hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (rdm1 (slaterState 1 g₀.val)) ≤
      hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (rdm1 (slaterState u g₀.val)) := by
  intro u _
  simp [hfEnergy, pairForm]

/-- Witness: the hypotheses of `moller_plesset_of_hartreeFock_min` other than the
Rayleigh–Schrödinger solution hold together. -/
example :
    (ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).IsHermitian ∧
      (∀ i ∈ g₀.val, ∀ a ∉ g₀.val, (![0, 1] : Fin 2 → ℝ) i < ![0, 1] a) ∧
      (∀ u ∈ unitaryGroup (Fin 2) ℂ,
        hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (rdm1 (slaterState 1 g₀.val)) ≤
          hfEnergy (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (rdm1 (slaterState u g₀.val))) := by
  refine ⟨?_, ?_, hmin₀⟩
  · have h0 : ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
      simp [ham, oneBody, twoBody]
    rw [h0]
    exact Matrix.isHermitian_zero
  · intro i hi a ha
    simp [g₀] at hi ha
    subst hi
    rw [Fin.eq_one_of_ne_zero a ha]
    simp

/-- The minimum yields the stationarity hypothesis of CR-04.11–.13, and through it the
Brillouin hypothesis of CR-04.8/.9 for the witness. -/
example :
    ∀ s, excitationRank g₀ s = 1 →
      mpHamiltonian (detEnergy (![0, 1] : Fin 2 → ℝ))
        (mpFluctuation (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 ![0, 1]) s g₀ = 0 := by
  have hH : (ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).IsHermitian := by
    have h0 : ham (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
      simp [ham, oneBody, twoBody]
    rw [h0]
    exact Matrix.isHermitian_zero
  exact brillouin_of_hartreeFock 0 0 ![0, 1] g₀ hH
    (hartreeFock_stationary_of_isMin 0 0 g₀.val hmin₀)

end CoelestisTest.Correlation
