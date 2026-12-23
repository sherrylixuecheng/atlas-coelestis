import Coelestis.SolidElectronic.StarkLadderMaximalDomain

/-! BS-17 · Tests for the maximal-domain Wannier–Stark operator: the site vector δ₀ lies in
the maximal domain of the chain with E₀ = 0, t = 1, Δ = eFa = 1 (so F ≠ 0); the operator has
the known value −t at the neighbouring site; and the headline theorems apply to that state. -/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-- The unit site vector at the origin. -/
private noncomputable def starkDeltaZero : StarkL2 := lp.single 2 (0 : ℤ) (1 : ℂ)

/-- The pointwise Hamiltonian of `δ₀` is finitely supported. -/
private theorem stark_delta_hamiltonian (E₀ t Δ : ℝ) :
    starkHamiltonian E₀ t Δ ⇑starkDeltaZero =
      ⇑((lp.single (E := fun _ : ℤ => ℂ) 2 0 (E₀ : ℂ) - (t : ℂ) •
        (lp.single (E := fun _ : ℤ => ℂ) 2 (-1) 1 +
          lp.single (E := fun _ : ℤ => ℂ) 2 1 1) : StarkL2)) := by
  funext m
  simp only [starkHamiltonian, starkDeltaZero, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add,
    Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
  by_cases h0 : m = 0
  · subst h0
    norm_num
  by_cases h1 : m = -1
  · subst h1
    norm_num
  by_cases h2 : m = 1
  · subst h2
    norm_num
  have ha : m + 1 ≠ 0 := by omega
  have hb : m - 1 ≠ 0 := by omega
  simp [h0, h1, h2, ha, hb]

/-- Non-vacuity: `δ₀` lies in the maximal domain. -/
private theorem stark_delta_mem_domain (E₀ t Δ : ℝ) : starkDeltaZero ∈ starkMaxDomain E₀ t Δ := by
  change Memℓp (starkHamiltonian E₀ t Δ ⇑starkDeltaZero) 2
  rw [stark_delta_hamiltonian]
  exact lp.memℓp _

/-- Known answer: with `E₀ = 0`, `t = 1`, `Δ = 1`, `(H δ₀)₁ = −t = −1`. -/
private theorem stark_delta_known_value :
    starkMaxOperator 0 1 1 ⟨starkDeltaZero, stark_delta_mem_domain 0 1 1⟩ 1 = -1 := by
  rw [show (starkMaxOperator 0 1 1 ⟨starkDeltaZero, stark_delta_mem_domain 0 1 1⟩ : ℤ → ℂ) 1 =
    starkHamiltonian 0 1 1 ⇑starkDeltaZero 1 from starkMaxOperator_apply 0 1 1 _ 1]
  simp [starkHamiltonian, starkDeltaZero, lp.single_apply]

/-- Known answer: on site `0` the potential term gives `(H δ₀)₀ = E₀`. -/
private theorem stark_delta_known_diagonal (E₀ t Δ : ℝ) :
    starkMaxOperator E₀ t Δ ⟨starkDeltaZero, stark_delta_mem_domain E₀ t Δ⟩ 0 = E₀ := by
  rw [show (starkMaxOperator E₀ t Δ ⟨starkDeltaZero, stark_delta_mem_domain E₀ t Δ⟩ : ℤ → ℂ) 0 =
    starkHamiltonian E₀ t Δ ⇑starkDeltaZero 0 from starkMaxOperator_apply E₀ t Δ _ 0]
  simp [starkHamiltonian, starkDeltaZero, lp.single_apply]

/-- The headline hypotheses hold together for the field step `Δ = 1 ≠ 0`. -/
private theorem stark_maximal_domain_headlines_apply :
    IsSelfAdjoint (starkMaxOperator 0 1 1) ∧
      (∃ c : StarkLadderDomain 0 1,
        (starkHilbertBasis 1 1 one_ne_zero).repr.symm c.val = starkDeltaZero) ∧
      HasDerivAt (fun σ : ℝ => starkHilbertEvolve 0 1 1 1 σ one_ne_zero starkDeltaZero)
        (-(Complex.I / ((1 : ℝ) : ℂ)) • starkMaxOperator 0 1 1
          ⟨starkHilbertEvolve 0 1 1 1 0 one_ne_zero starkDeltaZero,
            stark_hilbert_evolve_mem_domain 0 1 1 1 0 one_ne_zero starkDeltaZero
              (stark_delta_mem_domain 0 1 1)⟩) 0 :=
  ⟨stark_max_operator_isSelfAdjoint 0 1 1 one_ne_zero,
    (stark_max_domain_iff 0 1 1 one_ne_zero starkDeltaZero).1 (stark_delta_mem_domain 0 1 1),
    stark_hilbert_evolve_hasDerivAt 0 1 1 1 0 one_ne_zero starkDeltaZero
      (stark_delta_mem_domain 0 1 1)⟩

end Coelestis.SolidElectronic
